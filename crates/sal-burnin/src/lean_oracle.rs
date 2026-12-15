//! Run the executable Lean specification. Build it with
//! `lake build sal-lean-oracle` in `proofs/`. The protocol is documented in
//! `proofs/SAL/BatchOracleMain.lean`.

use std::io;
use std::path::PathBuf;
use std::time::Duration;

#[cfg(unix)]
use std::{
    io::{Read, Write},
    os::unix::process::CommandExt,
    process::{Command, Stdio},
    sync::mpsc,
    thread,
    time::Instant,
};

pub mod p113;

const DEFAULT_TIMEOUT: Duration = Duration::from_secs(5);
const MAX_BATCH_BYTES: usize = 16 * 1024 * 1024;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LeanOracleResult {
    Value(String),
    Fault(String),
}

#[derive(Debug, Clone)]
pub struct LeanBatchOracle {
    binary: PathBuf,
    timeout: Duration,
}

impl LeanBatchOracle {
    /// Use an explicit executable and a deadline for each invocation.
    #[must_use]
    pub fn new(binary: impl Into<PathBuf>, timeout: Duration) -> Self {
        Self {
            binary: binary.into(),
            timeout,
        }
    }

    /// Locate the executable via `SAL_LEAN_ORACLE_BIN` or Lake's workspace build directory.
    ///
    /// # Errors
    ///
    /// Returns an error when the executable has not been built or the override is invalid.
    pub fn discover() -> io::Result<Self> {
        let proofs = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../proofs");
        let binary = std::env::var_os("SAL_LEAN_ORACLE_BIN").map_or_else(
            || proofs.join(format!(".lake/build/bin/sal-lean-oracle{}", std::env::consts::EXE_SUFFIX)),
            PathBuf::from,
        );
        if !binary.is_file() {
            let shown = binary.display();
            let message = format!("Lean oracle missing at {shown}; build sal-lean-oracle with Lake in proofs or set SAL_LEAN_ORACLE_BIN");
            return Err(io::Error::new(io::ErrorKind::NotFound, message));
        }
        Ok(Self::new(binary, DEFAULT_TIMEOUT))
    }

    /// [`Self::discover`], first running `lake build sal-lean-oracle` in `proofs/` (at most once
    /// per process) when the executable is missing and `SAL_LEAN_ORACLE_BIN` is unset.
    ///
    /// # Errors
    ///
    /// Returns the discovery error when the executable is still missing after the build.
    pub fn discover_or_build() -> io::Result<Self> {
        static BUILT: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        Self::discover().or_else(|missing| {
            let proofs = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../proofs");
            let mut lake = std::process::Command::new("lake");
            lake.args(["build", "sal-lean-oracle"]).current_dir(proofs).stdout(std::process::Stdio::null());
            let build = || lake.status().is_ok_and(|status| status.success());
            if std::env::var_os("SAL_LEAN_ORACLE_BIN").is_none() && *BUILT.get_or_init(build) { Self::discover() } else { Err(missing) }
        })
    }

    /// Replace the deadline for each invocation.
    #[must_use]
    pub fn with_timeout(self, timeout: Duration) -> Self {
        Self { timeout, ..self }
    }

    /// Send all queries to one process and return one ordered verdict per query.
    ///
    /// # Errors
    ///
    /// Returns an error for invalid framing, an oversized batch, an execution failure,
    /// a deadline expiry, or malformed output. Execution requires Unix process groups.
    pub fn run_batch(&self, queries: &[impl AsRef<str>]) -> io::Result<Vec<LeanOracleResult>> {
        if queries.is_empty() {
            return Ok(Vec::new());
        }
        let mut input = Vec::new();
        for query in queries {
            let query = query.as_ref();
            if query.contains(['\n', '\r']) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "a Lean oracle query must occupy one line",
                ));
            }
            if input.len().saturating_add(query.len()) >= MAX_BATCH_BYTES {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "Lean oracle request exceeds the batch size limit",
                ));
            }
            input.extend_from_slice(query.as_bytes());
            input.push(b'\n');
        }
        parse_output(&invoke(&self.binary, self.timeout, input)?, queries.len())
    }
}

// @sace-calls receive_before
fn invoke(binary: &std::path::Path, timeout: Duration, input: Vec<u8>) -> io::Result<Vec<u8>> {
    #[cfg(not(unix))]
    {
        drop(input);
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            format!(
                "running {} with a {timeout:?} deadline requires Unix process groups",
                binary.display()
            ),
        ))
    }
    #[cfg(unix)]
    {
        let deadline = Instant::now()
            .checked_add(timeout)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "timeout too large"))?;
        let mut child = Command::new(binary)
            .process_group(0)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;

        let mut exited = false;
        let result = (|| {
            let mut stdin = child
                .stdin
                .take()
                .ok_or_else(|| io::Error::other("missing stdin"))?;
            let stdout = child
                .stdout
                .take()
                .ok_or_else(|| io::Error::other("missing stdout"))?;
            let (write_tx, write_rx) = mpsc::sync_channel(1);
            let (read_tx, read_rx) = mpsc::sync_channel(1);
            thread::Builder::new().spawn(move || {
                let result = stdin.write_all(&input);
                drop(stdin);
                let _ = write_tx.send(result);
            })?;
            thread::Builder::new().spawn(move || {
                let mut output = Vec::new();
                let result = stdout
                    .take(MAX_BATCH_BYTES as u64 + 1)
                    .read_to_end(&mut output)
                    .map(|_| output);
                let _ = read_tx.send(result);
            })?;

            let output = receive_before(&read_rx, deadline)?;
            if output.len() > MAX_BATCH_BYTES {
                return Err(invalid_output(
                    "Lean oracle reply exceeds the batch size limit",
                ));
            }
            receive_before(&write_rx, deadline)?;
            loop {
                let remaining = deadline.saturating_duration_since(Instant::now());
                if remaining.is_zero() {
                    return Err(timed_out());
                }
                if let Some(status) = child.try_wait()? {
                    exited = true;
                    return if status.success() {
                        Ok(output)
                    } else {
                        Err(io::Error::other(format!(
                            "Lean oracle exited with {status}"
                        )))
                    };
                }
                thread::sleep(remaining.min(Duration::from_millis(1)));
            }
        })();

        if !exited {
            // Signal the group before reaping its leader, so the group ID cannot
            // be recycled. Descendants may still hold pipes after the leader exits.
            let _ = Command::new("/bin/sh")
                .args([
                    "-c",
                    "kill -KILL -\"$1\"",
                    "lean-oracle",
                    &child.id().to_string(),
                ])
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status();
            let _ = child.kill();
            let _ = child.wait();
        }
        result
    }
}

#[cfg(unix)]
fn timed_out() -> io::Error {
    io::Error::new(
        io::ErrorKind::TimedOut,
        "Lean batch oracle exceeded its deadline",
    )
}

#[cfg(unix)]
fn receive_before<T>(receiver: &mpsc::Receiver<io::Result<T>>, deadline: Instant) -> io::Result<T> {
    let remaining = deadline.saturating_duration_since(Instant::now());
    if remaining.is_zero() {
        return Err(timed_out());
    }
    receiver
        .recv_timeout(remaining)
        .map_err(|error| match error {
            mpsc::RecvTimeoutError::Timeout => timed_out(),
            mpsc::RecvTimeoutError::Disconnected => {
                io::Error::other("Lean oracle pipe worker exited")
            }
        })?
}

fn invalid_output(message: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

/// A `policy_list` algorithm name such as `X25519MLKEM768` or `ML-DSA-65`: alphanumeric at
/// both ends, `-` only inside, and at least one letter.
fn is_suite_token(token: &str) -> bool {
    let bytes = token.as_bytes();
    bytes.first().is_some_and(u8::is_ascii_alphanumeric)
        && bytes.last().is_some_and(u8::is_ascii_alphanumeric)
        && bytes.iter().any(u8::is_ascii_alphabetic)
        && bytes
            .iter()
            .all(|byte| byte.is_ascii_alphanumeric() || *byte == b'-')
}

/// An `OK:` payload: an integer, a `mantissa,scale` decimal, or a `kex:sig` suite. Rust's
/// integer parsers accept a leading `+`, which the Lean oracle never prints.
// @sace-calls is_suite_token
fn is_ok_value(value: &str) -> bool {
    if value.contains('+') {
        return false;
    }
    if let Some((kex, sig)) = value.split_once(':') {
        return is_suite_token(kex) && is_suite_token(sig);
    }
    value.split_once(',').map_or_else(
        || value.parse::<i128>().is_ok(),
        |(mantissa, scale)| mantissa.parse::<i128>().is_ok() && scale.parse::<u8>().is_ok(),
    )
}

// @sace-calls is_ok_value
fn parse_output(bytes: &[u8], count: usize) -> io::Result<Vec<LeanOracleResult>> {
    let output =
        std::str::from_utf8(bytes).map_err(|_| invalid_output("Lean oracle reply is not UTF-8"))?;
    let Some(body) = output.strip_suffix('\n') else {
        return Err(invalid_output("Lean oracle reply lacks a final newline"));
    };
    if body.contains('\r') {
        return Err(invalid_output(
            "Lean oracle reply contains a carriage return",
        ));
    }
    let results = body
        .split('\n')
        .map(|line| {
            if let Some(value) = line.strip_prefix("OK:") {
                if is_ok_value(value) {
                    return Ok(LeanOracleResult::Value(value.to_owned()));
                }
            } else if let Some(kind) = line.strip_prefix("FAULT:")
                && !kind.is_empty()
                && kind.bytes().all(|byte| byte.is_ascii_alphabetic())
            {
                return Ok(LeanOracleResult::Fault(kind.to_owned()));
            }
            Err(invalid_output("malformed Lean oracle verdict"))
        })
        .collect::<io::Result<Vec<_>>>()?;
    if results.len() != count {
        return Err(invalid_output(
            "Lean oracle reply count differs from request count",
        ));
    }
    Ok(results)
}

#[cfg(test)]
mod parse_tests {
    use super::{LeanOracleResult, parse_output};
    use std::io;

    fn one(line: &str) -> io::Result<LeanOracleResult> {
        let mut results = parse_output(format!("{line}\n").as_bytes(), 1)?;
        results
            .pop()
            .ok_or_else(|| io::Error::other("missing verdict"))
    }

    #[test]
    fn accepts_numeric_decimal_and_suite_replies() -> io::Result<()> {
        for value in [
            "42",
            "-170141183460469231731687303715884105728",
            "-199,2",
            "0,28",
            "X25519MLKEM768:ML-DSA-65",
            "ML-KEM-768:SLH-DSA",
            "X25519:Ed25519",
        ] {
            assert_eq!(
                one(&format!("OK:{value}"))?,
                LeanOracleResult::Value(value.to_owned())
            );
        }
        assert_eq!(
            one("FAULT:downgradeRejected")?,
            LeanOracleResult::Fault("downgradeRejected".to_owned())
        );
        let batch = parse_output(b"OK:1\nOK:X25519:ML-DSA-65\nFAULT:partialMove\n", 3)?;
        assert_eq!(batch.len(), 3);
        Ok(())
    }

    #[test]
    fn rejects_malformed_replies() {
        for line in [
            "OK:",
            "OK:abc",
            "OK:1,",
            "OK:1,256",
            "OK:,2",
            "OK::ML-DSA-65",
            "OK:X25519:",
            "OK:X25519:ML-DSA-65:Ed25519",
            "OK:X25519:ML DSA",
            "OK:X25519:ML_DSA",
            "OK:X25519,1:Ed25519",
            "OK:-:-",
            "OK:---:---",
            "OK:-a:b-",
            "OK:1:2",
            "OK:X25519:-",
            "OK:+42",
            "OK:+1,+2",
            "OK:+1,2",
            "OK:1,+2",
            "FAULT:",
            "FAULT:partial-move",
            "FAULT:x1",
            "ok:1",
            "",
        ] {
            assert!(one(line).is_err(), "accepted malformed reply {line:?}");
        }
        assert!(parse_output(b"OK:1", 1).is_err(), "missing final newline");
        assert!(parse_output(b"OK:1\n", 2).is_err(), "short reply");
        assert!(parse_output(b"OK:1\nOK:2\n", 1).is_err(), "long reply");
        assert!(parse_output(&[0xff, b'\n'], 1).is_err(), "non-UTF-8 reply");
        for crlf in [
            &b"OK:1\r\n"[..],
            b"OK:1\r\nOK:2\n",
            b"FAULT:x\r\n",
            b"OK:1\rOK:2\n",
        ] {
            assert!(parse_output(crlf, 1).is_err(), "carriage return {crlf:?}");
            assert!(parse_output(crlf, 2).is_err(), "carriage return {crlf:?}");
        }
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::LeanBatchOracle;
    use std::fs;
    use std::io;
    use std::os::unix::fs::PermissionsExt;
    use std::path::PathBuf;
    use std::thread;
    use std::time::{Duration, Instant};

    struct ScratchDir(PathBuf);

    impl Drop for ScratchDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn deadline_reaps_descendant_holding_stdout_open() -> io::Result<()> {
        let dir = std::env::temp_dir().join(format!("sal-lean-oracle-test-{}", std::process::id()));
        fs::create_dir(&dir)?;
        let dir = ScratchDir(dir);
        let script = dir.0.join("oracle");
        fs::write(
            &script,
            "#!/bin/sh\nsleep 30 &\nprintf '%s\\n' \"$!\" > \"$0.pid\"\nprintf 'OK:42\\n'\n",
        )?;
        fs::set_permissions(&script, fs::Permissions::from_mode(0o700))?;

        let start = Instant::now();
        let result =
            LeanBatchOracle::new(script, Duration::from_millis(300)).run_batch(&["add 20 22"]);
        assert!(
            matches!(result, Err(ref err) if err.kind() == io::ErrorKind::TimedOut),
            "{result:?}"
        );
        assert!(start.elapsed() < Duration::from_secs(3));
        let pid = fs::read_to_string(dir.0.join("oracle.pid"))?;
        let process_status_path = format!("/proc/{}/stat", pid.trim());
        let deadline = Instant::now() + Duration::from_secs(1);
        while let Ok(status) = fs::read_to_string(&process_status_path) {
            if status
                .rsplit_once(") ")
                .is_some_and(|(_, tail)| tail.starts_with('Z'))
            {
                break;
            }
            assert!(
                Instant::now() < deadline,
                "oracle descendant is still running: {status}"
            );
            thread::sleep(Duration::from_millis(10));
        }
        Ok(())
    }
}
