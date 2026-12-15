use super::{
    AotRtCache, AotVerifyError, SUBPROCESS_TIMEOUT, TempDirGuard, aot_err,
    check_aot_prerequisites, ensure_rt_archive, exec_aot_stdout, new_scratch_dir,
    run_cmd_with_timeout,
};
use sal_codegen::aot::{link_c_harness, link_c_harness_with_libs};
use std::fs;
use std::path::PathBuf;
use std::process::Command;

// @sace-calls check_aot_prerequisites
// @sace-calls ensure_rt_archive
fn link_aot_object(
    obj_bytes: &[u8],
    c_main: &str,
    rt_cache: Option<&mut AotRtCache>,
    tag: &str,
    link_sig: &'static str,
) -> Result<(TempDirGuard, PathBuf), AotVerifyError> {
    check_aot_prerequisites(obj_bytes)?;
    let tmp = new_scratch_dir(tag).map_err(|e| aot_err("aot_scratch_fail", e))?;
    let (obj_path, exe_path) = (tmp.0.join("mod.o"), tmp.0.join("runner"));
    fs::write(&obj_path, obj_bytes)
        .map_err(|e| aot_err("aot_write_fail", format!("write aot object: {e}")))?;
    match rt_cache {
        Some(cache) => {
            let (rt_lib, flags) = ensure_rt_archive(cache)?;
            link_c_harness_with_libs(&obj_path, &[rt_lib], flags, c_main, &exe_path)
        }
        None => link_c_harness(&obj_path, c_main, &exe_path),
    }
    .map_err(|e| aot_err(link_sig, format!("link AOT harness: {e}")))?;
    Ok((tmp, exe_path))
}

// @sace-calls link_aot_object
// @sace-calls exec_aot_stdout
pub(super) fn link_and_run_aot_nums(
    obj_bytes: &[u8],
    c_main: &str,
    rt_cache: Option<&mut AotRtCache>,
    tag: &str,
    label: &str,
    expected_len: usize,
    sigs: (&'static str, &'static str),
) -> Result<Vec<i64>, AotVerifyError> {
    let (_tmp, exe_path) = link_aot_object(obj_bytes, c_main, rt_cache, tag, sigs.0)?;
    let text = exec_aot_stdout(&exe_path, label)?;
    let nums: Vec<i64> = text
        .split_whitespace()
        .map(|tok| tok.parse::<i64>().map_err(|e| aot_err(sigs.1, format!("parse `{tok}`: {e}"))))
        .collect::<Result<Vec<_>, _>>()?;
    if nums.len() != expected_len {
        return Err(aot_err(sigs.1, format!("{label} stdout malformed: `{text}`")));
    }
    Ok(nums)
}

/// Link and execute an AOT object exporting `entry() -> i64` against `libsal_rt.a`, verifying zero leaks.
pub fn verify_aot_i64_with_rt_binary(obj_bytes: &[u8], expected: i64, rt_cache: &mut AotRtCache, tag: &str) -> Result<(), AotVerifyError> {
    verify_aot_i64_with_rt_args(obj_bytes, &[], expected, rt_cache, tag)
}

// @sace-calls link_and_run_aot_nums
pub(crate) fn verify_aot_i64_with_rt_args(
    obj_bytes: &[u8], args: &[i64], expected: i64, rt_cache: &mut AotRtCache, tag: &str,
) -> Result<(), AotVerifyError> {
    let params = if args.is_empty() { "void".to_string() } else { vec!["int64_t"; args.len()].join(", ") };
    let values = args.iter().map(i64::to_string).collect::<Vec<_>>().join(", ");
    let c_main = format!("#include <stdint.h>\n#include <stdio.h>\nextern int64_t entry({params});\nextern int64_t sal_rt_live_allocations(void);\nint main(void) {{ int64_t value = entry({values}); printf(\"%lld %lld\", (long long)value, (long long)sal_rt_live_allocations()); return 0; }}\n");
    let nums = link_and_run_aot_nums(obj_bytes, &c_main, Some(rt_cache), tag, "aot_rt_binary", 2, ("aot_link_fail", "aot_stdout_parse"))?;
    if nums[0] != expected { return Err(aot_err("aot_output_mismatch", format!("AOT rt output mismatch: got {}, expected {expected}", nums[0]))); }
    if nums[1] != 0 { return Err(aot_err("aot_runtime_leak", format!("AOT rt leaked {} allocations", nums[1]))); }
    Ok(())
}

// @sace-calls link_aot_object
#[cfg(unix)]
pub(crate) fn verify_aot_trap(bytes: &[u8], tag: &str) -> Result<(), AotVerifyError> {
    use std::os::unix::process::ExitStatusExt;

    let harness = "#include <stdint.h>\n#include <stdio.h>\nextern int64_t entry(void);\nint main(void) { printf(\"%lld\\n\", (long long)entry()); return 0; }\n";
    let (_tmp, binary) = link_aot_object(bytes, harness, None, tag, "aot_link_fail")?;
    let output = run_cmd_with_timeout(&mut Command::new(binary), None, SUBPROCESS_TIMEOUT, "aot_trap")
        .map_err(|e| aot_err("aot_trap_exec", e))?;
    if matches!(output.status.signal(), Some(4 | 5)) && output.stdout.is_empty() {
        return Ok(());
    }
    Err(aot_err("aot_fault_mismatch", format!("expected hardware trap, got {} with stdout `{}` and stderr `{}`",
        output.status, String::from_utf8_lossy(&output.stdout).trim(), String::from_utf8_lossy(&output.stderr).trim())))
}
