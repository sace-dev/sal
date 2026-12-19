#![allow(dead_code)]

use super::TempDir;
use super::toolchains::{find_host_tool, output_text, probe_tool};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// Discovered MatIEC (`iec2c`) binary and its IEC library / C runtime header directories.
pub struct MatiecTool {
    pub iec2c: PathBuf,
    pub lib_dir: Option<PathBuf>,
    pub c_inc: Option<PathBuf>,
}

// @sace-calls find_host_tool
pub fn locate_matiec() -> Option<MatiecTool> {
    let iec2c = find_host_tool(Some("SAL_IEC2C_BIN"), "iec2c", &["-v"])
        .or_else(|| find_host_tool(Some("SAL_IEC2C_BIN"), "iec2c", &["-h"]))?;
    let mut libs = Vec::new();
    if let Ok(raw) = std::env::var("MATIEC_INCLUDE_PATH") && !raw.trim().is_empty() {
        let p = PathBuf::from(raw.trim());
        if let Some(par) = p.parent() { libs.push(par.to_path_buf()); }
        libs.insert(0, p);
    }
    if let Some(dir) = iec2c.parent() {
        libs.push(dir.join("lib"));
        if let Some(root) = dir.parent() {
            libs.extend([root.join("lib/matiec"), root.join("share/matiec/lib")]);
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        libs.push(PathBuf::from(home).join(".local/share/matiec/lib"));
    }
    libs.extend([PathBuf::from("/usr/share/matiec/lib"), PathBuf::from("/usr/local/share/matiec/lib")]);
    let lib_dir = libs.iter().find(|d| d.join("ieclib.txt").is_file()).cloned()
        .or_else(|| libs.iter().find(|d| d.join("C/iec_std_lib.h").is_file()).cloned());
    let c_inc = lib_dir.as_ref()
        .and_then(|d| [d.join("C"), d.clone()].into_iter().find(|p| p.join("iec_std_lib.h").is_file()))
        .or_else(|| ["/usr/share/matiec/lib/C", "/usr/local/share/matiec/lib/C"].into_iter().map(PathBuf::from).find(|p| p.join("iec_std_lib.h").is_file()));
    Some(MatiecTool { iec2c, lib_dir, c_inc })
}

/// MatIEC (`iec2c`, `SAL_IEC2C_BIN` overrides) with its C runtime headers (`iec_std_lib.h`,
/// `MATIEC_INCLUDE_PATH` overrides). When either is missing, panics (fail closed) unless
/// `SAL_ALLOW_MISSING_TOOLS` explicitly allows skipping `iec2c`, in which case `None`.
// @sace-calls locate_matiec
pub fn require_matiec() -> Option<MatiecTool> {
    let tool = super::missing_tools::require_found("iec2c", "SAL_IEC2C_BIN", locate_matiec())?;
    let headers = tool.c_inc.is_some().then_some(());
    super::missing_tools::require_found("iec2c", "MATIEC_INCLUDE_PATH (MatIEC `lib` dir with C/iec_std_lib.h)", headers)?;
    Some(tool)
}

impl MatiecTool {
    /// Lowers `st_src` into `out_dir` with `iec2c -f -l -p [-I lib_dir] -T out_dir prog.st`.
    pub fn run_iec2c_into(&self, st_src: &str, st_path: &Path, out_dir: &Path) -> Output {
        fs::create_dir_all(out_dir).expect("create iec2c out dir");
        fs::write(st_path, st_src).expect("write ST source");
        let mut cmd = Command::new(&self.iec2c);
        cmd.args(["-f", "-l", "-p"]);
        if let Some(ref lib) = self.lib_dir { cmd.arg("-I").arg(lib); }
        cmd.arg("-T").arg(out_dir).arg(st_path).output().expect("spawn iec2c")
    }

    /// Lowers `st_src` in a fresh temp dir and returns `iec2c`'s raw `Output`.
    pub fn run_iec2c(&self, st_src: &str, label: &str) -> Output {
        let dir = TempDir::new(&format!("matiec_{label}"));
        self.run_iec2c_into(st_src, &dir.path().join("prog.st"), &dir.path().join("out"))
    }

    /// Lowers `st_src` with `iec2c`, passes `(pous_c, pous_h, c_inc)` to `build_main_c`,
    /// compiles the resulting C driver with `cc`, and returns `(TempDir, binary_path)`.
    // @sace-calls probe_tool output_text
    pub fn compile_st_driver(
        &self,
        label: &str,
        st_src: &str,
        cc_flags: &[&str],
        build_main_c: impl FnOnce(&str, &str, &Path) -> String,
    ) -> Option<(TempDir, PathBuf)> {
        let c_inc = self.c_inc.as_deref()?;
        if !probe_tool(Path::new("cc"), &["--version"]) { return None; }
        let dir = TempDir::new(&format!("matiec_{label}"));
        let out_dir = dir.path().join("out");
        let iec = self.run_iec2c_into(st_src, &dir.path().join("prog.st"), &out_dir);
        assert!(iec.status.success(), "iec2c failed for `{label}`:\n{}\n{st_src}", output_text(&iec));
        let pous_c = fs::read_to_string(out_dir.join("POUS.c")).expect("read POUS.c");
        let pous_h = fs::read_to_string(out_dir.join("POUS.h")).unwrap_or_default();
        let main_path = out_dir.join("main.c");
        let exe_path = out_dir.join("runner");
        fs::write(&main_path, build_main_c(&pous_c, &pous_h, c_inc)).expect("write main.c");
        let cc = Command::new("cc").args(cc_flags).arg("-I").arg(c_inc).arg("-I").arg(&out_dir)
            .arg(&main_path).arg("-o").arg(&exe_path).arg("-lm").output().expect("run cc");
        assert!(cc.status.success(), "cc failed for `{label}`:\n{}", output_text(&cc));
        Some((dir, exe_path))
    }

    /// Compiles an `ENTRY(1, &eno, (DINT)atoi(argv[1]), &fault, &code)` C driver into `dir/out/runner`.
    // @sace-calls find_matiec_c_fn matiec_preamble output_text
    pub fn compile_entry_i32_into(
        &self,
        dir: &Path,
        label: &str,
        st_src: &str,
        print_fault_code: bool,
    ) -> Option<PathBuf> {
        let c_inc = self.c_inc.as_deref()?;
        if !probe_tool(Path::new("cc"), &["--version"]) { return None; }
        let out_dir = dir.join("out");
        let iec = self.run_iec2c_into(st_src, &dir.join("prog.st"), &out_dir);
        assert!(iec.status.success(), "iec2c `{label}`:\n{}\n{st_src}", output_text(&iec));
        let pous_c = fs::read_to_string(out_dir.join("POUS.c")).expect("POUS.c");
        let pous_h = fs::read_to_string(out_dir.join("POUS.h")).unwrap_or_default();
        let c_fn = find_matiec_c_fn(&pous_h, "entry").or_else(|| find_matiec_c_fn(&pous_c, "entry"))
            .unwrap_or_else(|| panic!("no ENTRY in POUS.c for `{label}`:\n{pous_c}"));
        let on_fault = if print_fault_code { r#"{ printf("F%d\n", (int)code); return 0; }"# } else { "return 3;" };
        let main_c = format!(
            "{}int main(int argc, char **argv) {{\n  (void)argc;\n  BOOL eno = 0, fault = 0; DINT code = 0;\n\
             long long v = (long long){c_fn}(1, &eno, (DINT)atoi(argv[1]), &fault, &code);\n  if (fault) {on_fault}\n  printf(\"%lld\\n\", v);\n  return 0;\n}}\n",
            matiec_preamble(c_inc, &pous_c, &pous_h)
        );
        let (main_path, exe_path) = (out_dir.join("main.c"), out_dir.join("runner"));
        fs::write(&main_path, main_c).expect("write main.c");
        let cc = Command::new("cc").args(["-O1", "-w"]).arg("-I").arg(c_inc).arg("-I").arg(&out_dir)
            .arg(&main_path).arg("-o").arg(&exe_path).arg("-lm").output().expect("run cc");
        assert!(cc.status.success(), "cc `{label}`:\n{}", output_text(&cc));
        Some(exe_path)
    }
}

/// Finds MatIEC's emitted C function name for an IEC `FUNCTION` `st_name` inside `POUS.c`/`POUS.h`.
pub fn find_matiec_c_fn(source: &str, st_name: &str) -> Option<String> {
    source.lines().find_map(|line| {
        let decl = line.trim_start().strip_prefix("static ").unwrap_or(line.trim_start());
        let (ty, rest) = decl.split_once(char::is_whitespace)?;
        if !matches!(ty, "LINT" | "DINT" | "BOOL" | "SINT" | "INT" | "USINT" | "UINT" | "UDINT" | "ULINT" | "REAL" | "LREAL") {
            return None;
        }
        let cname = rest.split_once('(')?.0.trim();
        let base = cname.trim_start_matches('_').split("__").next()?;
        (base.eq_ignore_ascii_case(st_name) && cname.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'))
            .then(|| cname.to_string())
    })
}

/// Standard C driver header block for MatIEC `POUS.c` / `POUS.h` execution harnesses.
pub fn matiec_preamble(c_inc: &Path, pous_c: &str, pous_h: &str) -> String {
    let std_hdr = fs::read_to_string(c_inc.join("iec_std_lib.h")).unwrap_or_default();
    let mut out = String::from("#include <stddef.h>\n#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include \"iec_std_lib.h\"\n");
    if c_inc.join("accessor.h").is_file() { out.push_str("#include \"accessor.h\"\n"); }
    if !pous_h.is_empty() { out.push_str("#include \"POUS.h\"\n"); }
    out.push_str("#include \"POUS.c\"\n");
    if std_hdr.contains("__CURRENT_TIME") { out.push_str("TIME __CURRENT_TIME = {0, 0};\n"); }
    if pous_c.contains("__DEBUG") || pous_h.contains("__DEBUG") { out.push_str("BOOL __DEBUG = 0;\n"); }
    out
}
