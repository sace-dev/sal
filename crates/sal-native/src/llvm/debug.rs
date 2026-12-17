//! `-g` for the LLVM backend (SAL 1.1.4 Track D2): DWARF v5 metadata and located traps.
//!
//! Without `-g` nothing here changes the IR except [`push_trap_stub`], which then writes
//! exactly the historical `@.sal.trap(i32 code)` stub. With `-g`:
//! * each statement is emitted between `; dbg <line> <col>` marker comments
//!   ([`FnEmitter::ll_dbg_scoped`]), and each trap branches to its own block that calls
//!   `@.sal.trap(i32 code, i32 site)` ([`FnEmitter::ll_dbg_trap`]);
//! * [`ll_finish_module`] turns the markers into `!dbg` attachments (one `DISubprogram` per
//!   defined function and a `DILocation` on every instruction), then appends the compile unit,
//!   the files, the module flags and the private site table. Each site holds a pre-rendered
//!   `fn@file:line:col: <fault>` message, which the trap stub writes to stderr before `abort()`.
//!
//! The statement spans are numbered on exactly the emitted `SAL-MIR`: lowering records them
//! ([`sal_mir::debug_map`]), the native ownership and scope-release step carries them
//! ([`carry_spans`]: an inserted release, hoisted `$old` / `$rel` / `$rv` local takes the span of
//! the statement it serves), and each `--proofs` `f$proved` clone takes the spans of its
//! `requires`-free lowering ([`LlDebug::adopt_clone`]). The emitted code is the same either way.

use super::func::FnEmitter;
use super::{LlvmBuildOptions, LlvmError, ModState, callable_symbol, escape_bytes, global};
use sal_core::ast::{Module, Span};
use sal_mir::debug_map::{DebugSources, MirDebugMap, carry_spans, for_each_stmt, lower_module_to_mir_debug};
use sal_mir::mir::{MirError, MirFnOrigin, MirFunction, MirModule, MirStmt, lower_module_to_mir, mangle_symbol};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

const TRAP_STUB: &str = "\
define internal void @.sal.trap(i32 %code) cold noreturn nounwind {
entry:
  call void @abort() cold noreturn
  unreachable
}

declare void @abort() cold noreturn nounwind
";

/// `-g` trap stub: write the message of `site` from `@.sal.sites` to fd 2, then `abort()`.
const LOCATED_TRAP_STUB: &str = "\
define internal void @.sal.trap(i32 %code, i32 %site) cold noreturn nounwind {
entry:
  %i = zext i32 %site to i64
  %e = getelementptr inbounds { ptr, i64 }, ptr @.sal.sites, i64 %i
  %m = load ptr, ptr %e, align 8
  %l = getelementptr inbounds i8, ptr %e, i64 8
  %n = load i64, ptr %l, align 8
  %w = call i64 @write(i32 2, ptr %m, i64 %n)
  call void @abort() cold noreturn
  unreachable
}

declare void @abort() cold noreturn nounwind
";

/// `-g` state of one module emission.
#[derive(Debug, Default)]
pub(crate) struct LlDebug {
    /// Spans numbered on the emitted `SAL-MIR` (see the module docs).
    map: MirDebugMap,
    /// Source files of the projection (for the `--proofs` clones' own lowering).
    sources: DebugSources,
    /// File of the compile unit (the first source file).
    primary: String,
    /// Address of the function whose `stmt_at` is cached, and its statement spans by address.
    fn_addr: usize,
    stmt_at: BTreeMap<usize, Span>,
    /// Span of the innermost statement being emitted.
    cur: Option<Span>,
    /// `(message constant, byte length)` of each trap site, by site index.
    sites: Vec<(String, usize)>,
    /// Located trap blocks of the definition being emitted (flushed by `finish_definition`).
    pending: String,
}

impl LlDebug {
    /// Source file and declaration span of `f` (a `--proofs` clone falls back to its original's).
    fn fn_span(&self, f: &MirFunction) -> Option<(&str, Span)> {
        let original = match &f.origin {
            MirFnOrigin::ProvedClone { original } => Some(original),
            MirFnOrigin::User | MirFnOrigin::Synth => None,
        };
        self.map.fn_spans.get(&f.name).or_else(|| self.map.fn_spans.get(original?)).map(|(file, s)| (file.as_str(), *s))
    }

    // @sace-calls lower_module_to_mir_debug
    /// `module` lowered for `entries` like [`ll_lower`] lowers the emitted module (with `-g` in
    /// `dbg`, also its spans), before the native step: the `--proofs` clones' `requires`-free
    /// module (see [`sal_mir::elide::link_proved`]).
    pub(super) fn lower_free(dbg: Option<&Self>, module: &Module, entries: Option<&[&str]>) -> Result<(MirModule, Option<MirDebugMap>), MirError> {
        match dbg {
            Some(d) => lower_module_to_mir_debug(module, entries, &d.sources).map(|(mir, map)| (mir, Some(map))),
            None => Ok((lower_module_to_mir(module, entries)?, None)),
        }
    }

    /// Give `clone` (a `--proofs` clone, its body exactly that of `original` in `free`) the spans
    /// `free` numbers `original`'s statements and declaration with.
    pub(super) fn adopt_clone(&mut self, free: &MirDebugMap, original: &str, clone: &str) {
        let spans = free.stmt_spans.range((original.to_string(), 0)..=(original.to_string(), u32::MAX));
        self.map.stmt_spans.extend(spans.map(|((_, idx), span)| ((clone.to_string(), *idx), *span)));
        if let Some(at) = free.fn_spans.get(original) {
            self.map.fn_spans.insert(clone.to_string(), at.clone());
        }
    }
}

// @sace-calls lower_module_to_mir_debug
// @sace-calls carry_spans
// @sace-calls native_mir
// @sace-calls promote_stack_locals_except
// @sace-calls certify_exclusive_boxes
/// The native `SAL-MIR` of `module` (with `--proofs`, the elided one) and, with `-g`
/// (`options.debug`), its spans: lowering records them and the native step carries them, so
/// they number exactly the module this returns (see the module docs). LLVM builds are always
/// `--release` / `--size`, so the native step also certifies `Exclusive` boxes (`excl_cow`).
/// Functions in `certified` (with `--proofs`, those carrying a body certificate) are never
/// stack-promoted: their certified sites must still align in `link_proved_thin`.
pub(super) fn ll_lower(module: &Module, options: &LlvmBuildOptions, entries: Option<&[&str]>, certified: &BTreeSet<String>) -> Result<(MirModule, Option<LlDebug>), LlvmError> {
    let native = |m: &mut MirModule| -> Result<(), MirError> {
        // Wave 4B: every LLVM build is `--release` / `--size`; promote heap locals first.
        sal_mir::stack_promo::promote_stack_locals_except(m, certified);
        *m = crate::jit::driver::native_mir(std::mem::take(m))?;
        sal_mir::excl_cow::certify_exclusive_boxes(m);
        Ok(())
    };
    let Some(sources) = &options.debug else {
        let mut mir = lower_module_to_mir(module, entries)?;
        native(&mut mir)?;
        return Ok((mir, None));
    };
    let (mut mir, mut map) = lower_module_to_mir_debug(module, entries, sources)?;
    carry_spans(&mut mir, &mut map, native)?;
    let primary = sources.starts.values().next().cloned().unwrap_or_default();
    Ok((mir, Some(LlDebug { map, sources: sources.clone(), primary, ..LlDebug::default() })))
}

// @sace-calls from_u8
// @sace-calls short_name
/// `<fault>` of a located trap message for `TRAP_*` `code` (the shared `TrapCode` short name).
fn fault_name(code: u8) -> &'static str {
    sal_mir::trap::TrapCode::from_u8(code).map_or("trap", sal_mir::trap::TrapCode::short_name)
}

impl FnEmitter<'_> {
    // @sace-calls for_each_stmt
    /// Cache the statement spans of the function being emitted when it changes (the debug map
    /// numbers exactly the emitted bodies, see the module docs).
    fn ll_dbg_enter(&mut self) {
        let f = self.f;
        let Some(d) = self.st.dbg.as_mut() else { return };
        let addr = std::ptr::from_ref(f).addr();
        if d.fn_addr == addr {
            return;
        }
        (d.fn_addr, d.cur) = (addr, None);
        d.stmt_at.clear();
        let range = (f.name.clone(), 0)..=(f.name.clone(), u32::MAX);
        let numbered: BTreeMap<u32, Span> = d.map.stmt_spans.range(range).map(|((_, idx), span)| (*idx, *span)).collect();
        let at = &mut d.stmt_at;
        for_each_stmt(&f.body, &mut |idx, stmt| {
            if let Some(span) = numbered.get(&idx) {
                at.insert(std::ptr::from_ref(stmt).addr(), *span);
            }
        });
    }

    // @sace-calls fn_span
    /// Make `span` (else the function's declaration) the location of the next instructions.
    fn ll_dbg_mark(&mut self, span: Option<Span>) {
        let Some(d) = self.st.dbg.as_mut() else { return };
        d.cur = span;
        let at = span.or_else(|| d.fn_span(self.f).map(|(_, s)| s)).unwrap_or_default();
        self.emit(&format!("; dbg {} {}", at.line, at.col));
    }

    // @sace-calls ll_dbg_enter
    // @sace-calls ll_dbg_mark
    /// Emit `stmt` with `emit`; with `-g`, under its source span, restoring the enclosing span after.
    pub(super) fn ll_dbg_scoped(&mut self, stmt: &MirStmt, rest: &[MirStmt], emit: fn(&mut Self, &MirStmt, &[MirStmt]) -> Result<(), LlvmError>) -> Result<(), LlvmError> {
        if self.st.dbg.is_none() {
            return emit(self, stmt, rest);
        }
        self.ll_dbg_enter();
        let prev = self.st.dbg.as_ref().and_then(|d| d.cur);
        let own = self.st.dbg.as_ref().and_then(|d| d.stmt_at.get(&std::ptr::from_ref(stmt).addr()).copied());
        self.ll_dbg_mark(own.or(prev));
        let res = emit(self, stmt, rest);
        self.ll_dbg_mark(prev);
        res
    }

    // @sace-calls ll_dbg_enter
    // @sace-calls fn_span
    // @sace-calls fault_name
    // @sace-calls string_const
    /// `-g` trap target for `code`: a new block `label` (flushed by `finish_definition`) calling
    /// `@.sal.trap(code, site)`, where `site` locates the current statement. Returns `label`.
    pub(super) fn ll_dbg_trap(&mut self, label: String, code: u8) -> String {
        self.ll_dbg_enter();
        let name = self.f.name.clone();
        let Some(d) = self.st.dbg.as_ref() else { return label };
        let (file, decl) = d.fn_span(self.f).map(|(f, s)| (f.to_string(), s)).unwrap_or_default();
        let at = d.cur.unwrap_or(decl);
        let file = file.rsplit('/').next().unwrap_or_default();
        let msg = format!("{name}@{file}:{}:{}: {}\n", at.line, at.col, fault_name(code));
        let text = self.st.string_const(msg.as_bytes());
        let Some(d) = self.st.dbg.as_mut() else { return label };
        let site = d.sites.len();
        d.sites.push((text, msg.len()));
        let _ = write!(d.pending, "{label}:\n  ; dbg {} {}\n  call void @.sal.trap(i32 {code}, i32 {site}) cold noreturn\n  unreachable\n", at.line, at.col);
        label
    }

    /// The located trap blocks of the definition being finished (empty without `-g`).
    pub(super) fn ll_dbg_take_blocks(&mut self) -> String {
        self.st.dbg.as_mut().map(|d| std::mem::take(&mut d.pending)).unwrap_or_default()
    }
}

/// Append the shared `cold noreturn` trap stub (with `-g`, the located one).
pub(super) fn push_trap_stub(out: &mut String, st: &ModState) {
    if st.dbg.is_none() {
        out.push_str(TRAP_STUB);
        return;
    }
    out.push_str(LOCATED_TRAP_STUB);
    if !st.decls.contains_key("write") {
        out.push_str("declare i64 @write(i32, ptr, i64) nounwind\n");
    }
}

/// Debug metadata nodes of one module, numbered from `next`.
struct LlMeta<'a> {
    d: &'a LlDebug,
    nodes: String,
    next: u32,
    cu: u32,
    ty: u32,
    files: BTreeMap<String, u32>,
    locs: BTreeMap<(u32, u32, u32), u32>,
}

impl LlMeta<'_> {
    fn node(&mut self, text: &str) -> u32 {
        let id = self.next;
        self.next += 1;
        let _ = writeln!(self.nodes, "!{id} = {text}");
        id
    }

    // @sace-calls node
    fn file(&mut self, path: &str) -> u32 {
        if let Some(&id) = self.files.get(path) {
            return id;
        }
        let (dir, name) = path.rsplit_once('/').unwrap_or(("", path));
        let text = format!("!DIFile(filename: \"{}\", directory: \"{}\")", escape_bytes(name.as_bytes()), escape_bytes(dir.as_bytes()));
        let id = self.node(&text);
        self.files.insert(path.to_string(), id);
        id
    }

    // @sace-calls node
    fn loc(&mut self, at: Span, scope: u32) -> u32 {
        if let Some(&id) = self.locs.get(&(at.line, at.col, scope)) {
            return id;
        }
        let id = self.node(&format!("!DILocation(line: {}, column: {}, scope: !{scope})", at.line, at.col));
        self.locs.insert((at.line, at.col, scope), id);
        id
    }

    // @sace-calls fn_span
    // @sace-calls file
    // @sace-calls node
    /// `DISubprogram` of `SAL-MIR` function `f` defined as `symbol`, and its declaration span.
    fn subprogram(&mut self, f: &MirFunction, symbol: &str) -> Option<(u32, Span)> {
        let (path, decl) = self.d.fn_span(f).map(|(f, s)| (f.to_string(), s))?;
        let file = self.file(&path);
        let (ty, cu, line) = (self.ty, self.cu, decl.line);
        let text = format!(
            "distinct !DISubprogram(name: \"{}\", linkageName: \"{}\", scope: !{file}, file: !{file}, line: {line}, type: !{ty}, scopeLine: {line}, spFlags: DISPFlagDefinition | DISPFlagOptimized, unit: !{cu})",
            escape_bytes(f.name.as_bytes()), escape_bytes(symbol.as_bytes())
        );
        Some((self.node(&text), decl))
    }
}

/// The quoted `@"..."` symbol of a `define` line.
fn define_symbol(line: &str) -> Option<&str> {
    let start = line.find("@\"")?;
    let end = start + 2 + line.get(start + 2..)?.find('"')?;
    line.get(start..=end)
}

// @sace-calls define_symbol
// @sace-calls subprogram
// @sace-calls loc
/// `text` with `!dbg` on every `define` of a known function and on every instruction in it
/// (located by the preceding `; dbg` marker, else the declaration); markers are dropped.
fn ll_dbg_lines(text: &str, md: &mut LlMeta<'_>, syms: &BTreeMap<String, (&MirFunction, String)>) -> String {
    let mut out = String::with_capacity(text.len() + text.len() / 4);
    let (mut scope, mut loc) = (None, 0);
    for line in text.lines() {
        if line.starts_with("define ") {
            scope = define_symbol(line).and_then(|g| syms.get(g)).and_then(|(f, sym)| md.subprogram(f, sym));
            if let (Some((sp, decl)), Some(head)) = (scope, line.strip_suffix(" {")) {
                loc = md.loc(decl, sp);
                let _ = writeln!(out, "{head} !dbg !{sp} {{");
                continue;
            }
        } else if line == "}" {
            scope = None;
        } else if let Some(at) = line.strip_prefix("  ; dbg ") {
            let mut nums = at.split(' ').map(|n| n.parse::<u32>().unwrap_or(0));
            let at = Span::new(nums.next().unwrap_or(0), nums.next().unwrap_or(0));
            if let Some((sp, _)) = scope {
                loc = md.loc(at, sp);
            }
            continue;
        } else if scope.is_some() && line.starts_with("  ") && !line.starts_with("   ") && !line.starts_with("  ;") && !line.ends_with('[') {
            let _ = writeln!(out, "{line}, !dbg !{loc}");
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

// @sace-calls ll_dbg_lines
// @sace-calls file
// @sace-calls node
// @sace-calls callable_symbol
// @sace-calls mangle_symbol
/// With `-g`, locate the functions of `out` and append the DWARF v5 metadata and the trap site
/// table (metadata ids follow the loop ids of `st`). Without `-g`, `out` is unchanged.
pub(super) fn ll_finish_module(out: &mut String, st: &mut ModState, mir: &MirModule) {
    let Some(d) = st.dbg.take() else { return };
    let mut syms = BTreeMap::new();
    for f in &mir.functions {
        for sym in [callable_symbol(&f.name, false), format!(".sal.body.{}", mangle_symbol(&f.name))] {
            syms.insert(global(&sym), (f, sym));
        }
    }
    let first = 2 * st.fast_loops + 1;
    let mut md = LlMeta { d: &d, nodes: String::new(), next: first + 5, cu: first, ty: first + 1, files: BTreeMap::new(), locs: BTreeMap::new() };
    let primary = md.file(&d.primary);
    *out = ll_dbg_lines(out, &mut md, &syms);
    let entries: Vec<String> = d.sites.iter().map(|(text, len)| format!("{{ ptr, i64 }} {{ ptr {text}, i64 {len} }}")).collect();
    let _ = writeln!(out, "\n@.sal.sites = private unnamed_addr constant [{} x {{ ptr, i64 }}] [{}], align 8", entries.len(), entries.join(", "));
    let _ = write!(
        out,
        "\n!llvm.dbg.cu = !{{!{first}}}\n!llvm.module.flags = !{{!{}, !{}}}\n\
         !{first} = distinct !DICompileUnit(language: DW_LANG_C11, file: !{primary}, producer: \"sal 1.1.4\", isOptimized: true, runtimeVersion: 0, emissionKind: FullDebug)\n\
         !{} = !DISubroutineType(types: !{})\n!{} = !{{}}\n!{} = !{{i32 7, !\"Dwarf Version\", i32 5}}\n!{} = !{{i32 2, !\"Debug Info Version\", i32 3}}\n{}",
        first + 3, first + 4, first + 1, first + 2, first + 2, first + 3, first + 4, md.nodes
    );
}
