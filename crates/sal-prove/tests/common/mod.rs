//! Shared helpers for `sal-prove` integration tests.

#![allow(dead_code)]

use sal_core::IntWidth;
use sal_mir::fir::{FirModule, SiteKind, lower_module_to_fir};
use sal_prove::interp::FirVal;
use sal_prove::tier0_module;
use std::path::PathBuf;

pub fn fir_of(src: &str) -> FirModule {
    let module = sal_core::parse_module(src).unwrap_or_else(|e| panic!("parse: {e}"));
    if let Err(e) = sal_core::check_module(&module) {
        panic!("check: {:?}", e.diagnostics);
    }
    lower_module_to_fir(&module, None).expect("fir")
}

pub fn tier0_proved(fir: &FirModule, owner: &str, kind: SiteKind) -> Vec<bool> {
    let t = tier0_module(fir);
    let sites = fir
        .function(owner)
        .map(|f| &f.sites)
        .or_else(|| fir.law(owner).map(|l| &l.sites))
        .expect("owner");
    let set = t.get(owner).expect("tier0 owner");
    sites.iter().filter(|s| s.kind == kind).map(|s| set.contains(&s.id)).collect()
}

pub fn site_id(fir: &FirModule, owner: &str, kind: SiteKind) -> String {
    let sites = fir
        .function(owner)
        .map(|f| &f.sites)
        .or_else(|| fir.law(owner).map(|l| &l.sites))
        .expect("owner");
    format!("{owner}#s{}", sites.iter().find(|s| s.kind == kind).expect("site").id.0)
}

pub fn width_edges(w: IntWidth) -> Vec<Vec<FirVal>> {
    let (min, max) = (w.min_val(), w.max_val());
    let alt = 0x5555_5555_5555_5555_i128 & max;
    [0, 1, -1, 2, min, max, alt, max - alt, min + 1, max - 1]
        .into_iter()
        .filter(|v| w.in_range(*v))
        .map(|v| vec![FirVal::Int(v, w)])
        .collect()
}

pub fn scratch_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sal_prove_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    dir
}
