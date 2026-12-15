//! `EFFECT_SPECS`: the single table of SAL effect names and what each one means to the checker:
//! `Secret<T>` information-flow sinks, effects that may block or suspend the caller, and effects
//! that need a hosted (operating-system) target.

/// One SAL effect.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EffectSpec {
    pub name: &'static str,
    /// Releases data to the outside world: a `Secret<T>` may not flow into it.
    pub is_secret_sink: bool,
    /// May block or suspend the caller (`ResourceFacts::may_suspend`).
    pub may_suspend: bool,
    /// Needs a hosted target (an operating system or foreign runtime).
    pub is_hosted: bool,
}

const fn e(name: &'static str, is_secret_sink: bool, may_suspend: bool, is_hosted: bool) -> EffectSpec {
    EffectSpec { name, is_secret_sink, may_suspend, is_hosted }
}

/// Every effect a signature or function type may name, in canonical order.
pub const EFFECT_SPECS: &[EffectSpec] = &[
    e("alloc", false, false, false),
    e("io", true, true, true),
    e("log", true, false, true),
    e("net", true, true, true),
    e("hw", true, false, false),
    e("ffi", true, false, true),
];

/// Which [`EffectSpec`] flag a derived name list selects.
#[derive(Clone, Copy)]
enum Flag {
    Any,
    SecretSink,
    MaySuspend,
}

const fn selected(spec: EffectSpec, flag: Flag) -> bool {
    match flag {
        Flag::Any => true,
        Flag::SecretSink => spec.is_secret_sink,
        Flag::MaySuspend => spec.may_suspend,
    }
}

const fn count(flag: Flag) -> usize {
    let (mut i, mut n) = (0, 0);
    while i < EFFECT_SPECS.len() {
        if selected(EFFECT_SPECS[i], flag) {
            n += 1;
        }
        i += 1;
    }
    n
}

const fn names<const N: usize>(flag: Flag) -> [&'static str; N] {
    let mut out = [""; N];
    let (mut i, mut k) = (0, 0);
    while i < EFFECT_SPECS.len() {
        if selected(EFFECT_SPECS[i], flag) {
            out[k] = EFFECT_SPECS[i].name;
            k += 1;
        }
        i += 1;
    }
    out
}

/// Every effect name.
pub const EFFECT_NAMES: [&str; count(Flag::Any)] = names(Flag::Any);

/// Effects that release data to the outside world (`Secret<T>` sinks).
pub const SECRET_SINK_EFFECTS: [&str; count(Flag::SecretSink)] = names(Flag::SecretSink);

/// Effects that may block or suspend the caller.
pub const SUSPEND_EFFECTS: [&str; count(Flag::MaySuspend)] = names(Flag::MaySuspend);

/// The effect named `name`.
#[must_use]
pub fn effect_spec(name: &str) -> Option<EffectSpec> {
    EFFECT_SPECS.iter().copied().find(|spec| spec.name == name)
}

/// `name` is a known effect.
#[must_use]
pub fn is_known_effect(name: &str) -> bool {
    effect_spec(name).is_some()
}

/// The effects as a comma-separated list for diagnostics (`alloc, io, ...`).
#[must_use]
pub fn effect_list() -> String {
    EFFECT_NAMES.join(", ")
}

#[cfg(test)]
mod tests {
    use super::{EFFECT_NAMES, SECRET_SINK_EFFECTS, SUSPEND_EFFECTS, is_known_effect};
    use crate::ast::EffectSet;

    #[test]
    fn the_table_is_exactly_the_parser_effects() {
        for name in EFFECT_NAMES {
            assert!(EffectSet::is_valid_effect(name) && is_known_effect(name), "{name}");
        }
        assert!(!is_known_effect("async") && !EffectSet::is_valid_effect("async"));
        assert_eq!((SECRET_SINK_EFFECTS.len(), SUSPEND_EFFECTS), (5, ["io", "net"]));
    }
}
