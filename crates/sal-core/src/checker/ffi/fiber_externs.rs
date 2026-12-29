//! The fiber runtime calls (`runtime/c_shim/sal_rt_fiber.h`, `sal_rt_chan.h`, `sal_rt_reactor.h`)
//! that a source may declare, exactly as the `fiberExterns` and `reactorExterns` tables of `sal3`
//! spell them. Pointers are `Int` in SAL,
//! so no `Secret<T>` can flow into one. Only sockets take a
//! heap handle, as exactly `String` or `Bytes`, and they also have to declare `net`. Each may wait or reach another thread,
//! so it has to declare `concurrent`.

use crate::ast::{FnSig, ParamMode, TypeExpr};

/// `(name, count of `read Int` parameters, returns `Int` instead of `Unit`)`.
const FIBER_EXTERNS: [(&str, usize, bool); 23] = [
    ("sal_rt_chan_clone_sender", 1, true),
    ("sal_rt_chan_close_receiver", 1, false),
    ("sal_rt_chan_close_sender", 1, false),
    ("sal_rt_chan_drop", 1, false),
    ("sal_rt_chan_new", 1, true),
    ("sal_rt_chan_new_plain", 1, true),
    ("sal_rt_chan_recv", 2, true),
    ("sal_rt_chan_send", 2, true),
    ("sal_rt_fiber_current", 0, true),
    ("sal_rt_fiber_is_cancelled", 0, true),
    ("sal_rt_fiber_park", 0, false),
    ("sal_rt_fiber_spawn", 3, true),
    ("sal_rt_fiber_wake", 1, false),
    ("sal_rt_fiber_yield", 0, false),
    ("sal_rt_sched_init", 1, false),
    ("sal_rt_sched_shutdown", 0, false),
    ("sal_rt_scope_cancel", 1, false),
    ("sal_rt_scope_enter", 0, true),
    ("sal_rt_scope_exit", 1, true),
    ("sal_rt_select", 2, true),
    ("sal_rt_share_promote", 1, true),
    ("sal_rt_worker_drain_remote", 0, false),
    ("sal_rt_worker_register", 0, false),
];

/// Sleeps and sockets: `(name, types of the `read` parameters, result)`.
const REACTOR_EXTERNS: [(&str, &[&str], &str); 14] = [
    ("sal_rt_fiber_sleep_ms", &["Int"], "Int"),
    ("sal_rt_net_close", &["Int"], "Int"),
    ("sal_rt_net_last_error", &[], "Int"),
    ("sal_rt_reactor_shutdown", &[], "Unit"),
    ("sal_rt_tcp_accept", &["Int", "Int"], "Int"),
    ("sal_rt_tcp_connect", &["String", "Int", "Int"], "Int"),
    ("sal_rt_tcp_listen", &["String", "Int"], "Int"),
    ("sal_rt_tcp_local_port", &["Int"], "Int"),
    ("sal_rt_tcp_read", &["Int", "Int", "Int"], "Bytes"),
    ("sal_rt_tcp_write", &["Int", "Bytes", "Int"], "Int"),
    ("sal_rt_udp_bind", &["String", "Int"], "Int"),
    ("sal_rt_udp_local_port", &["Int"], "Int"),
    ("sal_rt_udp_recv", &["Int", "Int", "Int"], "Bytes"),
    ("sal_rt_udp_send_to", &["Int", "String", "Int", "Bytes"], "Int"),
];

fn is_named(ty: &TypeExpr, want: &str) -> bool {
    matches!(ty, TypeExpr::Named(name) if name == want)
}

/// `true` if `sig` is exactly one of the [`REACTOR_EXTERNS`] and declares its effects: `net` for a
/// socket, and `alloc` for new `Bytes`.
// @sace-calls is_named
fn is_reactor_extern(sig: &FnSig, symbol: &str) -> bool {
    let declares = |effect: &str| sig.effects.effects.contains(effect);
    REACTOR_EXTERNS.iter().any(|&(name, params, ret)| {
        name == symbol
            && (declares("net") || name == "sal_rt_fiber_sleep_ms")
            && (declares("alloc") || ret != "Bytes")
            && params.len() == sig.params.len()
            && params.iter().zip(&sig.params).all(|(want, param)| param.mode == ParamMode::Read && is_named(&param.ty, want))
            && is_named(&sig.ret, ret)
    })
}

/// The cancel of a language `Scope`, which only `edit` can pass on.
// @sace-calls is_named
fn is_scope_cancel(sig: &FnSig, symbol: &str) -> bool {
    symbol == "sal_rt_scope_cancel"
        && matches!(sig.params.as_slice(), [scope] if scope.mode == ParamMode::Edit && is_named(&scope.ty, "Scope"))
        && is_named(&sig.ret, "Unit")
}

/// `true` if `sig` is exactly one of these calls and declares `concurrent`.
// @sace-calls is_named
// @sace-calls is_reactor_extern
// @sace-calls is_scope_cancel
pub(super) fn is_fiber_extern(sig: &FnSig, symbol: &str) -> bool {
    if !sig.effects.effects.contains("concurrent") {
        return false;
    }
    let is_chan_recv_edit = symbol == "sal_rt_chan_recv"
        && matches!(
            sig.params.as_slice(),
            [ch, out]
                if ch.mode == ParamMode::Read && is_named(&ch.ty, "Int")
                    && out.mode == ParamMode::Edit && is_named(&out.ty, "Int")
        )
        && is_named(&sig.ret, "Int");
    is_reactor_extern(sig, symbol) || is_scope_cancel(sig, symbol) || is_chan_recv_edit || FIBER_EXTERNS.iter().any(|&(name, count, returns_word)| {
        name == symbol
            && sig.params.len() == count
            && sig.params.iter().all(|param| param.mode == ParamMode::Read && is_named(&param.ty, "Int"))
            && is_named(&sig.ret, if returns_word { "Int" } else { "Unit" })
    })
}
