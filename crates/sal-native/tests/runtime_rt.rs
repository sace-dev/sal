mod common;

use cranelift_codegen::ir::{AbiParam, InstBuilder, types};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{Linkage, Module as ClifModule};
use sal_native::runtime::{
    live_decimal_bytes_allocations, reset_runtime_state, runtime_symbols, sal_rt_bytes_drop,
    sal_rt_bytes_new, sal_rt_dec_add, sal_rt_dec_drop, sal_rt_dec_eq, sal_rt_dec_from_f64, sal_rt_dec_hash,
    sal_rt_dec_from_int, sal_rt_dec_from_scaled, sal_rt_dec_from_str, sal_rt_dec_from_u64,
    sal_rt_dec_keep, sal_rt_dec_mantissa, sal_rt_dec_mark, sal_rt_dec_release_from,
    sal_rt_dec_to_int, sal_rt_dec_to_u64, sal_rt_has_arith_error,
    sal_rt_io_print_i64, sal_rt_io_print_str, sal_rt_list_get, sal_rt_list_len, sal_rt_list_new,
    sal_rt_list_push, sal_rt_list_set, sal_rt_live_allocations, sal_rt_map_get, sal_rt_map_has,
    sal_rt_map_len, sal_rt_map_new, sal_rt_map_set, sal_rt_pool_alloc, sal_rt_pool_capacity,
    sal_rt_pool_drop, sal_rt_pool_get, sal_rt_pool_is_live, sal_rt_pool_len, sal_rt_pool_new,
    sal_rt_pool_set, sal_rt_str_byte_at, sal_rt_str_concat, sal_rt_str_eq, sal_rt_str_from_utf8,
    sal_rt_str_len, sal_rt_str_slice, sal_rt_take_arith_error, sal_rt_hash_init, sal_rt_hash_mix,
};
use sal_core::numeric::{ArithError, Decimal128};
use sal_mir::rt_manifest::{RT_MANIFEST, rt_symbol};
use std::collections::BTreeSet;

fn alloc_str(s: &str) -> i64 {
    let bytes = s.as_bytes();
    // SAFETY: `bytes` is a valid slice for `bytes.len()` readable bytes.
    unsafe { sal_rt_str_from_utf8(bytes.as_ptr(), bytes.len() as i64) }
}

fn alloc_dec_str(s: &str) -> i64 {
    let bytes = s.as_bytes();
    // SAFETY: `bytes` is a valid slice for `bytes.len()` readable bytes.
    unsafe { sal_rt_dec_from_str(bytes.as_ptr(), bytes.len() as i64) }
}

#[test]
fn string_ops_and_bounds_safety() {
    let _guard = common::lock_and_reset();

    let h1 = alloc_str("hello");
    let h2 = alloc_str(" world");
    let expected = alloc_str("hello world");
    assert!(h1 >= 1 && h2 > h1);
    assert_eq!(sal_rt_str_len(h1), 5);
    assert_eq!(sal_rt_str_byte_at(h1, 0), i64::from(b'h'));
    assert_eq!(sal_rt_str_byte_at(h1, 4), i64::from(b'o'));
    assert_eq!(sal_rt_str_byte_at(h1, -1), -1);
    assert_eq!(sal_rt_str_byte_at(h1, 5), -1);
    assert_eq!(sal_rt_str_byte_at(0, 0), -1);
    assert_eq!(sal_rt_str_len(9999), 0);

    let joined = sal_rt_str_concat(h1, h2);
    assert_eq!(sal_rt_str_len(joined), 11);
    assert_eq!(sal_rt_str_eq(joined, expected), 1);
    assert_eq!(sal_rt_str_eq(h1, h2), 0);
    assert_eq!(sal_rt_str_eq(0, 0), 0);
    assert_eq!(sal_rt_str_concat(h1, 9999), 0);

    let mid = sal_rt_str_slice(joined, 6, 11);
    let world = alloc_str("world");
    assert_eq!(sal_rt_str_eq(mid, world), 1);
    let _ = sal_rt_take_arith_error();
    let live_before = sal_rt_live_allocations();
    assert_eq!(sal_rt_str_slice(h1, -10, 99), 0);
    assert_eq!(sal_rt_take_arith_error(), 5, "an out-of-range slice traps Bounds");
    assert_eq!(sal_rt_str_slice(h1, 4, 2), 0);
    assert_eq!(sal_rt_take_arith_error(), 5);
    assert_eq!(sal_rt_str_slice(9999, 0, 2), 0);
    assert_eq!(sal_rt_take_arith_error(), 1);
    assert_eq!(sal_rt_live_allocations(), live_before);

    // SAFETY: Null pointer is rejected for len > 0 and accepted as empty for len == 0.
    let empty_null = unsafe { sal_rt_str_from_utf8(std::ptr::null(), 0) };
    assert_eq!(empty_null, world + 1);
    assert_eq!(sal_rt_str_len(empty_null), 0);
    assert_eq!(sal_rt_str_eq(empty_null, alloc_str("")), 1);
    assert_eq!(unsafe { sal_rt_str_from_utf8(std::ptr::null(), 4) }, 0);
    assert_eq!(unsafe { sal_rt_str_from_utf8(b"abc".as_ptr(), -1) }, 0);
}

#[test]
fn list_ops_and_bounds_safety() {
    let _guard = common::lock_and_reset();

    let list = sal_rt_list_new();
    let other = sal_rt_list_new();
    assert_eq!(sal_rt_list_len(list), 0);
    assert_eq!(sal_rt_list_push(list, 10), 1);
    assert_eq!(sal_rt_list_push(list, 20), 2);
    assert_eq!(sal_rt_list_push(list, 30), 3);
    assert_eq!(sal_rt_list_len(list), 3);
    assert_eq!(sal_rt_list_len(other), 0);

    assert_eq!(sal_rt_list_get(list, 0), 10);
    assert_eq!(sal_rt_list_get(list, 2), 30);
    assert_eq!(sal_rt_list_get(list, -1), 0);
    assert_eq!(sal_rt_list_get(list, 3), 0);
    assert_eq!(sal_rt_list_get(9999, 0), 0);

    assert_eq!(sal_rt_list_set(list, 1, 99), 1);
    assert_eq!(sal_rt_list_get(list, 1), 99);
    assert_eq!(sal_rt_list_set(list, -1, 7), 0);
    assert_eq!(sal_rt_list_set(list, 3, 7), 0);
    assert_eq!(sal_rt_list_set(9999, 0, 7), 0);
    assert_eq!(sal_rt_list_push(9999, 5), 0);
    assert_eq!(sal_rt_list_len(9999), 0);
}

#[test]
fn pool_arena_ops_and_bounds_safety() {
    let _guard = common::lock_and_reset();

    let pool = sal_rt_pool_new();
    assert_eq!(sal_rt_pool_len(pool), 0);
    let id0 = sal_rt_pool_alloc(pool, 100);
    let id1 = sal_rt_pool_alloc(pool, 200);
    let id2 = sal_rt_pool_alloc(pool, 300);
    // Ids carry the slot index in their low 24 bits and a process-unique generation above.
    assert_eq!([id0, id1, id2].map(|id| id & 0xFF_FFFF), [0, 1, 2]);
    assert_eq!(sal_rt_pool_len(pool), 3);

    assert_eq!(sal_rt_pool_get(pool, id0), 100);
    assert_eq!(sal_rt_pool_get(pool, id2), 300);
    assert_eq!(sal_rt_pool_get(pool, -1), 0);
    assert_eq!(sal_rt_pool_get(pool, 3), 0);
    assert_eq!(sal_rt_pool_get(9999, 0), 0);

    assert_eq!(sal_rt_pool_set(pool, id1, 250), 1);
    assert_eq!(sal_rt_pool_get(pool, id1), 250);
    assert_eq!(sal_rt_pool_set(pool, -1, 1), 0);
    assert_eq!(sal_rt_pool_set(pool, 3, 1), 0);
    assert_eq!(sal_rt_pool_set(9999, 0, 1), 0);
    assert_eq!(sal_rt_pool_alloc(9999, 42), -1);
    assert_eq!(sal_rt_pool_len(9999), 0);
    assert_eq!(sal_rt_pool_is_live(pool, id0), 1);
    assert_eq!(sal_rt_pool_capacity(pool), 65_536);
}

#[test]
fn map_ops_determinism_and_safety() {
    let _guard = common::lock_and_reset();

    let map = sal_rt_map_new();
    assert_eq!(sal_rt_map_len(map), 0);
    assert_eq!(sal_rt_map_has(map, 10), 0);
    assert_eq!(sal_rt_map_get(map, 10), 0);

    assert_eq!(sal_rt_map_set(map, -42, 777), 1);
    assert_eq!(sal_rt_map_set(map, 7, 0), 1);
    assert_eq!(sal_rt_map_len(map), 2);
    assert_eq!(sal_rt_map_has(map, -42), 1);
    assert_eq!(sal_rt_map_get(map, -42), 777);
    assert_eq!(sal_rt_map_has(map, 7), 1);
    assert_eq!(sal_rt_map_get(map, 7), 0);

    assert_eq!(sal_rt_map_set(map, -42, 888), 1);
    assert_eq!(sal_rt_map_len(map), 2);
    assert_eq!(sal_rt_map_get(map, -42), 888);

    assert_eq!(sal_rt_map_set(9999, 1, 2), 0);
    assert_eq!(sal_rt_map_get(9999, 1), 0);
    assert_eq!(sal_rt_map_has(9999, 1), 0);
    assert_eq!(sal_rt_map_len(9999), 0);
}

#[test]
fn io_shims_and_reset_isolation() {
    let _guard = common::lock_and_reset();

    let msg = alloc_str("sal-rt-ok");
    // SAFETY: Slice is valid for 2 readable bytes (tests lossy UTF-8 handling).
    let raw_bytes = unsafe { sal_rt_str_from_utf8([0xff_u8, b'A'].as_ptr(), 2) };
    assert_eq!(sal_rt_io_print_i64(42), 0);
    assert_eq!(sal_rt_io_print_str(msg), 0);
    assert_eq!(sal_rt_io_print_str(raw_bytes), 0);
    assert_eq!(sal_rt_io_print_str(99999), -1);

    reset_runtime_state();
    assert_eq!(sal_rt_str_len(msg), 0);
    assert_eq!(sal_rt_str_byte_at(msg, 0), -1);
    // Handles keep the thread tag (bits 40..) across a reset; the counter restarts at 1.
    assert_eq!(sal_rt_list_new() & 0xFF_FFFF_FFFF, 1);
}

// @sace-calls runtime_symbols
// @sace-calls rt_symbol
/// The registered runtime table and `RT_MANIFEST` match 1-to-1: no missing, extra, duplicate,
/// reordered, or null entry.
#[test]
fn runtime_symbols_are_complete_and_unique() {
    let symbols = runtime_symbols();
    let registered: Vec<&str> = symbols.iter().map(|(name, _)| *name).collect();
    let manifest: Vec<&str> = RT_MANIFEST.iter().map(|spec| spec.name).collect();
    let seen: BTreeSet<&str> = registered.iter().copied().collect();
    let declared: BTreeSet<&str> = manifest.iter().copied().collect();
    assert_eq!(seen.len(), registered.len(), "duplicate registered runtime symbol");
    assert_eq!(declared.len(), manifest.len(), "duplicate RT_MANIFEST symbol");
    let missing: Vec<&str> = declared.difference(&seen).copied().collect();
    let extra: Vec<&str> = seen.difference(&declared).copied().collect();
    assert!(missing.is_empty() && extra.is_empty(), "missing {missing:?}, extra {extra:?}");
    assert_eq!(registered, manifest, "runtime_symbols order differs from RT_MANIFEST");
    for (name, ptr) in &symbols {
        assert!(!ptr.is_null(), "null function pointer for {name}");
        assert!(rt_symbol(name).is_some(), "{name} is not in RT_MANIFEST");
    }
}

#[test]
fn decimal_u64_sticky_error_and_parse_trailing_zeros() {
    let _guard = common::lock_and_reset();

    assert_eq!(
        Decimal128::parse_str("1.00000000000000000000000000000"),
        Ok(Decimal128::from_int(1))
    );
    assert_eq!(
        Decimal128::parse_str("0.00000000000000000000000000000"),
        Ok(Decimal128::from_int(0))
    );
    assert!(Decimal128::parse_str(
        "9999999999999999999999999999999999.00000000000000000000000000000"
    ).is_ok());
    assert_eq!(
        Decimal128::parse_str("0.00000000000000000000000000001"),
        Err(ArithError::ScaleOverflow)
    );
    assert_eq!(
        Decimal128::parse_str("10000000000000000000000000000000000"),
        Err(ArithError::Overflow)
    );
    let d_umax = Decimal128::from_u64(u64::MAX);
    assert_eq!(d_umax.to_u64_checked(), Ok(u64::MAX));
    assert_eq!(d_umax.to_i64_checked(), Err(ArithError::OutOfRange));

    let h_umax = sal_rt_dec_from_u64(u64::MAX.cast_signed());
    let h_expected = alloc_dec_str("18446744073709551615");
    let h_neg1 = sal_rt_dec_from_int(-1);
    assert_eq!(sal_rt_dec_eq(h_umax, h_expected), 1);
    assert_eq!(sal_rt_dec_eq(h_umax, h_neg1), 0);
    assert_eq!(sal_rt_dec_to_u64(h_umax), u64::MAX.cast_signed());
    assert_eq!(sal_rt_has_arith_error(), 0);

    // Out-of-range casts, mantissa overflow, decimal add overflow, bad f64/scaled set sticky flag.
    assert_eq!(sal_rt_dec_to_int(h_umax), 0);
    assert_eq!(sal_rt_has_arith_error(), 3, "an out-of-range conversion traps Cast");
    assert_eq!(sal_rt_take_arith_error(), 3);
    assert_eq!(sal_rt_has_arith_error(), 0);

    assert_eq!(sal_rt_dec_mantissa(h_umax), 0);
    assert_eq!(sal_rt_take_arith_error(), 1);
    assert_eq!(sal_rt_dec_to_u64(h_neg1), 0);
    assert_eq!(sal_rt_take_arith_error(), 3);

    let h_max = alloc_dec_str("9999999999999999999999999999999999");
    let h_one = sal_rt_dec_from_int(1);
    assert_eq!(sal_rt_dec_add(h_max, h_one), 0);
    assert_eq!(sal_rt_take_arith_error(), 1);
    assert_eq!(sal_rt_dec_from_f64(f64::NAN), 0);
    assert_eq!(sal_rt_take_arith_error(), 3);
    assert_eq!(sal_rt_dec_from_scaled(1, 29), 0);
    assert_eq!(sal_rt_has_arith_error(), 3);
    reset_runtime_state();
    assert_eq!(sal_rt_has_arith_error(), 0);
}

#[test]
fn pool_dec_bytes_drop_and_utf8_str_slice() {
    let _guard = common::lock_and_reset();

    let pool = sal_rt_pool_new();
    let dec = sal_rt_dec_from_u64(u64::MAX.cast_signed()); // wide: table-backed, not a packed word
    let buf = sal_rt_bytes_new();
    assert_eq!(live_decimal_bytes_allocations(), 2);
    assert_eq!(sal_rt_live_allocations(), 3);
    assert_eq!(sal_rt_pool_drop(pool), 1);
    assert_eq!(sal_rt_pool_drop(pool), 0);
    assert_eq!(sal_rt_pool_len(pool), 0);
    assert_eq!(sal_rt_dec_drop(dec), 1);
    assert_eq!(sal_rt_dec_drop(dec), 0);
    assert_eq!(sal_rt_bytes_drop(buf), 1);
    assert_eq!(sal_rt_bytes_drop(buf), 0);
    assert_eq!(live_decimal_bytes_allocations(), 0);
    assert_eq!(sal_rt_live_allocations(), 0);

    // Multi-byte UTF-8: "café🦀" => c(0), a(1), f(2), é(3..5), 🦀(5..9).
    let s = alloc_str("café🦀");
    assert_eq!(sal_rt_str_eq(sal_rt_str_slice(s, 0, 3), alloc_str("caf")), 1);
    assert_eq!(sal_rt_str_eq(sal_rt_str_slice(s, 3, 5), alloc_str("é")), 1);
    let sliced_crab = sal_rt_str_slice(s, 5, 9);
    let crab = alloc_str("🦀");
    assert_eq!(sal_rt_str_eq(sliced_crab, crab), 1);
    let _ = sal_rt_take_arith_error();
    for (lo, hi) in [(-5, 99), (0, 4), (4, 5), (5, 7)] {
        assert_eq!(sal_rt_str_slice(s, lo, hi), 0);
        assert_eq!(sal_rt_take_arith_error(), 5);
    }
    assert_eq!(alloc_str("ok"), crab + 1);
    assert_eq!(sal_rt_live_allocations(), 0);
}

#[test]
fn cranelift_jit_executes_registered_runtime_symbols() -> Result<(), Box<dyn std::error::Error>> {
    let _guard = common::lock_and_reset();

    let mut flags = settings::builder();
    flags.set("opt_level", "speed")?;
    flags.set("is_pic", "false")?;
    let isa = cranelift_native::builder()
        .map_err(|msg| std::io::Error::other(msg.to_string()))?
        .finish(settings::Flags::new(flags))?;
    let frontend_config = isa.frontend_config();
    let mut jit_builder = JITBuilder::with_isa(isa, cranelift_module::default_libcall_names());
    for (name, ptr) in runtime_symbols() {
        jit_builder.symbol(name, ptr);
    }
    let mut module = JITModule::new(jit_builder);

    let mut sig_new = module.make_signature();
    sig_new.returns.push(AbiParam::new(types::I64));
    let fn_new = module.declare_function("sal_rt_list_new", Linkage::Import, &sig_new)?;

    let mut sig_two = module.make_signature();
    sig_two.params.push(AbiParam::new(types::I64));
    sig_two.params.push(AbiParam::new(types::I64));
    sig_two.returns.push(AbiParam::new(types::I64));
    let fn_push = module.declare_function("sal_rt_list_push", Linkage::Import, &sig_two)?;
    let fn_get = module.declare_function("sal_rt_list_get", Linkage::Import, &sig_two)?;
    let fn_set_new = module.declare_function("sal_rt_set_new", Linkage::Import, &sig_new)?;
    let fn_set_insert = module.declare_function("sal_rt_set_insert", Linkage::Import, &sig_two)?;
    let fn_set_get_at = module.declare_function("sal_rt_set_get_at", Linkage::Import, &sig_two)?;

    let mut entry_sig = module.make_signature();
    entry_sig.returns.push(AbiParam::new(types::I64));
    let entry_id = module.declare_function("jit_rt_smoke", Linkage::Export, &entry_sig)?;

    let mut ctx = module.make_context();
    ctx.func.signature = entry_sig;
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut fb = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
    let block = fb.create_block();
    fb.switch_to_block(block);
    fb.seal_block(block);

    let r_new = module.declare_func_in_func(fn_new, fb.func);
    let r_push = module.declare_func_in_func(fn_push, fb.func);
    let r_get = module.declare_func_in_func(fn_get, fb.func);
    let r_set_new = module.declare_func_in_func(fn_set_new, fb.func);
    let r_set_insert = module.declare_func_in_func(fn_set_insert, fb.func);
    let r_set_get_at = module.declare_func_in_func(fn_set_get_at, fb.func);
    let call_new = fb.ins().call(r_new, &[]);
    let handle = fb.inst_results(call_new)[0];
    let val = fb.ins().iconst(types::I64, 1337);
    let _ = fb.ins().call(r_push, &[handle, val]);
    let zero = fb.ins().iconst(types::I64, 0);
    let call_get = fb.ins().call(r_get, &[handle, zero]);
    let listed = fb.inst_results(call_get)[0];
    let call_set_new = fb.ins().call(r_set_new, &[]);
    let set = fb.inst_results(call_set_new)[0];
    let _ = fb.ins().call(r_set_insert, &[set, listed]);
    let call_set_get = fb.ins().call(r_set_get_at, &[set, zero]);
    let out = fb.inst_results(call_set_get)[0];
    fb.ins().return_(&[out]);
    fb.finalize(frontend_config);

    module.define_function(entry_id, &mut ctx)?;
    module.clear_context(&mut ctx);
    module.finalize_definitions()?;

    let ptr = module.get_finalized_function(entry_id);
    // SAFETY: `jit_rt_smoke` was compiled with C-ABI `() -> i64` and finalized by `module`.
    let result = unsafe {
        let f: extern "C" fn() -> i64 = std::mem::transmute(ptr);
        f()
    };
    assert_eq!(result, 1337);
    Ok(())
}

#[test]
fn decimal_frame_release_is_thread_isolated() {
    let _guard = common::lock_and_reset();
    let b1 = std::sync::Arc::new(std::sync::Barrier::new(2));
    let b2 = std::sync::Arc::new(std::sync::Barrier::new(2));
    let (tb1, tb2) = (std::sync::Arc::clone(&b1), std::sync::Arc::clone(&b2));

    let other = std::thread::spawn(move || {
        let mark = sal_rt_dec_mark();
        let h_other = sal_rt_dec_from_scaled(7_770_000_000_000_000_000, 16); // 777, table-backed
        tb1.wait();
        tb2.wait();
        // Main thread already released its own frame; our handle MUST still be live!
        assert_eq!(sal_rt_dec_to_int(h_other), 777);
        assert_eq!(sal_rt_dec_release_from(mark, -1), 1);
    });

    let mark_main = sal_rt_dec_mark();
    let h_temp = sal_rt_dec_from_scaled(1_110_000_000_000_000_000, 16);
    let h_kept = sal_rt_dec_from_scaled(2_220_000_000_000_000_000, 16);
    b1.wait();
    // Release main thread's frame while keeping h_kept; must NOT disturb `other` thread's 777.
    assert_eq!(sal_rt_dec_keep(h_kept), 0);
    assert_eq!(sal_rt_dec_release_from(mark_main, -1), 1);
    assert_eq!(sal_rt_dec_to_int(h_kept), 222);
    assert_eq!(sal_rt_dec_drop(h_temp), 0);
    b2.wait();

    other.join().expect("other thread panicked");
    assert_eq!(sal_rt_dec_release_from(mark_main, -1), 1);
    assert_eq!(sal_rt_live_allocations(), 0);
}

/// `sal_rt_dec_hash` folds the interpreter's normalized `Decimal` words: trailing zeros are
/// stripped from the full `i128` mantissa (no `Int` overflow), so equal values hash alike.
#[test]
fn decimal_hash_normalizes_wide_mantissas_like_the_interpreter() {
    let _guard = common::lock_and_reset();
    let fold = |words: &[i64]| words.iter().fold(sal_rt_hash_init(), |acc, w| sal_rt_hash_mix(acc, *w));
    let hash = |text: &str| sal_rt_dec_hash(sal_rt_hash_init(), alloc_dec_str(text));
    assert_eq!(hash("1000000000000000000.0"), hash("1000000000000000000"));
    assert_eq!(hash("1000000000000000000.0"), fold(&[1_000_000_000_000_000_000, 0, 0]));
    assert_eq!(hash("-0.0"), hash("0"));
    assert_eq!(hash("0.000"), fold(&[0, 0, 0]));
    assert_eq!(hash("1.50"), hash("1.5"));
    assert_eq!(hash("-2.50"), fold(&[-25, -1, 1]));
    let wide: i128 = 100_000_000_000_000_000_001;
    let lo = u64::try_from(wide.cast_unsigned() & u128::from(u64::MAX)).unwrap_or(0).cast_signed();
    assert_eq!(hash("1.00000000000000000001"), fold(&[lo, 5, 20]));
    assert_eq!(sal_rt_take_arith_error(), 0);
    let invalid = sal_rt_dec_hash(7, -12_345);
    assert_eq!(invalid, [0, 0, 0].iter().fold(7, |acc, w| sal_rt_hash_mix(acc, *w)));
    assert_eq!(sal_rt_take_arith_error(), 1, "an invalid handle sets the sticky error flag");
}

/// SAL 1.1.5 `sal_std_*` bridge: in-place `Bytes` reads, fresh copies, UTF-8 validation.
#[test]
fn stdlib_bridge_reads_in_place_and_mints_fresh_validated_handles() {
    use sal_native::runtime::{sal_rt_bytes_data as data, sal_rt_bytes_from_slice as from, sal_rt_bytes_len as len, sal_rt_str_from_utf8_owned as owned};
    let _guard = common::lock_and_reset();
    let src = sal_native::runtime::sal_rt_bytes_from_str(alloc_str("h\u{e9}llo"));
    let ptr = data(src) as *const u8;
    assert!(!ptr.is_null() && data(src) == data(src) && len(src) == 6 && data(0) == 0);
    // SAFETY: `ptr` addresses the 6 live bytes of `src`; a null pointer is only read for `len == 0`.
    let (copy, text, empty, neg) = unsafe { (from(ptr, 6), owned(ptr, 6), from(std::ptr::null(), 0), from(ptr, -1)) };
    assert!(copy != src && len(copy) == 6 && sal_rt_str_len(text) == 6 && len(empty) == 0 && neg == 0);
    assert_eq!(sal_rt_take_arith_error(), 5, "a negative length traps Bounds");
    // SAFETY: `ptr` still addresses 6 live bytes; a lone `0xC3` lead byte is not valid UTF-8.
    assert_eq!((unsafe { owned(ptr.wrapping_add(1), 1) }, sal_rt_take_arith_error()), (0, 3), "invalid UTF-8 traps Cast");
    assert_eq!((sal_rt_bytes_drop(copy) + sal_rt_bytes_drop(empty) + sal_rt_bytes_drop(src), sal_rt_live_allocations()), (3, 0));
}
