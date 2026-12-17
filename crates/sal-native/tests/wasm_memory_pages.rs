mod common;

use common::{check_sal, node_available, run_node_wasm_with_loader};
use sal_native::{
    MAX_WASM_MEMORY_PAGES, MIN_WASM_MEMORY_PAGES, WasmBuildOptions, WasmError,
    compile_module_wasm, compile_module_wasm_with_options,
};

fn read_uleb32(bytes: &[u8], pos: &mut usize) -> u32 {
    let mut val = 0u32;
    let mut shift = 0u32;
    loop {
        let b = bytes[*pos];
        *pos += 1;
        val |= u32::from(b & 0x7F) << shift;
        if b & 0x80 == 0 {
            return val;
        }
        shift += 7;
    }
}

fn read_sleb32(bytes: &[u8], pos: &mut usize) -> i32 {
    let mut val = 0i32;
    let mut shift = 0u32;
    loop {
        let b = bytes[*pos];
        *pos += 1;
        val |= i32::from(b & 0x7F) << shift;
        shift += 7;
        if b & 0x80 == 0 {
            if shift < 32 && (b & 0x40) != 0 {
                val |= !0i32 << shift;
            }
            return val;
        }
    }
}

fn find_section(bytes: &[u8], target_id: u8) -> Option<&[u8]> {
    assert_eq!(&bytes[..8], b"\0asm\x01\0\0\0", "invalid WASM header");
    let mut pos = 8;
    while pos < bytes.len() {
        let id = bytes[pos];
        pos += 1;
        let len = read_uleb32(bytes, &mut pos) as usize;
        let payload = &bytes[pos..pos + len];
        if id == target_id {
            return Some(payload);
        }
        pos += len;
    }
    None
}

fn memory_initial_pages(bytes: &[u8]) -> u32 {
    let sec = find_section(bytes, 5).expect("WASM module must contain Section 5 (Memory)");
    let mut pos = 0;
    let count = read_uleb32(sec, &mut pos);
    assert_eq!(count, 1, "expected 1 memory declaration");
    let flags = sec[pos];
    pos += 1;
    assert_eq!(flags, 0x00, "expected min-only memory limits");
    read_uleb32(sec, &mut pos)
}

fn initial_sp_global(bytes: &[u8]) -> i32 {
    let sec = find_section(bytes, 6).expect("WASM module must contain Section 6 (Global)");
    let mut pos = 0;
    let count = read_uleb32(sec, &mut pos);
    assert!(count >= 1, "expected at least 1 global ($sp)");
    assert_eq!(sec[pos], 0x7F, "expected i32 global type");
    assert_eq!(sec[pos + 1], 0x01, "expected mutable $sp global");
    assert_eq!(sec[pos + 2], 0x41, "expected i32.const init expr");
    pos += 3;
    let init = read_sleb32(sec, &mut pos);
    assert_eq!(sec[pos], 0x0B, "expected end opcode");
    init
}

#[test]
fn wasm_memory_pages_emits_section5_and_initial_sp_and_runs() {
    let module = check_sal(
        "function addOne(x: Int) returns Int\n\
           return x + 1\n\
         end\n",
    );

    let default_art = compile_module_wasm(&module).expect("compile default wasm");
    assert_eq!(memory_initial_pages(&default_art.bytes), MIN_WASM_MEMORY_PAGES);
    assert_eq!(initial_sp_global(&default_art.bytes), 65_536);

    let opts = WasmBuildOptions {
        initial_memory_pages: Some(16),
        opt_size: true,
        release: true,
        ..WasmBuildOptions::default()
    };
    let custom_art = compile_module_wasm_with_options(&module, opts).expect("compile 16-page wasm");
    assert_eq!(memory_initial_pages(&custom_art.bytes), 16);
    assert_eq!(initial_sp_global(&custom_art.bytes), 16 * 65_536);

    let max_art = compile_module_wasm_with_options(
        &module,
        WasmBuildOptions {
            initial_memory_pages: Some(MAX_WASM_MEMORY_PAGES),
            ..WasmBuildOptions::default()
        },
    )
    .expect("compile max-page wasm");
    assert_eq!(memory_initial_pages(&max_art.bytes), MAX_WASM_MEMORY_PAGES);
    assert_eq!(initial_sp_global(&max_art.bytes), 1024 * 65_536);

    if node_available() {
        run_node_wasm_with_loader(
            &custom_art.bytes,
            &custom_art.js_loader,
            true,
            "if (e.memory.buffer.byteLength !== 16 * 65536) throw new Error('expected 16 pages: ' + e.memory.buffer.byteLength);\n\
             if (e.__sal_sp_get() !== 16 * 65536) throw new Error('expected $sp at 16 pages: ' + e.__sal_sp_get());\n\
             if (e.addOne(41n) !== 42n) throw new Error('raw addOne(41)');\n\
             if (loaded.addOne(41) !== 42n) throw new Error('loader addOne(41)');",
        );
    }
}

#[test]
fn wasm_memory_pages_preserves_rodata_and_enforces_min_required_pages() {
    let rodata_mod = check_sal(
        "function lut(i: Int32) returns Int32\n\
           requires i >= 0 and i < 4\n\
           let table: Array<Int32, 4> = [10, 20, 30, 40]\n\
           return arrayGet(table, i)\n\
         end\n",
    );

    // Default layout with non-empty rodata uses 1 stack page + 1 rodata page = 2 pages.
    let def = compile_module_wasm(&rodata_mod).expect("compile default rodata wasm");
    assert_eq!(memory_initial_pages(&def.bytes), 2);
    assert_eq!(initial_sp_global(&def.bytes), 65_536);

    // Requesting fewer pages than 1 stack + rodata_pages must fail closed.
    let too_small = compile_module_wasm_with_options(
        &rodata_mod,
        WasmBuildOptions {
            initial_memory_pages: Some(1),
            ..WasmBuildOptions::default()
        },
    )
    .expect_err("1 page must be rejected when rodata requires 2 pages");
    assert!(matches!(too_small, WasmError::Module(_)), "unexpected error: {too_small}");

    // Requesting 16 pages allocates 15 stack pages + 1 rodata page placed at 15 * 64 KiB.
    let big = compile_module_wasm_with_options(
        &rodata_mod,
        WasmBuildOptions {
            initial_memory_pages: Some(16),
            ..WasmBuildOptions::default()
        },
    )
    .expect("compile 16-page rodata wasm");
    assert_eq!(memory_initial_pages(&big.bytes), 16);
    assert_eq!(initial_sp_global(&big.bytes), 15 * 65_536);

    if node_available() {
        run_node_wasm_with_loader(
            &big.bytes,
            &big.js_loader,
            true,
            "if (e.memory.buffer.byteLength !== 16 * 65536) throw new Error('expected 16 pages');\n\
             if (e.__sal_sp_get() !== 15 * 65536) throw new Error('expected $sp at 15 pages');\n\
             if (e.lut(0) !== 10 || e.lut(3) !== 40) throw new Error('rodata lookup failed');",
        );
    }
}

#[test]
fn wasm_memory_pages_allows_large_aggregates_and_rejects_out_of_range() {
    let big_src = "function firstElem(a: Array<Int, 9000>) returns Int\n\
                     return arrayGet(a, 0)\n\
                   end\n";
    let big_mod = check_sal(big_src);

    assert!(
        compile_module_wasm(&big_mod).is_err(),
        "72 KB array must fail closed at default 1 page"
    );

    let art = compile_module_wasm_with_options(
        &big_mod,
        WasmBuildOptions {
            initial_memory_pages: Some(16),
            ..WasmBuildOptions::default()
        },
    )
    .expect("72 KB array must compile with 16 pages");
    assert_eq!(memory_initial_pages(&art.bytes), 16);
    assert_eq!(initial_sp_global(&art.bytes), 16 * 65_536);

    if node_available() {
        run_node_wasm_with_loader(
            &art.bytes,
            &art.js_loader,
            true,
            "const view = new BigInt64Array(e.memory.buffer);\n\
             const baseBytes = 128 * 1024;\n\
             view[baseBytes / 8] = 123456n;\n\
             if (e.firstElem(baseBytes) !== 123456n) throw new Error('firstElem above 64 KiB failed');",
        );
    }

    for invalid in [0, MAX_WASM_MEMORY_PAGES + 1] {
        let err = compile_module_wasm_with_options(
            &big_mod,
            WasmBuildOptions {
                initial_memory_pages: Some(invalid),
                ..WasmBuildOptions::default()
            },
        )
        .expect_err("invalid page count must fail");
        assert!(matches!(err, WasmError::Module(_)), "unexpected error variant: {err}");
    }
}
