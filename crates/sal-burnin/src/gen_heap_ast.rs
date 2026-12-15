//! Random AST generators for SAL heap runtime (`String`, `Bytes`, CoW `List`/`Map`,
//! generational `Pool`), valid `Secret<T>`/`must` programs, and adversarial negative cases.

use crate::rng::Rng;
use std::collections::BTreeMap;
use std::fmt::Write as _;

const STR_CORPUS: [&str; 10] = [
    "alpha", "SAL-42", "café", "🦀rust", "日本語", "naïve", "Δx=7", "héllo🚀", "aβγδ", "",
];

const SECRET_SINKS: [&str; 5] = ["log", "net", "io", "ffi", "hw"];
const CMP_OPS: [&str; 6] = ["==", "!=", "<", "<=", ">", ">="];

#[path = "gen_heap_decimal.rs"]
mod gen_heap_decimal;

use gen_heap_decimal::gen_decimal_case;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HeapAstFamily {
    StringBytes,
    CowListMap,
    GenPool,
    ValidSecretMust,
    Decimal,
}

#[derive(Debug, Clone)]
pub struct HeapAstCase {
    pub seed: u64,
    pub family: HeapAstFamily,
    pub source: String,
    pub entry_args: Vec<i64>,
    pub expected: i64,
    /// The checked interpreter faults where the native pool ABI returns a sentinel.
    pub expected_stale: bool,
    pub wasm_supported: bool,
}

#[derive(Debug, Clone)]
pub struct NegativeSecretMustCase {
    pub seed: u64,
    pub label: &'static str,
    pub source: String,
}

fn oracle_str_slice(text: &str, start: i64, end: i64) -> String {
    let len = text.len();
    let lo = usize::try_from(start).map_or(0, |s| s.min(len));
    let hi = usize::try_from(end).map_or(0, |e| e.min(len));
    if lo < hi { text.get(lo..hi).unwrap_or("").to_string() } else { String::new() }
}

fn oracle_str_byte(text: &str, idx: i64) -> i64 {
    usize::try_from(idx).ok().and_then(|i| text.as_bytes().get(i)).map_or(-1, |&b| i64::from(b))
}

fn gen_string_bytes_case(rng: &mut Rng, seed: u64) -> HeapAstCase {
    let mut s = String::from(
        "extern function sal_rt_bytes_drop(handle: Bytes) returns Int effects [alloc]\n\
         function entry() returns Int\n  effects [alloc]\ndo\n",
    );
    let mut strs = vec![
        STR_CORPUS[rng.range(STR_CORPUS.len())].to_string(),
        STR_CORPUS[rng.range(STR_CORPUS.len())].to_string(),
    ];
    let mut buf: Vec<u8> = Vec::new();
    let mut acc = rng.range_i64(-50, 50);
    let _ = writeln!(s, "  let s0 = \"{}\"\n  let s1 = \"{}\"\n  let b0: Bytes = bytesNew()\n  let mut acc = {acc}", strs[0], strs[1]);

    for step in 0..(5 + rng.range(4)) {
        match rng.range(5) {
            0 => {
                let (a, b) = (rng.range(strs.len()), rng.range(strs.len()));
                let joined = format!("{}{}", strs[a], strs[b]);
                let id = strs.len();
                acc += i64::try_from(joined.len()).unwrap_or(0);
                let _ = writeln!(s, "  let s{id} = stringConcat(s{a}, s{b})\n  acc = acc + stringLength(s{id})");
                strs.push(joined);
            }
            1 => {
                let a = rng.range(strs.len());
                let bounds: Vec<usize> = strs[a].char_indices().map(|(i, _)| i).chain(std::iter::once(strs[a].len())).collect();
                let (p0, p1) = (bounds[rng.range(bounds.len())], bounds[rng.range(bounds.len())]);
                let (lo, hi) = (i64::try_from(p0.min(p1)).unwrap_or(0), i64::try_from(p0.max(p1)).unwrap_or(0));
                let sub = oracle_str_slice(&strs[a], lo, hi);
                let id = strs.len();
                acc += i64::try_from(sub.len()).unwrap_or(0) + if sub == strs[a] { 7 } else { 1 };
                let _ = writeln!(s, "  let s{id} = stringSlice(s{a}, {lo}, {hi})\n  acc = acc + stringLength(s{id})\n  if stringEquals(s{id}, s{a})\n    acc = acc + 7\n  else\n    acc = acc + 1\n  end");
                strs.push(sub);
            }
            2 => {
                let a = rng.range(strs.len());
                if !strs[a].is_empty() {
                    let idx = i64::try_from(rng.range(strs[a].len())).unwrap_or(0);
                    acc += oracle_str_byte(&strs[a], idx);
                    let _ = writeln!(s, "  acc = acc + stringByteAt(s{a}, {idx})");
                }
            }
            3 => {
                let bv = u8::try_from(rng.range(256)).unwrap_or(0);
                buf.push(bv);
                acc += i64::try_from(buf.len()).unwrap_or(0);
                let _ = writeln!(s, "  let _bp{step} = bytesPush(b0, {bv})\n  acc = acc + bytesLength(b0)");
            }
            _ => {
                let bv = u8::try_from(rng.range(256)).unwrap_or(0);
                let blen = i64::try_from(buf.len()).unwrap_or(0);
                let idx = if !buf.is_empty() && rng.range(4) != 0 { rng.range_i64(0, blen - 1) } else if rng.next_bool() { -1 } else { blen + 1 };
                let ok = usize::try_from(idx).ok().and_then(|i| buf.get_mut(i)).is_some_and(|slot| { *slot = bv; true });
                acc += if ok { 17 } else { 3 };
                let _ = writeln!(s, "  if bytesSet(b0, {idx}, {bv})\n    acc = acc + 17\n  else\n    acc = acc + 3\n  end");
                if !buf.is_empty() {
                    let gi = rng.range(buf.len());
                    acc += i64::from(buf[gi]);
                    let _ = writeln!(s, "  acc = acc + (bytesGet(b0, {gi}) as Int)");
                }
            }
        }
    }

    let last = strs.len() - 1;
    let thresh = rng.range_i64(1, 10);
    let (b_then, b_else) = (u8::try_from(rng.range(200)).unwrap_or(1), u8::try_from(rng.range(200)).unwrap_or(2));
    let _ = writeln!(s, "  if stringLength(s{last}) >= {thresh}\n    let _bt = bytesPush(b0, {b_then})\n    acc = acc + stringByteAt(s{last}, 0) + bytesLength(b0)\n  else\n    let _be = bytesPush(b0, {b_else})\n    acc = acc + stringLength(s0) + bytesLength(b0)\n  end");
    if i64::try_from(strs[last].len()).unwrap_or(0) >= thresh {
        buf.push(b_then);
        acc += oracle_str_byte(&strs[last], 0) + i64::try_from(buf.len()).unwrap_or(0);
    } else {
        buf.push(b_else);
        acc += i64::try_from(strs[0].len()).unwrap_or(0) + i64::try_from(buf.len()).unwrap_or(0);
    }

    let (loop_n, base, mul) = (rng.range_i64(2, 5), rng.range_i64(0, 80), rng.range_i64(1, 19));
    let _ = writeln!(s, "  let mut i = 0\n  while i < {loop_n}\n    let bv: UInt8 = ({base} + i * {mul}) as UInt8\n    let _lp = bytesPush(b0, bv)\n    if i < stringLength(s{last})\n      acc = acc + stringByteAt(s{last}, i)\n    end\n    acc = acc + (bytesGet(b0, bytesLength(b0) - 1) as Int)\n    i = i + 1\n  end");
    for i in 0..loop_n {
        let bv = u8::try_from(base + i * mul).unwrap_or(0);
        buf.push(bv);
        if usize::try_from(i).is_ok_and(|k| k < strs[last].len()) { acc += oracle_str_byte(&strs[last], i); }
        acc += i64::from(bv);
    }
    s.push_str("  let bd0 = sal_rt_bytes_drop(b0)\n  if bd0 == 1\n    return acc\n  end\n  return -999999\nend\n");
    HeapAstCase { seed, family: HeapAstFamily::StringBytes, source: s, entry_args: Vec::new(), expected: acc, expected_stale: false, wasm_supported: false }
}

fn gen_cow_list_map_case(rng: &mut Rng, seed: u64) -> HeapAstCase {
    let mut acc = rng.range_i64(-40, 40);
    let mut s = format!("function entry() returns Int\n  effects [alloc]\ndo\n  let l0 = listNew()\n  let m0 = mapNew()\n  let mut acc = {acc}\n");
    let mut lists: Vec<Vec<i64>> = vec![Vec::new()];
    let mut maps: Vec<BTreeMap<i64, i64>> = vec![BTreeMap::new()];

    for k in 0..(1 + rng.range(3)) {
        let v = rng.range_i64(-100, 100);
        lists[0].push(v);
        let _ = writeln!(s, "  let _il{k} = listPush(l0, {v})");
    }
    for k in 0..(1 + rng.range(2)) {
        let (mk, mv) = (rng.range_i64(0, 5), rng.range_i64(-100, 100));
        maps[0].insert(mk, mv);
        let _ = writeln!(s, "  let _im{k} = mapSet(m0, {mk}, {mv})");
    }
    lists.push(lists[0].clone());
    maps.push(maps[0].clone());
    s.push_str("  let l1 = listClone(l0)\n  let m1 = mapClone(m0)\n");

    for step in 0..(8 + rng.range(5)) {
        match rng.range(7) {
            0 if lists.len() < 5 => {
                let (src, id) = (rng.range(lists.len()), lists.len());
                let cloned = lists[src].clone();
                acc += i64::try_from(cloned.len()).unwrap_or(0);
                let _ = writeln!(s, "  let l{id} = listClone(l{src})\n  acc = acc + listLength(l{id})");
                lists.push(cloned);
            }
            1 | 0 => {
                let (idx, v) = (rng.range(lists.len()), rng.range_i64(-150, 150));
                lists[idx].push(v);
                acc += i64::try_from(lists[idx].len()).unwrap_or(0);
                let _ = writeln!(s, "  acc = acc + listPush(l{idx}, {v})");
            }
            2 => {
                let idx = rng.range(lists.len());
                let len = i64::try_from(lists[idx].len()).unwrap_or(0);
                let pos = if len > 0 && rng.range(4) != 0 { rng.range_i64(0, len - 1) } else if rng.next_bool() { -1 } else { len };
                let v = rng.range_i64(-150, 150);
                let ok = usize::try_from(pos).ok().and_then(|p| lists[idx].get_mut(p)).is_some_and(|slot| { *slot = v; true });
                acc += if ok { 13 } else { 5 };
                let _ = writeln!(s, "  if listSet(l{idx}, {pos}, {v})\n    acc = acc + 13\n  else\n    acc = acc + 5\n  end");
            }
            3 => {
                let idx = rng.range(lists.len());
                if !lists[idx].is_empty() {
                    let pos = rng.range(lists[idx].len());
                    acc += lists[idx][pos];
                    let _ = writeln!(s, "  acc = acc + listGet(l{idx}, {pos})");
                }
            }
            4 if maps.len() < 5 => {
                let (src, id) = (rng.range(maps.len()), maps.len());
                let cloned = maps[src].clone();
                acc += i64::try_from(cloned.len()).unwrap_or(0);
                let _ = writeln!(s, "  let m{id} = mapClone(m{src})\n  acc = acc + mapLength(m{id})");
                maps.push(cloned);
            }
            5 | 4 => {
                let (idx, mk, mv) = (rng.range(maps.len()), rng.range_i64(0, 5), rng.range_i64(-150, 150));
                maps[idx].insert(mk, mv);
                acc += i64::try_from(maps[idx].len()).unwrap_or(0);
                let _ = writeln!(s, "  let _ms{step} = mapSet(m{idx}, {mk}, {mv})\n  acc = acc + mapLength(m{idx})");
            }
            _ => {
                let (idx, mk) = (rng.range(maps.len()), rng.range_i64(0, 6));
                acc += maps[idx].get(&mk).copied().unwrap_or(0) + if maps[idx].contains_key(&mk) { 11 } else { 2 };
                let _ = writeln!(s, "  if mapHas(m{idx}, {mk})\n    acc = acc + mapGet(m{idx}, {mk}) + 11\n  else\n    acc = acc + 2\n  end");
            }
        }
    }

    let mut drops = Vec::new();
    for (idx, list) in lists.iter().enumerate() {
        let w = i64::try_from(idx + 1).unwrap_or(1);
        acc += i64::try_from(list.len()).unwrap_or(0) * w;
        let _ = writeln!(s, "  acc = acc + listLength(l{idx}) * {w}");
        for (j, &v) in list.iter().enumerate() {
            acc += v * w;
            let _ = writeln!(s, "  acc = acc + listGet(l{idx}, {j}) * {w}");
        }
        let _ = writeln!(s, "  let dl{idx} = listDrop(l{idx})");
        drops.push(format!("dl{idx}"));
    }
    for (idx, map) in maps.iter().enumerate() {
        let w = i64::try_from(idx + 1).unwrap_or(1);
        acc += i64::try_from(map.len()).unwrap_or(0) * w;
        let _ = writeln!(s, "  acc = acc + mapLength(m{idx}) * {w}");
        for k in 0..=5_i64 {
            acc += map.get(&k).copied().unwrap_or(0) * w;
            let _ = writeln!(s, "  if mapHas(m{idx}, {k})\n    acc = acc + mapGet(m{idx}, {k}) * {w}\n  end");
        }
        let _ = writeln!(s, "  let dm{idx} = mapDrop(m{idx})");
        drops.push(format!("dm{idx}"));
    }
    let _ = writeln!(s, "  if {}\n    return acc\n  end\n  return -999999\nend", drops.join(" and "));
    HeapAstCase { seed, family: HeapAstFamily::CowListMap, source: s, entry_args: Vec::new(), expected: acc, expected_stale: false, wasm_supported: false }
}

struct PoolOracle {
    cap: usize,
    live: usize,
    slots: Vec<(u32, Option<i64>)>,
    free_list: Vec<u32>,
}

fn pool_unpack(id: i64) -> Option<(usize, u32)> {
    let bits = u64::try_from(id).ok()?;
    Some((usize::try_from(bits & 0xFFFF_FFFF).ok()?, u32::try_from(bits >> 32).ok()?))
}

fn pool_oracle_alloc(pool: &mut PoolOracle, val: i64) -> i64 {
    if pool.live >= pool.cap { return -1; }
    if let Some(index) = pool.free_list.pop() {
        let idx = usize::try_from(index).unwrap_or(usize::MAX);
        if let Some(slot) = pool.slots.get_mut(idx) {
            slot.1 = Some(val);
            pool.live += 1;
            return i64::try_from((u64::from(slot.0) << 32) | u64::from(index)).unwrap_or(-1);
        }
        return -1;
    }
    let index = u32::try_from(pool.slots.len()).unwrap_or(u32::MAX);
    pool.slots.push((0, Some(val)));
    pool.live += 1;
    i64::from(index)
}

fn pool_oracle_free(pool: &mut PoolOracle, id: i64) -> bool {
    let Some((idx, g)) = pool_unpack(id) else { return false; };
    let Some(slot) = pool.slots.get_mut(idx) else { return false; };
    if slot.0 != g || slot.1.is_none() { return false; }
    slot.1 = None;
    pool.live = pool.live.saturating_sub(1);
    slot.0 += 1;
    if let Ok(u) = u32::try_from(idx) { pool.free_list.push(u); }
    true
}

fn pool_oracle_get(pool: &PoolOracle, id: i64) -> Option<i64> {
    let (idx, g) = pool_unpack(id)?;
    let slot = pool.slots.get(idx)?;
    (slot.0 == g).then_some(slot.1).flatten()
}

fn pool_oracle_set(pool: &mut PoolOracle, id: i64, val: i64) -> bool {
    let Some((idx, g)) = pool_unpack(id) else { return false; };
    let Some(slot) = pool.slots.get_mut(idx) else { return false; };
    if slot.0 != g || slot.1.is_none() { return false; }
    slot.1 = Some(val);
    true
}

fn gen_pool_case(rng: &mut Rng, seed: u64) -> HeapAstCase {
    let cap = 2 + rng.range(4);
    let mut pool = PoolOracle { cap, live: 0, slots: Vec::new(), free_list: Vec::new() };
    let mut handles: Vec<i64> = Vec::new();
    let mut acc = rng.range_i64(-30, 30);
    let mut s = format!(
        "extern function sal_rt_pool_drop(handle: Int) returns Int effects [alloc]\n\
         function entry() returns Int\n  effects [alloc]\ndo\n  let p = poolNewBounded({cap})\n  let mut acc = {acc}\n"
    );

    for _ in 0..cap {
        let v = rng.range_i64(10, 200);
        let id = pool_oracle_alloc(&mut pool, v);
        let h = handles.len();
        handles.push(id);
        acc += pool_oracle_get(&pool, id).unwrap_or(0);
        let _ = writeln!(s, "  let h{h} = poolAlloc(p, {v})\n  acc = acc + poolGet(p, h{h})");
    }

    for _ in 0..(10 + rng.range(7)) {
        match rng.range(4) {
            0 => {
                let v = rng.range_i64(1, 300);
                let id = pool_oracle_alloc(&mut pool, v);
                let h = handles.len();
                handles.push(id);
                acc += if id == -1 { 31 } else { i64::try_from(pool.live).unwrap_or(0) * 7 + pool_oracle_get(&pool, id).unwrap_or(0) };
                let _ = writeln!(s, "  let h{h} = poolAlloc(p, {v})\n  if h{h} == -1\n    acc = acc + 31\n  else\n    acc = acc + poolLength(p) * 7 + poolGet(p, h{h})\n  end");
            }
            1 => {
                let h = rng.range(handles.len());
                acc += if pool_oracle_free(&mut pool, handles[h]) { 19 } else { 3 };
                let _ = writeln!(s, "  if poolFree(p, h{h})\n    acc = acc + 19\n  else\n    acc = acc + 3\n  end");
            }
            2 => {
                let (h, nv) = (rng.range(handles.len()), rng.range_i64(-100, 300));
                acc += if pool_oracle_set(&mut pool, handles[h], nv) { 23 } else { 5 };
                let _ = writeln!(s, "  if poolSet(p, h{h}, {nv})\n    acc = acc + 23\n  else\n    acc = acc + 5\n  end");
            }
            _ => {
                let h = rng.range(handles.len());
                let val = pool_oracle_get(&pool, handles[h]);
                acc += if let Some(v) = val { 29 + v } else { 1 };
                let _ = writeln!(s, "  if poolIsLive(p, h{h})\n    acc = acc + 29 + poolGet(p, h{h})\n  else\n    acc = acc + 1\n  end");
            }
        }
    }

    for (h, &id) in handles.iter().enumerate() {
        let val = pool_oracle_get(&pool, id);
        acc += if let Some(v) = val { 11 + v } else { 2 };
        let _ = writeln!(s, "  if poolIsLive(p, h{h})\n    acc = acc + 11 + poolGet(p, h{h})\n  else\n    acc = acc + 2\n  end");
    }
    acc += i64::try_from(pool.live).unwrap_or(0) + i64::try_from(pool.cap).unwrap_or(0);
    s.push_str("  acc = acc + poolLength(p) + poolCapacity(p)\n  let pd = sal_rt_pool_drop(p)\n  if pd == 1\n    return acc\n  end\n  return -999999\nend\n");
    HeapAstCase { seed, family: HeapAstFamily::GenPool, source: s, entry_args: Vec::new(), expected: acc, expected_stale: false, wasm_supported: false }
}

fn gen_valid_secret_must_case(rng: &mut Rng, seed: u64) -> HeapAstCase {
    let (a, b, flag) = (rng.range_i64(-60, 60), rng.range_i64(1, 50), rng.next_bool());
    if rng.next_bool() {
        let bonus = rng.range_i64(5, 90);
        let (body, expected) = match rng.range(3) {
            0 => (
                format!("  let t0 = Token(id: {a}, tag: {b})\n  let t1 = routeTok(take t0, {flag})\n  if {flag}\n    return consumeTok(take t1, {a} + {bonus})\n  end\n  return consumeTok(take t1, {b} * 3 + {bonus})\n"),
                if flag { a + bonus } else { b * 3 + bonus },
            ),
            1 => (
                format!("  let m = makeMaybe({flag}, {a}, {b})\n  match m\n    case Empty\n      return {bonus} - {b}\n    case Full(tok)\n      let routed = routeTok(take tok, {flag})\n      return consumeTok(take routed, {a} * 2 + {bonus})\n  end\n"),
                if flag { a * 2 + bonus } else { bonus - b },
            ),
            _ => (
                format!("  let t1 = Token(id: {a}, tag: {b})\n  let t2 = Token(id: {b}, tag: {a})\n  let r1 = routeTok(take t1, {flag})\n  if {flag}\n    let s1 = consumeTok(take r1, {a} + {bonus})\n    return s1 + consumeTok(take t2, {b})\n  end\n  let s2 = consumeTok(take t2, {b} * 2)\n  return s2 + consumeTok(take r1, {bonus})\n"),
                if flag { a + bonus + b } else { b * 2 + bonus },
            ),
        };
        let source = format!(
            "must record Token\n  id: Int\n  tag: Int\nend\nchoice MaybeTok\n  Empty\n  Full(tok: Token)\nend\n\
             function tokSink(take t: Token) returns Int\n  effects none\ndo\n  let Token(id: _, tag: _) = take t\n  return 0\nend\n\
             function relayTok(take t: Token) returns Token\n  effects none\ndo\n  return t\nend\n\
             function routeTok(take t: Token, early: Bool) returns Token\n  effects none\ndo\n  if early\n    return relayTok(take t)\n  end\n  return t\nend\n\
             function makeMaybe(full: Bool, x: Int, y: Int) returns MaybeTok\n  effects none\ndo\n  if full\n    return Full(tok: Token(id: x, tag: y))\n  end\n  return Empty\nend\n\
             function consumeTok(take t: Token, score: Int) returns Int\n  effects none\ndo\n  let c = tokSink(take t)\n  return score + c\nend\n\
             function entry() returns Int\n  effects none\ndo\n{body}end\n"
        );
        return HeapAstCase { seed, family: HeapAstFamily::ValidSecretMust, source, entry_args: Vec::new(), expected, expected_stale: false, wasm_supported: false };
    }

    let (secret_arg, steps) = (rng.range_i64(-10_000, 10_000), rng.range_i64(1, 5));
    let base_score = if flag { (a + b) * 2 + a } else { (a + b) + b * 3 };
    let expected = base_score + (0..steps).map(|i| i + b).sum::<i64>();
    let source = format!(
        "record Vault\n  key: Secret<Int>\n  tag: Int\nend\n\
         function relaySecret(s: Secret<Int>) returns Secret<Int>\n  effects none\ndo\n  return s\nend\n\
         function wrapVault(s: Secret<Int>, tag: Int) returns Vault\n  effects none\ndo\n  return Vault(key: relaySecret(s), tag: tag)\nend\n\
         function scoreSecret(s: Secret<Int>, x: Int, y: Int, f: Bool) returns Int\n  effects none\ndo\n  let v = wrapVault(s, x + y)\n  if f\n    return v.tag * 2 + x\n  end\n  return v.tag + y * 3\nend\n\
         function entry(s: Secret<Int>) returns Int\n  effects none\ndo\n  let mut acc = scoreSecret(relaySecret(s), {a}, {b}, {flag})\n  let mut i = 0\n  while i < {steps}\n    acc = acc + i + {b}\n    i = i + 1\n  end\n  return acc\nend\n"
    );
    HeapAstCase { seed, family: HeapAstFamily::ValidSecretMust, source, entry_args: vec![secret_arg], expected, expected_stale: false, wasm_supported: true }
}

// @sace-calls gen_decimal_case
pub fn generate_heap_ast_case(rng: &mut Rng, seed: u64, family: HeapAstFamily) -> HeapAstCase {
    match family {
        HeapAstFamily::StringBytes => gen_string_bytes_case(rng, seed),
        HeapAstFamily::CowListMap => gen_cow_list_map_case(rng, seed),
        HeapAstFamily::GenPool => gen_pool_case(rng, seed),
        HeapAstFamily::ValidSecretMust => gen_valid_secret_must_case(rng, seed),
        HeapAstFamily::Decimal => gen_decimal_case(rng, seed),
    }
}

pub fn generate_negative_secret_must_case(rng: &mut Rng, seed: u64) -> NegativeSecretMustCase {
    let k = rng.range_i64(1, 500);
    let eff = SECRET_SINKS[rng.range(SECRET_SINKS.len())];
    let hdr = "must record Token\n  id: Int\nend\nextern function finish(take t: Token) returns Int effects [ffi]\n";
    let (label, source) = match rng.range(10) {
        0 => {
            let (ts, es) = if rng.next_bool() { ("let _a = finish(take t)", "let _b = 1") } else { ("let _a = 1", "let _b = finish(take t)") };
            ("must_asymmetric_if", format!("{hdr}function bad(flag: Bool) returns Int\n  effects none\ndo\n  let t = Token(id: {k})\n  if flag\n    {ts}\n  else\n    {es}\n  end\n  return 0\nend\n"))
        }
        1 => ("must_early_return_leak", format!("{hdr}function bad(flag: Bool) returns Int\n  effects [ffi]\ndo\n  let t = Token(id: {k})\n  if flag\n    return {k}\n  end\n  return finish(take t)\nend\n")),
        2 => ("must_double_consume", format!("{hdr}function bad() returns Int\n  effects [ffi]\ndo\n  let t = Token(id: {k})\n  let a = finish(take t)\n  return a + finish(take t)\nend\n")),
        3 => ("must_double_after_if", format!("{hdr}function bad(flag: Bool) returns Int\n  effects [ffi]\ndo\n  let t = Token(id: {k})\n  if flag\n    let _a = finish(take t)\n  else\n    let _b = finish(take t)\n  end\n  return finish(take t)\nend\n")),
        4 => ("must_moved_in_while", format!("{hdr}function bad(flag: Bool) returns Int\n  effects [ffi]\ndo\n  let t = Token(id: {k})\n  while flag\n    let _a = finish(take t)\n  end\n  return finish(take t)\nend\n")),
        5 => {
            let line = if rng.next_bool() { "let copy = t" } else { "let x = peekId(t)" };
            ("must_copy_or_read", format!("{hdr}function peekId(t: Token) returns Int\n  effects none\ndo\n  return 0\nend\nfunction bad() returns Int\n  effects [ffi]\ndo\n  let t = Token(id: {k})\n  {line}\n  return finish(take t)\nend\n"))
        }
        6 => ("secret_return_declassify", format!("function bad(s: Secret<Int>) returns Int\n  effects none\ndo\n  let _k = {k}\n  return s\nend\n")),
        7 if rng.next_bool() => ("secret_print_leak", format!("function bad(s: Secret<Int>) returns Int\n  effects [io]\ndo\n  let _k = {k}\n  return printInt(s)\nend\n")),
        7 => ("secret_sink_leak", format!("extern function sink(s: Secret<Int>) returns Unit effects [{eff}, ffi]\nfunction bad(s: Secret<Int>) returns Unit\n  effects [{eff}, ffi]\ndo\n  let _k = {k}\n  sink(s)\n  return\nend\n")),
        8 if rng.next_bool() => ("secret_record_sink_leak", format!("record Envelope\n  secret: Secret<Int>\n  tag: Int\nend\nextern function sink(e: Envelope) returns Unit effects [{eff}, ffi]\nfunction bad(s: Secret<Int>) returns Unit\n  effects [{eff}, ffi]\ndo\n  let env = Envelope(secret: s, tag: {k})\n  sink(env)\n  return\nend\n")),
        8 => ("secret_nested_record_sink_leak", format!("record Inner\n  secret: Secret<Int>\nend\nrecord Outer\n  inner: Inner\n  seq: Int\nend\nextern function sink(o: Outer) returns Unit effects [{eff}, ffi]\nfunction bad(s: Secret<Int>) returns Unit\n  effects [{eff}, ffi]\ndo\n  let o = Outer(inner: Inner(secret: s), seq: {k})\n  sink(o)\n  return\nend\n")),
        _ if rng.next_bool() => {
            let op = CMP_OPS[rng.range(CMP_OPS.len())];
            ("secret_compare_leak", format!("function bad(a: Secret<Int>, b: Secret<Int>) returns Bool\n  effects none\ndo\n  let _k = {k}\n  return a {op} b\nend\n"))
        }
        _ => ("secret_choice_sink_leak", format!("choice Packet\n  Open(v: Int)\n  Sealed(s: Secret<Int>)\nend\nextern function sink(p: Packet) returns Unit effects [{eff}, ffi]\nfunction bad(s: Secret<Int>) returns Unit\n  effects [{eff}, ffi]\ndo\n  let pkt = Sealed(s: s)\n  let _k = {k}\n  sink(pkt)\n  return\nend\n")),
    };
    NegativeSecretMustCase { seed, label, source }
}
