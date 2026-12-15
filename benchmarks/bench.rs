#[repr(C)]
struct Account {
    balance: i64,
    tx_count: i64,
}

#[no_mangle]
pub extern "C" fn hashMix_rs(rounds: i64, seed: i64) -> i64 {
    let mut h = seed;
    for i in 0..rounds {
        let x = (h ^ i) & 2147483647;
        let y = (x.wrapping_mul(2654435761) >> 7) & 2147483647;
        h = h.wrapping_add(y) & 2147483647;
    }
    h
}

#[no_mangle]
pub extern "C" fn arrayStencil_rs(rounds: i64) -> i64 {
    let mut buf = [0i64; 64];
    for i in 0..64 {
        buf[i] = (i as i64) + 1;
    }
    let mut acc: i64 = 0;
    for r in 0..rounds {
        for i in 0..64 {
            let v = buf[i].wrapping_add(r) & 65535;
            buf[i] = v;
            acc = acc.wrapping_add(v) & 2147483647;
        }
    }
    acc
}

#[inline]
fn ledger_step(account: &mut Account, delta: i64) -> i64 {
    let next = account.balance + delta;
    account.balance = if next > 1000000000 { next - 1000000000 } else { next };
    account.tx_count += 1;
    account.balance
}

#[no_mangle]
pub extern "C" fn ledgerBench_rs(rounds: i64) -> i64 {
    let mut account = Account { balance: 0, tx_count: 0 };
    for i in 0..rounds {
        let delta = (i & 255) + 1;
        ledger_step(&mut account, delta);
    }
    account.balance + account.tx_count
}
