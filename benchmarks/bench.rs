#[repr(C)]
struct Account {
    balance: i64,
    tx_count: i64,
}

#[repr(C)]
pub struct Ledger {
    pub checking: i64,
    pub savings: i64,
    pub fees: i64,
}

#[no_mangle]
pub extern "C" fn sweepAccounts_rs(from: &mut Ledger, to: &mut Ledger, rounds: i64) -> i64 {
    for i in 0..rounds {
        let amt = (i & 15) + 1;
        from.checking += amt;
        to.checking += amt;
        from.fees += 1;
    }
    from.checking + to.checking + from.fees
}

fn authz_check(role: i64, resource: i64, amount: i64, limit: i64) -> i64 {
    let mask = (role * 17 + resource * 31) & 15;
    if mask == 0 {
        return 0;
    }
    if amount > limit {
        return 0;
    }
    1
}

#[no_mangle]
pub extern "C" fn benchAuthz_rs(rounds: i64) -> i64 {
    let mut allowed = 0i64;
    for i in 0..rounds {
        let role = i & 15;
        let resource = (i >> 4) & 15;
        let amount = (i & 1023) * 100;
        let limit = 50000 + (i & 7) * 10000;
        allowed += authz_check(role, resource, amount, limit);
    }
    allowed
}

#[no_mangle]
pub extern "C" fn benchBuckets_rs(rounds: i64, buckets: i64) -> i64 {
    let mut counts = [0i64; 64];
    for i in 0..rounds {
        let bucket = (i % buckets) as usize;
        counts[bucket] += 1;
    }
    let mut total = 0i64;
    for j in 0..64 {
        total += counts[j];
    }
    total
}

#[no_mangle]
pub extern "C" fn benchDivSum_rs(rounds: i64, divisor: i64) -> i64 {
    let mut acc = 0i64;
    for i in 0..rounds {
        let quotient = (i + 1000) / divisor;
        acc = (acc + quotient) & 2147483647;
    }
    acc
}

fn ledger_step(account: &mut Account, delta: i64) -> i64 {
    let next = account.balance + delta;
    account.balance = if next > 1000000000 { next - 1000000000 } else { next };
    account.tx_count += 1;
    account.balance
}

#[no_mangle]
pub extern "C" fn benchLedger_rs(rounds: i64) -> i64 {
    let mut account = Account { balance: 0, tx_count: 0 };
    for i in 0..rounds {
        ledger_step(&mut account, (i & 255) + 1);
    }
    account.balance + account.tx_count
}
