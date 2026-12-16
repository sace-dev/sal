pub const Account = extern struct { balance: i64, tx_count: i64 };
pub const Ledger = extern struct { checking: i64, savings: i64, fees: i64 };

export fn sweepAccounts_zig(from: *Ledger, to: *Ledger, rounds: i64) i64 {
    var i: i64 = 0;
    while (i < rounds) : (i += 1) {
        const amt: i64 = (i & 15) + 1;
        from.checking += amt;
        to.checking += amt;
        from.fees += 1;
    }
    return from.checking + to.checking + from.fees;
}

inline fn authzCheck(role: i64, resource: i64, amount: i64, limit: i64) i64 {
    if (((role * 17 + resource * 31) & 15) == 0 or amount > limit) return 0;
    return 1;
}

export fn benchAuthz_zig(rounds: i64) i64 {
    var allowed: i64 = 0;
    var i: i64 = 0;
    while (i < rounds) : (i += 1) {
        allowed += authzCheck(i & 15, (i >> 4) & 15, (i & 1023) * 100, 50000 + (i & 7) * 10000);
    }
    return allowed;
}

export fn benchBuckets_zig(rounds: i64, buckets: i64) i64 {
    var counts: [64]i64 = [_]i64{0} ** 64;
    var i: i64 = 0;
    while (i < rounds) : (i += 1) {
        const bucket: usize = @intCast(@rem(i, buckets));
        counts[bucket] += 1;
    }
    var total: i64 = 0;
    for (counts) |c| total += c;
    return total;
}

export fn benchDivSum_zig(rounds: i64, divisor: i64) i64 {
    var acc: i64 = 0;
    var i: i64 = 0;
    while (i < rounds) : (i += 1) {
        acc = (acc + @divTrunc(i + 1000, divisor)) & 2147483647;
    }
    return acc;
}

export fn benchLedger_zig(rounds: i64) i64 {
    var account = Account{ .balance = 0, .tx_count = 0 };
    var i: i64 = 0;
    while (i < rounds) : (i += 1) {
        const next: i64 = account.balance + (i & 255) + 1;
        account.balance = if (next > 1000000000) next - 1000000000 else next;
        account.tx_count += 1;
    }
    return account.balance + account.tx_count;
}
