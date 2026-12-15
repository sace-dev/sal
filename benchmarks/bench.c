#include <stdint.h>

typedef struct {
  int64_t balance;
  int64_t tx_count;
} Account;

typedef struct {
  int64_t checking;
  int64_t savings;
  int64_t fees;
} Ledger;

int64_t sweepAccounts_c(Ledger *from, Ledger *to, int64_t rounds) {
  for (int64_t i = 0; i < rounds; i++) {
    int64_t amt = (i & 15) + 1;
    from->checking += amt;
    to->checking += amt;
    from->fees += 1;
  }
  return from->checking + to->checking + from->fees;
}

static inline int64_t authz_check_c(int64_t role, int64_t resource, int64_t amount, int64_t limit) {
  int64_t mask = (role * 17 + resource * 31) & 15;
  if (mask == 0) return 0;
  if (amount > limit) return 0;
  return 1;
}

int64_t benchAuthz_c(int64_t rounds) {
  int64_t allowed = 0;
  for (int64_t i = 0; i < rounds; i++) {
    int64_t role = i & 15;
    int64_t resource = (i >> 4) & 15;
    int64_t amount = (i & 1023) * 100;
    int64_t limit = 50000 + (i & 7) * 10000;
    allowed += authz_check_c(role, resource, amount, limit);
  }
  return allowed;
}

int64_t benchBuckets_c(int64_t rounds, int64_t buckets) {
  int64_t counts[64] = {0};
  for (int64_t i = 0; i < rounds; i++) {
    int64_t bucket = i % buckets;
    counts[bucket] += 1;
  }
  int64_t total = 0;
  for (int64_t j = 0; j < 64; j++) total += counts[j];
  return total;
}

int64_t benchDivSum_c(int64_t rounds, int64_t divisor) {
  int64_t acc = 0;
  for (int64_t i = 0; i < rounds; i++) {
    int64_t quotient = (i + 1000) / divisor;
    acc = (acc + quotient) & 2147483647LL;
  }
  return acc;
}

static inline int64_t ledger_step_c(Account *account, int64_t delta) {
  int64_t next = account->balance + delta;
  account->balance = (next > 1000000000LL) ? (next - 1000000000LL) : next;
  account->tx_count += 1;
  return account->balance;
}

int64_t benchLedger_c(int64_t rounds) {
  Account account = {0, 0};
  for (int64_t i = 0; i < rounds; i++) {
    ledger_step_c(&account, (i & 255LL) + 1);
  }
  return account.balance + account.tx_count;
}
