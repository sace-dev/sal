#include <stdint.h>

typedef struct {
  int64_t balance;
  int64_t tx_count;
} Account;

int64_t hashMix_c(int64_t rounds, int64_t seed) {
  int64_t h = seed;
  for (int64_t i = 0; i < rounds; i++) {
    int64_t x = (h ^ i) & 2147483647LL;
    int64_t y = ((x * 2654435761LL) >> 7) & 2147483647LL;
    h = (h + y) & 2147483647LL;
  }
  return h;
}

int64_t arrayStencil_c(int64_t rounds) {
  int64_t buf[64];
  for (int64_t i = 0; i < 64; i++) buf[i] = i + 1;
  int64_t acc = 0;
  for (int64_t r = 0; r < rounds; r++) {
    for (int64_t i = 0; i < 64; i++) {
      int64_t v = (buf[i] + r) & 65535LL;
      buf[i] = v;
      acc = (acc + v) & 2147483647LL;
    }
  }
  return acc;
}

static inline int64_t ledgerStep_c(Account *account, int64_t delta) {
  int64_t next = account->balance + delta;
  account->balance = (next > 1000000000LL) ? (next - 1000000000LL) : next;
  account->tx_count += 1;
  return account->balance;
}

int64_t ledgerBench_c(int64_t rounds) {
  Account account = {0, 0};
  for (int64_t i = 0; i < rounds; i++) {
    int64_t delta = (i & 255LL) + 1;
    ledgerStep_c(&account, delta);
  }
  return account.balance + account.tx_count;
}
