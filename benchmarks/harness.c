#include <stdint.h>
#include <stdio.h>
#include <time.h>

typedef struct {
  int64_t checking;
  int64_t savings;
  int64_t fees;
} Ledger;

extern int64_t sweepAccounts(Ledger *, Ledger *, int64_t);
extern int64_t sweepAccounts_c(Ledger *, Ledger *, int64_t);
extern int64_t sweepAccounts_rs(Ledger *, Ledger *, int64_t);

extern int64_t benchAuthz(int64_t);
extern int64_t benchAuthz_c(int64_t);
extern int64_t benchAuthz_rs(int64_t);

extern int64_t benchBuckets(int64_t, int64_t);
extern int64_t benchBuckets_c(int64_t, int64_t);
extern int64_t benchBuckets_rs(int64_t, int64_t);

extern int64_t benchDivSum(int64_t, int64_t);
extern int64_t benchDivSum_c(int64_t, int64_t);
extern int64_t benchDivSum_rs(int64_t, int64_t);

extern int64_t benchLedger(int64_t);
extern int64_t benchLedger_c(int64_t);
extern int64_t benchLedger_rs(int64_t);

static double now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return ts.tv_sec * 1000.0 + ts.tv_nsec / 1e6;
}

static void run_sweep(const char *label, int64_t (*fn)(Ledger *, Ledger *, int64_t), int64_t n) {
  volatile int64_t sink = 0;
  double best = 1e9;
  for (int k = 0; k < 7; k++) {
    Ledger a = {0, 0, 0}, b = {0, 0, 0};
    double t0 = now_ms();
    sink = fn(&a, &b, n);
    double dt = now_ms() - t0;
    if (dt < best) best = dt;
  }
  printf("%-32s %8.2f ms   (checksum=%lld)\n", label, best, (long long)sink);
}

static void run1(const char *label, int64_t (*fn)(int64_t), int64_t arg) {
  volatile int64_t sink = 0;
  double best = 1e9;
  for (int k = 0; k < 7; k++) {
    double t0 = now_ms();
    sink = fn(arg);
    double dt = now_ms() - t0;
    if (dt < best) best = dt;
  }
  printf("%-32s %8.2f ms   (checksum=%lld)\n", label, best, (long long)sink);
}

static void run2(const char *label, int64_t (*fn)(int64_t, int64_t), int64_t a, int64_t b) {
  volatile int64_t sink = 0;
  double best = 1e9;
  for (int k = 0; k < 7; k++) {
    double t0 = now_ms();
    sink = fn(a, b);
    double dt = now_ms() - t0;
    if (dt < best) best = dt;
  }
  printf("%-32s %8.2f ms   (checksum=%lld)\n", label, best, (long long)sink);
}

int main(void) {
  volatile int64_t buckets = 37;
  volatile int64_t divisor = 13;
  printf("=== Runtime (best of 7, identical checksums, overflow-safe Rust & SAL) ===\n");
  run_sweep("sweep   (100M)  SAL  --release", sweepAccounts, 100000000);
  run_sweep("sweep   (100M)  Rust -O safe  ", sweepAccounts_rs, 100000000);
  run_sweep("sweep   (100M)  C    -O3      ", sweepAccounts_c, 100000000);
  printf("\n");
  run1("authz   (200M)  SAL  --release", benchAuthz, 200000000);
  run1("authz   (200M)  Rust -O safe  ", benchAuthz_rs, 200000000);
  run1("authz   (200M)  C    -O3      ", benchAuthz_c, 200000000);
  printf("\n");
  run2("buckets (100M)  SAL  --release", benchBuckets, 100000000, buckets);
  run2("buckets (100M)  Rust -O safe  ", benchBuckets_rs, 100000000, buckets);
  run2("buckets (100M)  C    -O3      ", benchBuckets_c, 100000000, buckets);
  printf("\n");
  run2("divSum  (100M)  SAL  --release", benchDivSum, 100000000, divisor);
  run2("divSum  (100M)  Rust -O safe  ", benchDivSum_rs, 100000000, divisor);
  run2("divSum  (100M)  C    -O3      ", benchDivSum_c, 100000000, divisor);
  printf("\n");
  run1("ledger  (100M)  SAL  --release", benchLedger, 100000000);
  run1("ledger  (100M)  Rust -O safe  ", benchLedger_rs, 100000000);
  run1("ledger  (100M)  C    -O3      ", benchLedger_c, 100000000);
  return 0;
}
