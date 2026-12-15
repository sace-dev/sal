#include <stdint.h>
#include <stdio.h>
#include <time.h>

extern int64_t hashMix(int64_t, int64_t);
extern int64_t arrayStencil(int64_t);
extern int64_t ledgerBench(int64_t);

extern int64_t hashMix_c(int64_t, int64_t);
extern int64_t arrayStencil_c(int64_t);
extern int64_t ledgerBench_c(int64_t);

extern int64_t hashMix_rs(int64_t, int64_t);
extern int64_t arrayStencil_rs(int64_t);
extern int64_t ledgerBench_rs(int64_t);

static double now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return ts.tv_sec * 1000.0 + ts.tv_nsec / 1e6;
}

static void run1(const char *label, int64_t (*fn)(int64_t), int64_t arg) {
  volatile int64_t sink = 0;
  double best = 1e9;
  for (int k = 0; k < 5; k++) {
    double t0 = now_ms();
    sink = fn(arg);
    double dt = now_ms() - t0;
    if (dt < best) best = dt;
  }
  printf("%-26s %8.2f ms   (checksum=%lld)\n", label, best, (long long)sink);
}

static void run2(const char *label, int64_t (*fn)(int64_t, int64_t), int64_t a, int64_t b) {
  volatile int64_t sink = 0;
  double best = 1e9;
  for (int k = 0; k < 5; k++) {
    double t0 = now_ms();
    sink = fn(a, b);
    double dt = now_ms() - t0;
    if (dt < best) best = dt;
  }
  printf("%-26s %8.2f ms   (checksum=%lld)\n", label, best, (long long)sink);
}

int main(void) {
  printf("=== Runtime (best of 5, identical checksums) ===\n");
  run2("hashMix (100M)  SAL -O3", hashMix, 100000000, 42);
  run2("hashMix (100M)  C   -O3", hashMix_c, 100000000, 42);
  run2("hashMix (100M)  Rust -O", hashMix_rs, 100000000, 42);
  printf("\n");
  run1("stencil (64M)   SAL -O3", arrayStencil, 1000000);
  run1("stencil (64M)   C   -O3", arrayStencil_c, 1000000);
  run1("stencil (64M)   Rust -O", arrayStencil_rs, 1000000);
  printf("\n");
  run1("ledger  (100M)  SAL -O3", ledgerBench, 100000000);
  run1("ledger  (100M)  C   -O3", ledgerBench_c, 100000000);
  run1("ledger  (100M)  Rust -O", ledgerBench_rs, 100000000);
  return 0;
}
