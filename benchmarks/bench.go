package main

import (
	"fmt"
	"os"
	"sync/atomic"
	"time"
)

type Account struct{ balance, txCount int64 }
type Ledger struct{ checking, savings, fees int64 }

//go:noinline
func sweepAccounts(from, to *Ledger, rounds int64) int64 {
	for i := int64(0); i < rounds; i++ {
		amt := (i & 15) + 1
		from.checking += amt
		to.checking += amt
		from.fees++
	}
	return from.checking + to.checking + from.fees
}

func authzCheck(role, resource, amount, limit int64) int64 {
	if (role*17+resource*31)&15 == 0 || amount > limit {
		return 0
	}
	return 1
}

//go:noinline
func benchAuthz(rounds int64) int64 {
	var allowed int64
	for i := int64(0); i < rounds; i++ {
		allowed += authzCheck(i&15, (i>>4)&15, (i&1023)*100, 50000+(i&7)*10000)
	}
	return allowed
}

//go:noinline
func benchBuckets(rounds, buckets int64) int64 {
	var counts [64]int64
	for i := int64(0); i < rounds; i++ {
		counts[i%buckets]++
	}
	var total int64
	for j := 0; j < 64; j++ {
		total += counts[j]
	}
	return total
}

//go:noinline
func benchDivSum(rounds, divisor int64) int64 {
	var acc int64
	for i := int64(0); i < rounds; i++ {
		acc = (acc + (i+1000)/divisor) & 2147483647
	}
	return acc
}

//go:noinline
func benchLedger(rounds int64) int64 {
	var a Account
	for i := int64(0); i < rounds; i++ {
		next := a.balance + (i & 255) + 1
		if next > 1000000000 {
			a.balance = next - 1000000000
		} else {
			a.balance = next
		}
		a.txCount++
	}
	return a.balance + a.txCount
}

func runBestOf7(label string, expected int64, fn func() int64) {
	best := time.Duration(1<<62 - 1)
	var sum int64
	for r := 0; r < 7; r++ {
		t0 := time.Now()
		sum = fn()
		if dt := time.Since(t0); dt < best {
			best = dt
		}
		if sum != expected {
			fmt.Fprintf(os.Stderr, "FAIL %s: want %d got %d\n", label, expected, sum)
			os.Exit(1)
		}
	}
	fmt.Printf("%-24s %8.2f ms   (checksum=%d)\n", label, float64(best.Nanoseconds())/1e6, sum)
}

func main() {
	r100v, r200v, bv, dv := int64(100_000_000), int64(200_000_000), int64(37), int64(13)
	r100, r200, b, d := atomic.LoadInt64(&r100v), atomic.LoadInt64(&r200v), atomic.LoadInt64(&bv), atomic.LoadInt64(&dv)
	fmt.Println("=== Runtime (Go native, best of 7, verified checksums) ===")
	runBestOf7("sweep   (100M)  Go", 1800000000, func() int64 { var f, t Ledger; return sweepAccounts(&f, &t, r100) })
	runBestOf7("authz   (200M)  Go", 150000095, func() int64 { return benchAuthz(r200) })
	runBestOf7("buckets (100M)  Go", 100000000, func() int64 { return benchBuckets(r100, b) })
	runBestOf7("divSum  (100M)  Go", 115631686, func() int64 { return benchDivSum(r100, d) })
	runBestOf7("ledger  (100M)  Go", 950000000, func() int64 { return benchLedger(r100) })
}
