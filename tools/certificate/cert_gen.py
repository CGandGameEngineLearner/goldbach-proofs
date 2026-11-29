#!/usr/bin/env python3
"""Certificate generator for the window child tasks (see dg/CERTIFICATE.md).

For every q in [3, 105] and every class a coprime to q, compute rigorous
fixed-point enclosures of

    psi(n; q, a) = sum_{k <= n, k = a (mod q)} Lambda(k)

at grid points, and emit rows

    q a l r L U        with   L <= psi(l;q,a),  psi(r;q,a) <= U      (scale 1e-6)

together with the corridor check

    max( r/phi(q) - L/1e6,  U/1e6 - l/phi(q) ) <= 4*sqrt(l) + log(l).

Two grid modes:

* `--step S`   : uniform grid lo, lo+S, ... (block = S, O(1) memory);
* `--adaptive` : fine grid g -> g + max(min_step, ceil(4*sqrt(g))), and each
  modulus q emits every max(1, phi(q)//2)-th fine point.  This is what makes
  [1e10, 1e12] affordable: the grid grows like sqrt(n) and large phi(q) emit
  less often.

Rigour
------
* `lo_p = floor(1e6 log p) - 1`, `hi_p = ceil(1e6 log p) + 1`; libm's log is
  accurate to < 1e-16 relative (< 1e-9 after scaling), so +=1 absorbs it.
* Running sums are int64 with scale 1e6; psi <= 1e12 => psi*1e6 <= 1e18 < 2^63.
* Prime powers p^e (e >= 2) are added separately.

Usage
-----
  python cert_gen.py --selftest
  python cert_gen.py --lo 8000000000 --hi 8002000000 --step 200000 --out cert.txt
  python cert_gen.py --lo 10000000000 --hi 1000000000000 --adaptive --out cert_b.txt
"""
from __future__ import annotations

import argparse
import math
import sys
import time

import numpy as np

SCALE = 1_000_000
MAXQ = 105
QS = list(range(3, MAXQ + 1))


def totient(n: int) -> int:
    r, m, p = n, n, 2
    while p * p <= m:
        if m % p == 0:
            while m % p == 0:
                m //= p
            r -= r // p
        p += 1
    if m > 1:
        r -= r // m
    return r


PHI = {q: totient(q) for q in QS}
COPRIME = {q: np.array([math.gcd(a, q) == 1 for a in range(q)], dtype=bool) for q in QS}
CLASSES = {q: [a for a in range(q) if math.gcd(a, q) == 1] for q in QS}


def primes_upto(limit: int) -> np.ndarray:
    sieve = np.ones(limit + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, int(limit**0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = False
    return np.nonzero(sieve)[0]


class State:
    """Running enclosures of psi(.;q,a) at the current integer."""

    def __init__(self, qs):
        self.qs = qs
        self.lo = {q: np.zeros(q, dtype=np.int64) for q in qs}
        self.hi = {q: np.zeros(q, dtype=np.int64) for q in qs}

    def add_primes(self, primes: np.ndarray):
        if primes.size == 0:
            return
        x = np.log(primes.astype(np.float64)) * SCALE
        plo = np.floor(x).astype(np.int64) - 1
        phi_ = np.ceil(x).astype(np.int64) + 1
        for q in self.qs:
            a = (primes % q).astype(np.int64)
            lo_bin = np.bincount(a, weights=plo.astype(np.float64), minlength=q).astype(np.int64)
            hi_bin = np.bincount(a, weights=phi_.astype(np.float64), minlength=q).astype(np.int64)
            cop = COPRIME[q]
            self.lo[q] += np.where(cop, lo_bin, 0)
            self.hi[q] += np.where(cop, hi_bin, 0)

    def add_prime_power(self, p: int, pe: int):
        l = int(math.floor(math.log(p) * SCALE)) - 1
        h = int(math.ceil(math.log(p) * SCALE)) + 1
        for q in self.qs:
            a = pe % q
            if COPRIME[q][a]:
                self.lo[q][a] += l
                self.hi[q][a] += h


def process_block(state: State, base_primes: np.ndarray, start: int, end: int):
    """Add all k in [start, end] (inclusive) to the running sums."""
    size = end - start + 1
    mask = np.ones(size, dtype=bool)
    if start <= 1 <= end:
        mask[1 - start] = False
    for p in base_primes:
        if p * p > end:
            break
        first = max(p * p, ((start + p - 1) // p) * p)
        if first > end:
            continue
        mask[first - start :: p] = False
    primes = np.nonzero(mask)[0].astype(np.int64) + start
    state.add_primes(primes)
    for p in base_primes:
        if p * p > end:
            break
        pe = p * p
        while pe <= end:
            if pe >= start:
                state.add_prime_power(p, pe)
            if pe > end // p:
                break
            pe *= p


def _emit(out, lo_at_l, state, q, l, r):
    """Emit rows for (l, r]: `lo_at_l` is the lower enclosure array at `l`,
    `state` holds the enclosures at `r`.  Returns (rows, fails)."""
    phi = PHI[q]
    corridor = 4.0 * math.sqrt(l) + math.log(l)
    rows = fails = 0
    for a in CLASSES[q]:
        L = int(lo_at_l[a])
        U = int(state.hi[q][a])
        bound = max(r / phi - L / SCALE, U / SCALE - l / phi)
        if bound > corridor:
            fails += 1
            if fails <= 20:
                print(f"CORRIDOR FAIL q={q} a={a} [{l},{r}] bound={bound:.1f} "
                      f"corridor={corridor:.1f}", file=sys.stderr)
        out.write(f"{q} {a} {l} {r} {L} {U}\n")
        rows += 1
    return rows, fails


def run(lo: int, hi: int, step: int, out, max_q: int = MAXQ) -> tuple[int, int]:
    qs = [q for q in QS if q <= max_q]
    base_primes = primes_upto(int(math.isqrt(hi)) + 1)
    state = State(qs)
    rows = fails = 0
    t0 = time.time()
    chunk = 1 << 20
    for s in range(2, lo + 1, chunk):
        e = min(s + chunk - 1, lo)
        process_block(state, base_primes, s, e)
    print(f"  phase1 done at {lo} in {time.time()-t0:.0f}s", file=sys.stderr)
    snap = {q: (state.lo[q].copy(), state.hi[q].copy()) for q in qs}
    g = lo
    while g < hi:
        r = min(g + step, hi)
        for s in range(g + 1, r + 1, chunk):
            e = min(s + chunk - 1, r)
            process_block(state, base_primes, s, e)
        for q in qs:
            rr, ff = _emit(out, snap[q][0], state, q, g, r)
            rows += rr
            fails += ff
            snap[q] = (state.lo[q].copy(), state.hi[q].copy())
        g = r
        if rows % 500_000 < len(qs):
            print(f"  rows={rows} at n={g} ({time.time()-t0:.0f}s)", file=sys.stderr)
    return rows, fails


def run_adaptive(lo: int, hi: int, out, max_q: int = MAXQ,
                 min_step: int = 2_000_000) -> tuple[int, int]:
    """Adaptive fine grid g -> g + max(min_step, ceil(4*sqrt(g))).

    Each q emits a row every k_q = max(1, phi(q)//2) fine points, so its own
    spacing is ~2*phi(q)*sqrt(g), and (spacing)/phi(q) <= 2*sqrt(g) leaves
    2*sqrt(g) of the corridor 4*sqrt(g) for the true error.
    """
    qs = [q for q in QS if q <= max_q]
    base_primes = primes_upto(int(math.isqrt(hi)) + 1)
    state = State(qs)
    rows = fails = 0
    t0 = time.time()
    chunk = 1 << 20
    for s in range(2, lo + 1, chunk):
        e = min(s + chunk - 1, lo)
        process_block(state, base_primes, s, e)
    print(f"  phase1 done at {lo} in {time.time()-t0:.0f}s", file=sys.stderr)
    last = {q: lo for q in qs}
    kq = {q: max(1, PHI[q] // 2) for q in qs}
    snap = {q: (state.lo[q].copy(), state.hi[q].copy()) for q in qs}
    g = lo
    idx = 0
    while g < hi:
        step = max(min_step, int(math.ceil(4.0 * math.sqrt(g))))
        r = min(g + step, hi)
        for s in range(g + 1, r + 1, chunk):
            e = min(s + chunk - 1, r)
            process_block(state, base_primes, s, e)
        idx += 1
        for q in qs:
            if idx % kq[q]:
                continue
            rr, ff = _emit(out, snap[q][0], state, q, last[q], r)
            rows += rr
            fails += ff
            snap[q] = (state.lo[q].copy(), state.hi[q].copy())
            last[q] = r
        g = r
        if idx % 100 == 0:
            print(f"  grid={g} rows={rows} ({time.time()-t0:.0f}s)", file=sys.stderr)
    for q in qs:
        if last[q] < hi:
            rr, ff = _emit(out, snap[q][0], state, q, last[q], hi)
            rows += rr
            fails += ff
            snap[q] = (state.lo[q].copy(), state.hi[q].copy())
            last[q] = hi
    return rows, fails


def brute_psi(n: int, q: int, a: int) -> float:
    tot = 0.0
    for k in range(2, n + 1):
        if k % q != a % q:
            continue
        m, p, fac = k, 2, []
        while p * p <= m:
            if m % p == 0:
                while m % p == 0:
                    m //= p
                fac.append(p)
            p += 1
        if m > 1:
            fac.append(m)
        if len(fac) == 1:
            tot += math.log(fac[0])
    return tot


def selftest() -> int:
    lo, hi = 1000, 2000
    path = r"E:\ai-math\scratch\selftest_cert.txt"
    bad = checked = 0
    for mode in ("fixed", "adaptive"):
        with open(path, "w", encoding="utf-8") as out:
            if mode == "fixed":
                rows, fails = run(lo, hi, 100, out, max_q=5)
            else:
                rows, fails = run_adaptive(lo, hi, out, max_q=5, min_step=100)
        for line in open(path, encoding="utf-8"):
            q, a, l, r, L, U = (int(x) for x in line.split())
            for n, lower in ((l, L), (r, None)):
                v = brute_psi(n, q, a) * SCALE
                checked += 1
                if lower is not None and v < lower - 1:
                    bad += 1
                    print(f"ENCLOSURE FAIL {mode} lower q={q} a={a} n={n}: {v} < {lower}",
                          file=sys.stderr)
                if lower is None and v > U + 1:
                    bad += 1
                    print(f"ENCLOSURE FAIL {mode} upper q={q} a={a} n={n}: {v} > {U}",
                          file=sys.stderr)
        print(f"selftest[{mode}] rows={rows} corridor_fails={fails}")
    print(f"checked={checked} violations={bad}")
    return 0 if bad == 0 else 1


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lo", type=int, default=8_000_000_000)
    ap.add_argument("--hi", type=int, default=8_002_000_000)
    ap.add_argument("--step", type=int, default=200_000)
    ap.add_argument("--out", default=r"E:\ai-math\scratch\cert.txt")
    ap.add_argument("--max-q", type=int, default=MAXQ)
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--adaptive", action="store_true")
    ap.add_argument("--min-step", type=int, default=2_000_000)
    args = ap.parse_args()
    if args.selftest:
        return selftest()
    with open(args.out, "w", encoding="utf-8") as out:
        if args.adaptive:
            rows, fails = run_adaptive(args.lo, args.hi, out, max_q=args.max_q,
                                       min_step=args.min_step)
        else:
            rows, fails = run(args.lo, args.hi, args.step, out, max_q=args.max_q)
    print(f"rows={rows} corridor_fails={fails} -> {args.out}")
    return 0 if fails == 0 else 2


if __name__ == "__main__":
    sys.exit(main())
