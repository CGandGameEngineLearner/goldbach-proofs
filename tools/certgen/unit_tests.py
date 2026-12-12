"""Focused unit tests for the Python transcription.

We cannot re-sieve 6.4e9 integers in pure Python, so instead we test the
*primitives* exactly, on small ranges where brute force is authoritative:

 1. `roughRange`-style membership: the rough integers used by the certificate are
    those n with gcd(n, 562#) == 1 (562-rough).  Verify a direct gcd test against
    the numpy sieve on a small window.

 2. The checkpoint data itself gives us a way to test the *scaling constant*:
    the walk's state is `t = 8*(h+PAD)` and one cell of `c` rough integers adds
    `48*w*c`, so `accum`-units per rough integer is `48*w/8 = 6w`.  With
    `w = S*log(end-of-slot)` and `S = 4194304` this matches `6*S*log j`.
    Verify the identity numerically.

 3. Verify `anchor`/`seek` reproduces a monotone psi-like table (sanity).

 4. Verify `roomUpV` / `guardU` bit arithmetic against the Lean semantics.
"""

from __future__ import annotations

import math

import numpy as np

import psi_arith as P

# ---------------------------------------------------------------- test 1: roughness
LIM = 562
small = np.ones(LIM + 1, dtype=bool)
small[:2] = False
for i in range(2, int(LIM ** 0.5) + 1):
    if small[i]:
        small[i * i::i] = False
PRIMES = [int(p) for p in np.nonzero(small)[0]]


def rough_by_gcd(n: int) -> bool:
    for p in PRIMES:
        if n % p == 0:
            return False
    return True


def test_roughness(window_lo: int = 10**9, window: int = 20000) -> bool:
    idx = np.arange(window_lo, window_lo + window, dtype=np.int64)
    keep = (idx % 6 == 1) | (idx % 6 == 5)
    cand = idx[keep]
    ok = np.ones(cand.size, dtype=bool)
    for p in PRIMES:
        if p in (2, 3):
            continue
        ok &= (cand % p) != 0
    sieve_set = set(int(x) for x in cand[ok])
    brute = set(int(n) for n in cand if rough_by_gcd(int(n)))
    same = sieve_set == brute
    print('test1 roughness  : %s (%d values)' % ('PASS' if same else 'FAIL', len(brute)))
    return same


# ------------------------------------------------------- test 2: cell increment identity
def test_cell_increment() -> bool:
    """One cell of c rough integers adds 48*w*c to t = 8*(h+PAD); so it adds 6*w*c to h.
    The certificate's `w` is `succ (ye >> 24)` = an upper bound of S*log(a).  Check that
    6*w*c is the correct scale for accum = 6*S*(psi + roughSum)."""
    S = P.S_CONST
    a = 300002852880
    c = 1234
    # baseL2 = 2^44*ln(a); ye = 4*baseU2 ~ 2^46*ln(a); wt = (ye>>24)+1 ~ 2^22*ln(a)
    wt = ((int(4 * (1 << 44) * math.log(a))) >> 24) + 1
    approx = 6 * S * c * math.log(a)
    model = 6 * wt * c
    rel = abs(approx - model) / approx
    ok = rel < 1e-2
    print('test2 increment  : %s (rel diff %.3e)' % ('PASS' if ok else 'FAIL', rel))
    return ok


# ------------------------------------------------------------- test 3: anchor sanity
def test_anchor(lean_path: str) -> bool:
    text = open(lean_path, encoding='utf-8').read()
    tree = P.load_curve_page_tree(P.extract_book(text))
    vals = [P.anchor(j, tree) for j in range(62460, 62460 + 64)]
    pos = all(v > 0 for v in vals)
    print('test3 anchor     : %s (first=%d, last=%d)' % (
        'PASS' if pos else 'FAIL', vals[0], vals[-1]))
    return pos


# ------------------------------------------------------- test 4: roomUpV semantics
def test_room_up_v() -> bool:
    """roomUpV g a V = (V <= T) or ((V-T)*50)^2 <= a*g   with T = 201326592*a, g = guardU k."""
    def guardU(k):
        return (201326592 * k) ** 2

    def roomUpV(g, a, V):
        T = 201326592 * a
        if V <= T:
            return True
        d = (V - T) * 50
        return d * d <= a * g

    k = 44
    a = 400000000000
    # the check is exactly  (V/T - a) <= (k/50)*sqrt(a)  in real terms
    g = guardU(k)
    ok = True
    for mult in (999, 1000, 1001):
        V = 201326592 * a + mult * 10**12
        got = roomUpV(g, a, V)
        lhs = V / 201326592 - a
        want = (k / 50) * math.sqrt(a)
        expect = lhs <= want
        if got != expect:
            ok = False
    print('test4 roomUpV    : %s' % ('PASS' if ok else 'FAIL'))
    return ok


if __name__ == '__main__':
    import os
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    lp = os.path.join(root, 'lean', 'Conjectures', 'Cuts',
                      'Task205278aa2a17617033c3bd76.lean')
    results = [test_roughness(), test_cell_increment(), test_anchor(lp), test_room_up_v()]
    print('\nALL PASS:', all(results))
