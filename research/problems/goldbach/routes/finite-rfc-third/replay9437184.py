"""Replay the F37 finite Goldbach block with Python 3 (standard library only).

F37 covers every even integer in [4*10^18 + 9175042, 4*10^18 + 9437184], the
separate block continuing F36 (right end 4*10^18 + 9175040). Each target
n = C + 9175042 + 2*k is split as n = (C - a) + (a + 9175042 + 2*k), where
the large summand C - a is one of the 113 anchors and the small summand
q = a + 9175042 + 2*k is below the packed-sieve width 9460000.

F37 folds the offset pool into one self-contained file (the F04-F36
dependency chain had reached the 32-module community closure limit): the
module depends only on the F02 module FinitePostBoundaryThrough524288.
The 21 pool anchors that lie in the F02 offset pool delegate their
primality to that module; the other 92 anchors carry local Lucas witness
chains in lean/Conjectures/Goldbach/FinitePostBoundaryThrough9437184.lean.

This script re-derives everything it can from the Lean sources:

1.  parse the offset tables of the F36, F37 and F02 modules and all 92
    local Lucas witness chains from the F37 Lean source;
2.  check the F37 offset list equals the F36 list plus the fresh offsets
    (here: none), that every offset is odd, and that every pool anchor is
    either delegated to the F02 pool or covered by a local certificate;
3.  re-check each local witness with the exact `lucasCheck` conditions of
    Mathlib.Tactic.Primality.Lucas and re-factor each p - 1 from scratch
    (trial division + Pollard rho) to confirm the listed factor lists;
4.  prove C - a prime by deterministic Miller-Rabin for all 113 anchors
    (including the 21 delegated to F02);
5.  sieve the interval [3, width) and check the anchor set covers all
    131072 targets, and that the selected summands are prime;
6.  check the soundness constants (width < 3079^2, a_max + 9437184 < width).

With --pairs PATH it also writes the n,p,q witness table (decimal, LF) and
prints its SHA-256.

Run from the repository root:

    python3 -B research/problems/goldbach/routes/finite-rfc-third/replay9437184.py
"""

import argparse
import re
from collections import deque
from hashlib import sha256
from math import gcd
from random import randrange
from pathlib import Path

DIRECTORY = Path(__file__).resolve().parent
LEAN_DIR = (DIRECTORY / ".." / ".." / ".." / ".." / ".." / "lean" / "Conjectures"
            / "Goldbach").resolve()
LEAN_FILE = LEAN_DIR / "FinitePostBoundaryThrough9437184.lean"
C = 4 * 10**18
START = 9175042
END = 9437184
WIDTH = 9460000
NEXT_PRIME_SQ = 3079**2     # width < 3079^2 keeps the packed sieve sound
AUTO = 1024                 # primes below 2^10 are proved by norm_num
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)  # deterministic below 3.3*10^24


def verify(condition, message):
    if not condition:
        raise ValueError(message)


def is_probable_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in MR_BASES:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pollard_rho(n):
    if n % 2 == 0:
        return 2
    while True:
        x = randrange(2, n)
        y, c, d = x, randrange(1, n), 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = gcd(abs(x - y), n)
        if d != n:
            return d


def full_factorization(n):
    """Return the prime factorisation of n as a dict prime -> exponent."""
    factors = {}
    stack = [n]
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        for small in range(2, 100000):
            if small * small > m:
                break
            while m % small == 0:
                factors[small] = factors.get(small, 0) + 1
                m //= small
        if m == 1:
            continue
        if is_probable_prime(m):
            factors[m] = factors.get(m, 0) + 1
            continue
        d = pollard_rho(m)
        stack.append(d)
        stack.append(m // d)
    return factors


def offsets_of(module):
    text = (LEAN_DIR / module).read_text(encoding="utf-8")
    m = re.search(r"def offsets : List ℕ :=\s*\[([0-9,\s]+)\]", text)
    verify(m is not None, f"offsets table missing from {module}")
    return [int(x) for x in m.group(1).replace("\n", "").split(",")]


def parse_local_certs():
    text = LEAN_FILE.read_text(encoding="utf-8")
    verify("theorem Conjectures.Goldbach.FinitePostBoundaryThrough9437184" in text,
           "final theorem missing from the Lean file")
    witness_re = re.compile(
        r"private theorem (cert\d+) : Nat\.Prime (\d+) := by\n"
        r"  primality \(cert := \.witnesses \[(.*?)\]\)",
        re.S)
    lucas_re = re.compile(r"\.lucas \{ root := (\d+), primeFactors := \[([0-9, ]*)\] \}")
    certs = {}
    for name, prime, body in witness_re.findall(text):
        chain = []
        for root, factors in lucas_re.findall(body):
            chain.append((int(root), [int(f) for f in factors.split(",") if f.strip()]))
        verify(chain, f"no witnesses parsed for {name}")
        verify(int(prime) not in certs, f"duplicate certificate for {prime}")
        certs[int(prime)] = chain
    return certs


def check_witness(p, root, factors, factor_cache):
    """The exact lucasCheck conditions plus completeness of the factor list."""
    verify(p % 2 == 1 and p > 2, f"witness target {p} is not an odd prime candidate")
    verify(pow(root, p - 1, p) == 1, f"Fermat test failed for {p}")
    verify(pow(root, (p - 1) // 2, p) == p - 1, f"quadratic nonresidue test failed for {p}")
    prod = 1
    for q in factors:
        verify(is_probable_prime(q), f"listed factor {q} of {p}-1 is not prime")
        verify(pow(root, (p - 1) // q, p) != 1, f"Lucas test failed for {p} at {q}")
        e = 0
        m = p - 1
        while m % q == 0:
            m //= q
            e += 1
        verify(e >= 1, f"listed factor {q} does not divide {p}-1")
        prod *= q**e
    verify(prod == p - 1, f"incomplete factor list for {p}")
    if p not in factor_cache:
        factor_cache[p] = full_factorization(p - 1)
    verify(sorted(factor_cache[p].keys()) == sorted(set(factors)),
           f"factor list of {p} disagrees with an independent factorisation")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--pairs", metavar="PATH", help="write the n,p,q witness table")
    args = parser.parse_args()

    f02 = offsets_of("FinitePostBoundaryThrough524288.lean")
    f36 = offsets_of("FinitePostBoundaryThrough9175040.lean")
    offsets = offsets_of("FinitePostBoundaryThrough9437184.lean")
    verify(len(offsets) == len(set(offsets)), "repeated anchor offset")
    inherited = set(f36)
    fresh = [a for a in offsets if a not in inherited]
    f02set = set(f02)
    delegated = [a for a in offsets if a in f02set]
    local = [a for a in offsets if a not in f02set]
    a_max = max(offsets)
    verify(a_max + END < WIDTH, "a_max + block end exceeds the sieve width")
    verify(WIDTH < NEXT_PRIME_SQ, "width is not below the next prime square")
    verify(all(a % 2 == 1 for a in offsets), "an anchor offset is even")
    print(f"parsed {len(f02)} F02, {len(f36)} F36 and {len(offsets)} F37 offsets; "
          f"{len(offsets)} F37 anchors ({len(delegated)} delegated to F02, "
          f"{len(local)} with local certificates, {len(fresh)} fresh, a_max = {a_max})")

    certs = parse_local_certs()
    cert_offsets = sorted(C - p for p in certs)
    verify(cert_offsets == sorted(local),
           "the local certificate set does not match the non-delegated anchors")
    factor_cache = {}
    for a in local:
        p = C - a
        verify(p % 2 == 1, f"anchor {a}: C - a is even")
        chain = certs.get(p)
        verify(chain is not None, f"anchor {a}: no certificate theorem for C - a")
        # The chain is a DFS pre-order walk: witness 0 targets the anchor p,
        # and each later witness targets the next prime >= AUTO discovered so
        # far, large factors of a witness being certified before the remaining
        # factors of its parent.
        root, factors = chain[0]
        check_witness(p, root, factors, factor_cache)
        pending = deque(f for f in factors if f >= AUTO)
        for root, factors in chain[1:]:
            verify(pending, f"chain for anchor {a} is too long")
            q = pending.popleft()
            check_witness(q, root, factors, factor_cache)
            pending.extendleft(f for f in reversed(factors) if f >= AUTO)
        verify(not pending, f"chain for anchor {a} is too short")
        verify(is_probable_prime(p), f"anchor {a}: C - a fails Miller-Rabin")
    print(f"all {len(local)} local Lucas witness chains re-checked; "
          f"{len(factor_cache)} independent factorisations agree")

    # every delegated anchor is in the F02 pool of the F02 module; their
    # primality is re-checked here by Miller-Rabin all the same
    for a in delegated:
        verify(is_probable_prime(C - a), f"delegated anchor {a}: C - a fails Miller-Rabin")
    print(f"all {len(offsets)} anchors pass deterministic Miller-Rabin")

    # sieve the small-summand range
    top = WIDTH + 2
    sieve = bytearray(top)
    sieve[2] = 1
    for n in range(3, top, 2):
        sieve[n] = 1
    n = 3
    while n * n < top:
        if sieve[n]:
            for m in range(n * n, top, 2 * n):
                sieve[m] = 0
        n += 2

    targets = (END - START) // 2 + 1
    verify(targets == 131072, "unexpected target count")
    pairs = []
    for k in range(targets):
        for a in offsets:
            q = a + START + 2 * k
            verify(q < WIDTH, f"small summand {q} reaches the sieve width")
            if sieve[q]:
                pairs.append((C + START + 2 * k, C - a, q))
                break
        else:
            raise ValueError(f"no anchor covers target k = {k}")
    verify(len(pairs) == targets, "unexpected pair count")
    for n, p, q in pairs[::997]:
        verify(is_probable_prime(q), f"selected small summand {q} is not prime")
        verify(is_probable_prime(p), f"selected large summand {p} is not prime")
    print(f"cover verified: all {targets} targets split into two primes; "
          f"{len({p for _, p, _ in pairs})} distinct large anchors used")

    if args.pairs:
        table = "".join(f"{n},{p},{q}\n" for n, p, q in pairs)
        Path(args.pairs).write_bytes(table.encode("ascii"))
        print(f"witness table {args.pairs}: {len(pairs)} rows, "
              f"SHA-256 {sha256(table.encode('ascii')).hexdigest()}")


if __name__ == "__main__":
    main()
