"""Replay the F34 finite Goldbach block with Python 3 (standard library only).

F34 covers every even integer in [4*10^18 + 8388610, 4*10^18 + 8650752], the
separate block continuing F33 (right end 4*10^18 + 8388608). Each target
n = C + 8388610 + 2*k is split as n = (C - a) + (a + 8388610 + 2*k), where the
large summand C - a is one of the 111 anchors and the small summand
q = a + 8388610 + 2*k is below the packed-sieve width 8700000.

All 111 anchors are inherited from the verified F33 module
`FinitePostBoundaryThrough8388608` (their primality is delegated to the
imported `anchors_prime` theorem of that module); the F34 module itself
carries no fresh certificates.

This script re-derives everything it can from the Lean sources:

1.  parse the offset tables of the F33 and F34 modules and check that the
    F34 pool is exactly the F33 pool, and that every offset is odd;
2.  prove C - a prime by deterministic Miller-Rabin for all 111 anchors
    (an independent sanity check; the kernel proof goes through F33);
3.  sieve the interval [3, width) and check the anchor set covers all
    131072 targets, and that the selected summands are prime;
4.  check the soundness constants (width < 2953^2, a_max + 8650752 < width).

With --pairs PATH it also writes the n,p,q witness table (decimal, LF) and
prints its SHA-256.

Run from the repository root:

    python3 -B research/problems/goldbach/routes/finite-rfc-third/replay8650752.py
"""

import argparse
import re
from hashlib import sha256
from pathlib import Path

DIRECTORY = Path(__file__).resolve().parent
LEAN_DIR = (DIRECTORY / ".." / ".." / ".." / ".." / ".." / "lean" / "Conjectures"
            / "Goldbach").resolve()
LEAN_FILE = LEAN_DIR / "FinitePostBoundaryThrough8650752.lean"
C = 4 * 10**18
START = 8388610
END = 8650752
WIDTH = 8700000
NEXT_PRIME_SQ = 2953**2     # width < 2953^2 keeps the packed sieve sound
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


def offsets_of(module):
    text = (LEAN_DIR / module).read_text(encoding="utf-8")
    m = re.search(r"def offsets : List ℕ :=\s*\[([0-9,\s]+)\]", text)
    verify(m is not None, f"offsets table missing from {module}")
    return [int(x) for x in m.group(1).replace("\n", "").split(",")]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--pairs", metavar="PATH", help="write the n,p,q witness table")
    args = parser.parse_args()

    f33 = offsets_of("FinitePostBoundaryThrough8388608.lean")
    offsets = offsets_of("FinitePostBoundaryThrough8650752.lean")
    verify(len(offsets) == len(set(offsets)), "repeated anchor offset")
    verify(set(offsets) == set(f33),
           "the F34 pool is not exactly the verified F33 pool")
    a_max = max(offsets)
    verify(a_max == 18249, f"unexpected anchor bound {a_max}")
    verify(a_max + END < WIDTH, "a_max + block end exceeds the sieve width")
    verify(WIDTH < NEXT_PRIME_SQ, "width is not below the next prime square")
    verify(all(a % 2 == 1 for a in offsets), "an anchor offset is even")
    text = LEAN_FILE.read_text(encoding="utf-8")
    verify("theorem Conjectures.Goldbach.FinitePostBoundaryThrough8650752" in text,
           "final theorem missing from the Lean file")
    print(f"parsed {len(f33)} F33 offsets; {len(offsets)} F34 anchors "
          f"(all inherited, a_max = {a_max})")

    for a in offsets:
        p = C - a
        verify(p % 2 == 1, f"anchor {a}: C - a is even")
        verify(is_probable_prime(p), f"anchor {a}: C - a fails Miller-Rabin")
    print(f"all {len(offsets)} anchors re-checked with Miller-Rabin")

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
