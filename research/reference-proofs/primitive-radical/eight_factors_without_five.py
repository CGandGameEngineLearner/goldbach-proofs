"""Check the eight-prime branch with 21 | n and 5 not dividing n.

Use alongside enumerate_supports.py, with Python 3.10+ and GNU factor.
"""

from collections import Counter
from itertools import islice
from math import gcd

from enumerate_supports import divisors, factorizations, is_prime


EXPECTED_PREFIX_COUNTS = {11: 11259, 13: 2706, 17: 1294, 19: 404, 23: 43, 31: 6}
EXPECTED_INTEGER_CANDIDATE = (3, 7, 11, 41, 79, 1283, 101551, 32494700159999)


def prefixes(primes=(3, 7), a=7, b=8):
    """Yield the six-factor prefixes of the equation a*prod(q)-b*prod(q-1)=1."""
    remaining = 8 - len(primes)
    t = b - a
    if remaining == 2:
        if primes[-1] < 2 * b // t:
            yield primes, a, b
        return

    first = max(primes[-1], b // t) + 1
    if first % 2 == 0:
        first += 1
    for p in range(first, remaining * b // t + 1, 2):
        if a * p**remaining <= b * (p - 1)**remaining:
            break
        next_a, next_b = a * p, b * (p - 1)
        if gcd(next_a, next_b) == 1 and is_prime(p):
            yield from prefixes(primes + (p,), next_a, next_b)


def check():
    counts = Counter()
    candidates = []
    max_input_bits = max_factor_bits = 0
    rows = prefixes()
    while batch := list(islice(rows, 256)):
        inputs = [a * b - (b - a) for _, a, b in batch]
        for (primes, a, b), value, factors in zip(batch, inputs, factorizations(inputs), strict=True):
            counts[primes[2]] += 1
            max_input_bits = max(max_input_bits, value.bit_length())
            max_factor_bits = max(max_factor_bits, max(factors).bit_length())
            t = b - a
            for left in divisors(factors):
                right = value // left
                if left >= right:
                    continue
                q, q_rem = divmod(left + b, t)
                r, r_rem = divmod(right + b, t)
                if q_rem or r_rem or q <= primes[-1]:
                    continue
                if not (q < r and a * q * r == b * (q - 1) * (r - 1) + 1):
                    raise ArithmeticError(f"Invalid reconstruction at {primes}, {left}, {right}")
                candidates.append((*primes, q, r))

    print("Six-factor prefixes by third prime:", dict(sorted(counts.items())))
    print("Tail equations:", sum(counts.values()))
    print("Maximum bit lengths of input and returned prime:", max_input_bits, max_factor_bits)
    for row in candidates:
        print("Integer candidate:", row)
        print("Tail factorizations:", factorizations(row[-2:]))
    if counts != EXPECTED_PREFIX_COUNTS or candidates != [EXPECTED_INTEGER_CANDIDATE]:
        raise ArithmeticError("The prefix counts or integer completions differ from the published table")
    if any(is_prime(row[-2]) and is_prime(row[-1]) for row in candidates):
        raise ArithmeticError("A prime completion survived")
    print("Prime completions: 0")


if __name__ == "__main__":
    check()
