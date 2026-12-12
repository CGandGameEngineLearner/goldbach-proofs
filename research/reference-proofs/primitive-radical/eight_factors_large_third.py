"""Check the eight-prime branch starting with 3, 5 and a third prime at least 23.

Run beside enumerate_supports.py, with Python 3.10+ and GNU factor.
"""

from collections import Counter
from itertools import islice
from math import gcd

from enumerate_supports import divisors, factorizations, is_prime, pair_equations


EXPECTED_COUNTS = {23: 162379, 29: 46680, 37: 3723, 43: 1718, 47: 683,
                   53: 260, 59: 140, 67: 59, 73: 18, 79: 2}


def equations():
    for c in range(23, 97, 2):
        initial_a, initial_b = 15*c, 16*(c-1)
        if not is_prime(c) or 3 % gcd(initial_a, initial_b) or 16*(c-1)**6 >= 15*c**6:
            continue
        for value, t, b, prefix in pair_equations(8, (3, 5, c), initial_a, initial_b // 2):
            a = b - t
            d = gcd(a, b)
            if value != a*b - 3*t or 3 % d or prefix[-1] >= 2*b // t:
                continue
            yield prefix, a // d, b // d, 3 // d, value // d**2


def check():
    counts = Counter()
    hits = Counter()
    max_input = max_factor = 0
    rows = equations()
    while batch := list(islice(rows, 256)):
        factors = factorizations([row[-1] for row in batch])
        for (prefix, a, b, gap, value), primes in zip(batch, factors, strict=True):
            counts[prefix[2]] += 1
            max_input = max(max_input, value.bit_length())
            max_factor = max(max_factor, max(primes).bit_length())
            for u in divisors(primes):
                v = value // u
                if u >= v:
                    continue
                q, q_rem = divmod(u+b, b-a)
                r, r_rem = divmod(v+b, b-a)
                if q_rem or r_rem or q <= prefix[-1]:
                    continue
                if not q < r or a*q*r - b*(q-1)*(r-1) != gap:
                    raise ArithmeticError("Invalid integer pair reconstruction")
                witness = next(((d, x) for d in (3, 5, 17) for x in (q, r)
                                if 1 < d < x and x % d == 0), None)
                if witness is None:
                    raise ArithmeticError(f"No proper divisor certified for {prefix}, {q}, {r}")
                hits[prefix[2]] += 1
                print(prefix, (q, r), "proper divisor", witness[0], "of", witness[1])

    if counts != EXPECTED_COUNTS or hits != {23: 8, 29: 4}:
        raise ArithmeticError("Counts differ from the published certificate")
    print("Tail equations by third prime:", dict(sorted(counts.items())))
    print("Tail equations:", sum(counts.values()), "integer candidates:", sum(hits.values()))
    print("Maximum bit lengths of input and returned prime:", max_input, max_factor)
    print("Prime completions: 0")


if __name__ == "__main__":
    check()
