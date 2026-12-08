"""Reproduce the finite search for odd primitive non-deficient integers with up to seven primes.

Requires Python 3.10+ and GNU coreutils' factor executable. Every factorization
is checked before it is used to enumerate divisors.
"""

import itertools
import math
import subprocess
from collections import Counter
from fractions import Fraction
from functools import lru_cache


PRIME_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
EXPECTED = {
    6: [(3, 5, 17, 257, 117163, 148727)],
    7: [(3, 5, 17, 353, 929, 104499937, 418600093)],
}


@lru_cache(maxsize=4096)
def is_prime(number):
    if number < 2:
        return False
    for prime in PRIME_BASES:
        if number % prime == 0:
            return number == prime

    odd_part = number - 1
    twos = 0
    while odd_part % 2 == 0:
        twos += 1
        odd_part //= 2
    for base in PRIME_BASES:
        residue = pow(base, odd_part, number)
        if residue in (1, number - 1):
            continue
        for _ in range(twos - 1):
            residue = residue * residue % number
            if residue == number - 1:
                break
        else:
            return False
    # Sorenson and Webster (Math. Comp. 86, 2017) bound the first composite
    # passing all twelve bases above 2^64.
    if number.bit_length() <= 64:
        return True

    # Pocklington with the full factorization of number - 1. A failed
    # certificate stops the calculation and never discards a possible prime.
    for prime in set(factorizations([number - 1])[0]):
        for base in range(2, 4097):
            if (pow(base, number - 1, number) == 1
                    and math.gcd(pow(base, (number - 1) // prime, number) - 1, number) == 1):
                break
        else:
            raise ArithmeticError(f"No primality certificate for {number} at {prime}")
    return True


def factorizations(numbers):
    result = subprocess.run(
        ["factor"], input="\n".join(map(str, numbers)) + "\n",
        text=True, capture_output=True, check=True,
    )
    rows = []
    for number, line in zip(numbers, result.stdout.splitlines(), strict=True):
        label, entries = line.split(":")
        factors = [int(entry) for entry in entries.split()]
        if (int(label) != number or math.prod(factors) != number
                or not all(is_prime(prime) for prime in factors)):
            raise ArithmeticError(f"Invalid factorization for {number}")
        rows.append(factors)
    return rows


def divisors(factors):
    values = [1]
    for prime, multiplicity in Counter(factors).items():
        values = [value * prime**power for value in values for power in range(multiplicity + 1)]
    return values


def pair_equations(count, prefix=(), radical=1, totient=1):
    """Generate (factorization input, t, D, prefix) for the final two primes."""
    remaining = count - len(prefix)
    if remaining == 2:
        double_phi = 2 * totient
        deficiency = double_phi - radical
        # Necessarily 0 < 2*gap < count - 1 + prefix[0], with gap odd.
        largest_gap = (count + prefix[0] - 2) // 2
        for gap in range(1, largest_gap + 1, 2):
            value = double_phi * radical - deficiency * gap
            if value > 0:
                yield value, deficiency, double_phi, prefix
        return

    lower = prefix[-1] + 2 if prefix else 3
    for prime in itertools.count(lower, 2):
        if radical * prime**remaining <= 2 * totient * (prime - 1)**remaining:
            break
        next_radical = radical * prime
        next_totient = totient * (prime - 1)
        if next_radical < 2 * next_totient and is_prime(prime):
            yield from pair_equations(count, prefix + (prime,), next_radical, next_totient)


def blocking_divisors(support):
    """Return the primes p for which the smallest exponent model has n₀/p non-deficient."""
    radical = math.prod(support)
    powers = []
    for prime in support:
        power = prime**2
        while power < 2 * radical:
            power *= prime
        powers.append(power)
    abundancy = math.prod(
        Fraction((power - 1) * prime, power * (prime - 1))
        for prime, power in zip(support, powers, strict=True)
    )
    return [prime for prime, power in zip(support, powers, strict=True)
            if abundancy * Fraction(power - prime, power - 1) >= 2]


def check(count):
    equations = pair_equations(count)
    tested = 0
    candidates = []
    while batch := list(itertools.islice(equations, 256)):
        factored = factorizations([equation[0] for equation in batch])
        for (value, deficiency, double_phi, prefix), factors in zip(batch, factored, strict=True):
            tested += 1
            for left in divisors(factors):
                right = value // left
                if left >= right:
                    continue
                q, q_remainder = divmod(left + double_phi, deficiency)
                r, r_remainder = divmod(right + double_phi, deficiency)
                if q_remainder or r_remainder or q <= prefix[-1]:
                    continue
                if is_prime(q) and is_prime(r):
                    support = prefix + (q, r)
                    blockers = blocking_divisors(support)
                    if not blockers:
                        raise ArithmeticError(f"Unresolved support {support}")
                    candidates.append(support)
                    print(f"  {support}, non-deficient divisor n₀/{blockers[0]}")
    if sorted(candidates) != EXPECTED.get(count, []):
        raise ArithmeticError(f"Unexpected supports at omega={count}: {candidates}")
    print(f"omega={count}, equations={tested}, candidate supports={len(candidates)}")


if __name__ == "__main__":
    for count in range(3, 8):
        check(count)
