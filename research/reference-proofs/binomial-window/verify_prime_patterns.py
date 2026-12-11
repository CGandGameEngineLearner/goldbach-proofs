from itertools import product
from math import prod


def valuation(x, p):
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def central_valuation(x, p):
    carry = total = 0
    while x > 0 or carry:
        digit = x % p
        carry = (2 * digit + carry) // p
        total += carry
        x //= p
    return total


def clearing_valuations(n, k, p):
    a = sum(valuation(n + i + 1, p) for i in range(k))
    q = sum(valuation(2 * (n + i) + 1, p) for i in range(k))
    c = central_valuation(n + k, p)
    return max(0, a + q - c), max(0, a - c)


verified = 0
for k in (2, 3, 4, 6, 8):
    odd_product = prod(range(1, 2 * k, 2))
    for p in (3, 5, 7, 11, 13):
        if p >= 2 * k:
            continue
        exponent = 2 * valuation(odd_product, p) + 4 * k + 1
        n = (p**exponent - 1) // 2
        shift = 1
        while shift <= 2 * (n + k):
            shift *= p
        baseline = clearing_valuations(n, k, p)
        assert baseline[0] > baseline[1]
        for word in product(range((p + 1) // 2), repeat=3):
            h = sum(d * p**i for i, d in enumerate(word))
            assert clearing_valuations(n + shift * h, k, p) == baseline
            verified += 1
print(f'Checked complete valuation pairs for {verified} three-digit odd-prime extensions.')
