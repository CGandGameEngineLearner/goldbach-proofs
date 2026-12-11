from math import comb, factorial, gcd, prod


def v2(n):
    return (n & -n).bit_length() - 1


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def disagree(n, k):
    m = n + k
    f = factorial(m) ** 2
    a = prod(range(n + 1, m + 1))
    return f // gcd(f, factorial(2 * n)) != a // gcd(a, comb(2 * m, m))


for r in range(1, 20):
    count = sum(m.bit_count() <= v2(m) for m in range(1, 2**r + 1))
    assert count == fib(r + 1)
for n in range(160):
    assert disagree(n, 1) == ((n + 1).bit_count() <= v2(n + 1))
for k in range(1, 12):
    ell = (k - 1).bit_length()
    for m in range(1, 80):
        if m.bit_count() <= v2(m):
            assert disagree((m << ell) - 1, k)
print('Verified 19 dyadic prefixes, 160 exact unit windows, and all injections for k≤11, m<80.')
