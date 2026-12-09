"""Check exact denominator ratios and local sharpness for the two Erdős windows."""

from math import comb, factorial, gcd, lcm, prod


def primes_upto(limit):
    return [p for p in range(2, limit + 1) if all(p % d for d in range(2, int(p**0.5) + 1))]


def odd_df(s):
    return prod(range(1, s + 1, 2))


def odd_part(n):
    return n // (n & -n)


def vp(n, p):
    assert n > 0
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def vp_factorial(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total


def binomial_v(n, p):
    return vp_factorial(2*n, p) - 2*vp_factorial(n, p)


def exponent(k, j, p):
    r = k-1-j
    return 2*vp(odd_df(2*j+1), p) + vp_factorial(2*r, p)


def optimum(k):
    if k == 0:
        return 1
    return 2**k * odd_part(lcm(*(odd_df(2*j+1)**2 * factorial(2*(k-j-1)) for j in range(k))))


def certified_bound(k):
    h = lcm(*(odd_df(2*i-1) * odd_df(2*(k-i)-1) for i in range(k+1)))
    return 2**k * h*h


def local_loss_ratio(m, k, p):
    x = sum(vp(m-i, p) for i in range(k))
    z = k*(p == 2) + sum(vp(2*m-2*i-1, p) for i in range(k))
    b = binomial_v(m, p)
    return max(0, x+z-b) - max(0, x-b)


def check():
    for k in range(21):
        best, bounded = optimum(k), certified_bound(k)
        assert bounded % best == 0
        for m in range(k, k+220):
            a = prod(range(m-k+1, m+1))
            central = comb(2*m, m)
            weak_loss = a // gcd(a, central)
            strong_loss = factorial(m)**2 // gcd(factorial(m)**2, factorial(2*(m-k)))
            assert strong_loss % weak_loss == 0
            assert best % (strong_loss // weak_loss) == 0
        if not k:
            continue
        for p in primes_upto(2*k):
            if p == 2:
                m = 2**(k+3)
                expected = k
            else:
                j = max(range(k), key=lambda j: exponent(k,j,p))
                expected = exponent(k,j,p)
                power = 1
                while p**power <= 2*k or power < expected + 3:
                    power += 1
                m = (p**power + 2*j + 1)//2
            assert local_loss_ratio(m, k, p) == expected == vp(best, p)
        step = factorial(2*k+1)**2
        for j in range(1, 11):
            m = step*j-1
            for p in primes_upto(4*k):
                assert local_loss_ratio(m, k, p) == 0
        if k <= 8:
            print(f"k={k} optimal={best} verified_upper={bounded}")
    print("Checked 4,620 exact factorial pairs and all predicted local extremizers through k=20, and the first 10 progression terms at primes up to 4k for every 1<=k<=20.")


if __name__ == "__main__":
    check()
