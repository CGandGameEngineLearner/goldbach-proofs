"""Exact constant checks and a separate finite orthogonality test.

Uses no table of L-function zeros. This is not a proof of a correlation estimate.
"""
from fractions import Fraction as F
from math import factorial, gcd, log, pi
from cmath import exp
from math import isqrt


def positive_series():
    # log 2 = 2 atanh(1/3), with the tail bounded by a geometric series.
    n = 14
    x = F(1, 3)
    lower = 2 * sum(x ** (2*j+1) / (2*j+1) for j in range(n))
    upper = lower + 2 * x ** (2*n+1) / ((2*n+1)*(1-x*x))
    return lower, upper


def sieve(n):
    a = bytearray(b'\1')*(n+1)
    a[:2] = b'\0\0'
    for j in range(2,isqrt(n)+1):
        if a[j]:
            a[j*j::j] = b'\0'*((n-j*j)//j+1)
    return a


def constants():
    def cos_lower(x):
        return sum((-1)**r * x**(2*r)/factorial(2*r) for r in range(6))
    assert cos_lower(F(3,2)) > F(1,16)
    assert sum(F(6**r,factorial(r)) for r in range(18)) > 400
    assert 5 - 4*F(264,254) > F(84,100)
    assert F(264,254)**2/4 < F(271,1000)
    assert 260**2/(2*F(314,100)*254) < 43
    assert 43**4*F(4,3)**3 < 3700**2
    assert (F(84,100)-F(271,1000)-F(55,100)-F(1,2000))/3700 == F(1,200000)
    lo2, hi2 = positive_series()
    lo3 = 2*sum(F(1, (2*j+1)*2**(2*j+1)) for j in range(25))
    hi3 = lo3 + 2*F(1,51*2**51)*F(4,3)
    low, high = 6*lo3-8*hi2, 6*hi3-8*lo2
    assert F('1.04649') < low < high < F('1.04650')
    assert 1-high/4 > F('0.7383')
    assert (1-high/4-F('0.73')-F('0.0003'))/4 > F(1,500)
    print('diagonal integral between', float(low), 'and', float(high))
    # Opposite dilations under the additional GRH assumption.
    U=F(128,100)
    cosh_hi=sum(U**(2*j)/factorial(2*j) for j in range(8))+2*U**16/factorial(16)
    assert U**2/(17*18) < F(1,2)
    assert F('1.022')*cosh_hi < 2 and F('.489')**2>F(3,16)
    assert F(22,7)**2/9 < F('1.11')
    assert 1-F('1.11')/U**2 > F('.322')
    assert 1/(8*F('.49')) < F('.256')
    assert (F('.322')-F('.256')-F('.060')-F('.001'))/2500 >= F(1,500000)
    print('opposite dilation constants passed')
    # Tail product >= 1 - sum_{m>=r} 1/m^2 >= 1 - 1/(r-1).
    r = 20000
    p = sieve(r)
    prod = F(1)
    for prime in range(3,r+1,2):
        if p[prime]:
            prod *= 1-F(1,(prime-1)**2)
    assert prod*(1-F(1,r-1)) > F(6601,10000)
    print('twin-prime product lower bound', float(prod*(1-F(1,r-1))))
    print('fixed and moving window rational checks passed')


def parity_test(n):
    # n = 2^k. The units are represented uniquely as (-1)^e 5^j.
    G = {((-1)**e*pow(5,j,n))%n: (e,j)
         for e in range(2) for j in range(n//4)}
    assert len(G) == n//2
    # This checks both the inverse and the sign on non-real characters.
    A = {u: ((17*u+1)%31-15)/31 for u in G}
    B = {u: ((u*u+9*u+1)%23-11)/23 for u in G}
    direct = sum(A[u]*B[-u%n] for u in G)
    projected = 0j
    for sign in range(2):
        for j in range(n//4):
            def chi(u):
                e, k = G[u]
                return (-1)**(sign*e)*exp(2j*pi*j*k/(n//4))
            sA = sum(A[u]*chi(u) for u in G)
            sB = sum(B[u]*chi(u) for u in G)
            projected += (-1)**sign*sA*sB.conjugate()
    assert abs(direct-projected/len(G)) < 1.e-9


def conductor_tests():
    def phi_p(p, k):
        return (p-1)*p**(k-1) if k else 1
    def local(p, e):
        # Sum of parity over characters with conductor exactly p^e.
        s = int(p**e <= 2)*phi_p(p,e)
        return s - (int(p**(e-1) <= 2)*phi_p(p,e-1) if e else 0)
    for p in (2,3,5,7,11,13,17):
        for e in range(1,10):
            weighted = sum(j*local(p,j) for j in range(e+1))
            assert weighted == (0 if p==2 and e==1 else (-2 if p==2 else -1))
    for n in range(4,251,2):
        for p in (2,3,5,7,11):
            r=n
            while r%p==0:
                r//=p
            for j in range(1,5):
                m=p**j
                tot_r = sum(gcd(a,r)==1 for a in range(1,r+1))
                value = tot_r*int((m+1)%r==0)
                assert value <= min(m+1,n)
    print('conductor and Euler-factor arithmetic checks passed')


if __name__ == '__main__':
    constants()
    conductor_tests()
    for n in (8,16,32,64,128,256,512):
        parity_test(n)
    print('finite parity projections for powers of two 8..512 passed (floating point)')
