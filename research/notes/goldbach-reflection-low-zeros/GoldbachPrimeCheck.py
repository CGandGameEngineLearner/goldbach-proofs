"""Finite check of the 4Nr formula used in the sampling note.

No zeros or asymptotics are used. Both sides act on the same complex
coefficient sequences. The direct side is computed by integer congruences.
"""
from math import gcd, sqrt
from GoldbachTwistCheck import (table, units, conductor, xi4,
                                squarefree_divisors, eps)


def verify(N, r):
    M = 4*N
    q = M*r
    assert gcd(r, M) == 1 and r > 2 and len(units(r)) == r-1
    prim = [p for p in table(M) if conductor(p, M) == M]
    cols = [p for p in table(r) if conductor(p, r) == r]
    mob = [(d, sign*len(units(M//d))) for d, sign in squarefree_divisors(M)]
    assert len(prim) == sum(v for d, v in mob)
    G = [a for a in units(r) if a != N % r]
    def H(u, v):
        return (sum(u[b].conjugate()*v[(N-b) % r] for b in G)
                - u[N % r].conjugate()*v[N % r]/(r-2))/(r-1)
    mat = [[H(x, y) for y in cols] for x in cols]
    for i, x in enumerate(cols):
        for j, y in enumerate(cols):
            assert abs(mat[i][j]-mat[j][i].conjugate()) < eps
            assert abs(mat[i][j]) <= sqrt(r)/(r-1)+1/((r-1)*(r-2))+eps
            unmodified = mat[i][j]+x[N % r].conjugate()*y[N % r]/((r-1)*(r-2))
            assert abs(abs(unmodified)-(1 if i == j else sqrt(r))/(r-1)) < eps
    def mult(A, B):
        return [[sum(x*y for x, y in zip(row, col)) for col in zip(*B)] for row in A]
    square = mult(mat, mat)
    assert abs(sum(square[i][i] for i in range(len(cols)))-(r-3)) < eps
    cube = mult(mat, square)
    assert all(abs(x-y) < eps for a, b in zip(cube, mat) for x, y in zip(a, b))
    # Exact entries of the physical projector recovered by all characters.
    for m in units(r):
        for n in units(r):
            lhs = sum(mat[i][j]*x[m]*y[n].conjugate()
                      for i, x in enumerate(cols) for j, y in enumerate(cols))/(r-1)
            rhs = int((m+n-N) % r == 0)-int(m in G and n in G)/(r-2)
            assert abs(lhs-rhs) < eps
    # Nonperiodic data, covering both m < N and m >> N as well as nonunits.
    A = {m: complex((m*m+4) % 19-8, (m*3+7) % 17-9)/7 for m in range(1, 3*N+9)}
    B = {n: complex((n+6) % 13-3, (n*n+8) % 29-13)/11 for n in range(1, 2*N+q+2)}
    spectral = 0j
    for p in prim:
        left = [sum(a*p.get(m % M, 0)*xi4(m)*x.get(m % r, 0)
                    for m, a in A.items() if m % 2) for x in cols]
        right = [sum(b*p.get(n % M, 0)*y.get(n % r, 0)
                     for n, b in B.items()) for y in cols]
        spectral += p[N-1]*sum(mat[i][j]*x*y.conjugate()
                               for i, x in enumerate(left) for j, y in enumerate(right))
    spectral /= len(prim)*(r-1)
    physical = 0j
    for m, a in A.items():
        if gcd(m, q) != 1:
            continue
        for n, b in B.items():
            if gcd(n, q) != 1:
                continue
            modM = sum(v for d, v in mob if (m+n-N) % (M//d) == 0)/len(prim)
            modr = int((m+n-N) % r == 0)-int(m % r in G and n % r in G)/(r-2)
            physical += a*b.conjugate()*modM*modr
    assert abs(spectral-physical) < eps*(1+abs(physical)), (N, r, spectral, physical)
    return len(prim)*(r-2)**2


if __name__ == "__main__":
    tests = [(N, r) for N in (2, 4, 6, 8, 10, 12, 14, 18, 24, 30)
             for r in (3, 5, 7, 11, 13, 17, 19) if N % r]
    total = sum(verify(N, r) for N, r in tests)
    print("Finite primitive 4Nr projection, all local entries, H^3=H, rank r-3")
    print("and complex double sum: passed", len(tests), "(N,r) pairs,", total, "matrix entries")
    print("Double precision, comparison tolerance", eps, "; no assertion about zeros.")
