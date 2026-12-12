"""verify_small.py — independent brute-force check of x2scan output for small limits.

Computes Lambda(n) by a smallest-prime-factor sieve (n <= 2e6), then psi(x;q,a) and the running
maximum of |phi*psi - x| / (phi*sqrt(x)) at jump points.
"""
import math
import subprocess
import sys
import tempfile
import os

EXE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "x2scan.exe")


def lam_list(nmax):
    spf = list(range(nmax + 1))
    for i in range(2, int(nmax ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, nmax + 1, i):
                if spf[j] == j:
                    spf[j] = i
    lam = [0.0] * (nmax + 1)
    for n in range(2, nmax + 1):
        p = spf[n]
        m, e = n, 0
        while m % p == 0:
            m //= p
            e += 1
        lam[n] = math.log(p) if m == 1 else 0.0
    return lam


def brute(q, nmax, lam):
    phi = q
    m = q
    p = 2
    while p * p <= m:
        if m % p == 0:
            while m % p == 0:
                m //= p
            phi -= phi // p
        p += 1
    if m > 1:
        phi -= phi // m
    psi = [0.0] * q
    best, besta, bestn = 0.0, 0, 0
    for n in range(2, nmax + 1):
        if lam[n] == 0.0:
            continue
        a = n % q
        if math.gcd(a, q) != 1:
            continue
        psi[a] += lam[n]
        r = abs(phi * psi[a] - n) / (phi * math.sqrt(n))
        if r > best:
            best, besta, bestn = r, a, n
    return best, besta, bestn


def main():
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 100000
    lam = lam_list(nmax)
    bb, ba, bn = brute(q, nmax, lam)
    with tempfile.TemporaryDirectory() as td:
        outp = os.path.join(td, "o.txt")
        subprocess.run([EXE, "-q", str(q), "-l", str(nmax), "-s", "65536", "-o", outp],
                       check=True)
        txt = open(outp).read()
    got = None
    for line in txt.splitlines():
        if line.startswith("MAXR "):
            parts = line.split()
            got = (float(parts[1]), int(parts[3]), int(parts[5]))
    print(f"q={q} nmax={nmax}")
    print(f"brute  maxr={bb:.9f} class={ba} argn={bn}")
    print(f"x2scan maxr={got[0]:.9f} class={got[1]} argn={got[2]}")
    ok = abs(bb - got[0]) < 2e-6 and ba == got[1] and abs(bn - got[2]) <= 1
    print("MATCH" if ok else "MISMATCH")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

