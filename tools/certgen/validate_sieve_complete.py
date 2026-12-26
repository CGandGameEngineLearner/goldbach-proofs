"""Validate the complete pure-Python sieve against a direct 562-rough count.

`sieve(a)` bit 2*k (resp 2*k+1) is 0 iff 6*(a//6)+1+6*k (resp +5+6*k) has a
divisor among the sieve's prime periods.  RoughRange 562 keeps only integers
with no prime factor <= 562.  The sieve uses 49 prime periods <= 562, so it is
conservative: any bit it clears is a genuine non-rough number.

We check, for a window of a values, that every bit cleared by the sieve is
indeed a number with a small prime factor.  This is the soundness property the
certificate relies on.
"""

from __future__ import annotations

import os

import sieve_complete

root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
text = open(sieve_complete.LEAN, encoding='utf-8').read()
sv = sieve_complete.Sieve(text)

SMALL_PRIMES = []
for p in range(2, 563):
    if all(p % d for d in range(2, int(p ** 0.5) + 1)):
        SMALL_PRIMES.append(p)

ok = True
tested = 0
for b in [0, 1, 17, 999, 12345, 500001947664]:
    a = 6 * b
    v = sv(a)
    for k in range(64):
        for res, bitpos in ((1, 2 * k), (5, 2 * k + 1)):
            n = a + res + 6 * k
            cleared = ((v >> bitpos) & 1) == 0
            has_small = any(n % p == 0 for p in SMALL_PRIMES if p > 3)
            tested += 1
            if cleared and not has_small:
                ok = False
                print('  UNSOUND b=%d k=%d n=%d cleared but no small factor' % (b, k, n))
print('tested %d bits: %s' % (tested, 'SOUND' if ok else 'UNSOUND'))
