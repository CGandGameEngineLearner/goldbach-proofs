# A one-sided twin condition in Chen–Goldbach windows

Each of the three frozen hypotheses below implies that there are infinitely many twin primes. Each also implies a quantitative lower bound for the number of twin pairs up to every sufficiently large endpoint.

A Chen prime is a prime $r$ for which $r+2$ has at most two prime factors, counted with multiplicity. All three hypotheses call an integer $n\equiv4\pmod6$ represented if $n=p+q$ with $p,q$ Chen primes and $p+2$ prime. Thus $p,p+2$ form a twin pair. Each hypothesis bounds the number of unrepresented eligible integers in its own window by $CX^{1-\delta}$, for some $C>0$, $0<\delta<1$, and every sufficiently large integer $X$.

| Frozen goal | Parent declaration and premise | Inclusive integer window |
|---|---|---|
| `934cc9cc285f18b3e60c773a` | `Conjectures.Cuts.Cut5879c23bd639775f2efff0cd`, first | $[X,X+\lfloor X/3\rfloor]$ |
| `8be98c1999ef2e915efe322b` | `Conjectures.Cuts.Cut6901854c123924487d8da14c`, first | $[X,X+\lfloor X/6\rfloor]$ |
| `3fa8c592feaa3a040b699e60` | `Conjectures.Cuts.Cut6901854c123924487d8da14c`, second | $[X+\lfloor X/6\rfloor+1,X+\lfloor X/3\rfloor]$ |

The two frozen parent declarations record the representation predicate as well as the endpoints. [Left third](../../lean/Conjectures/Cuts/Cut5879c23bd639775f2efff0cd.lean) · [Two sixths](../../lean/Conjectures/Cuts/Cut6901854c123924487d8da14c.lean)

## Elementary obstruction

Suppose every lower member of a twin pair is at most $B$. Set $M=6(B+2)!$ and take $n\equiv-2\pmod M$. Then $n\equiv4\pmod6$. In a representation $n=p+q$, the integer $p+2$ divides $M$ and hence divides $q=(n+2)-(p+2)$. Since $q$ is prime and $p+2>1$, this forces $q=p+2$ and $n=2p+2\le2B+2$. Every larger member of the progression is an exception.

For $X=6Mk$, the first two windows contain $(6Mk,7Mk]$ and the third contains $(7Mk,8Mk]$. Each of these blocks contains exactly $k$ integers congruent to $-2\pmod M$. For all large $k$ this gives at least $k$ exceptions, whereas $C(6Mk)^{1-\delta}=o(k)$ for fixed $M$. The contradiction applies to each hypothesis independently. The Lean file proves the factorial divisibility step, the window argument, and the three implications. [TwinObstruction.lean](TwinObstruction.lean)

## A logarithmic lower bound for the number of twin pairs

Write $\pi_2(x)=\#\{p\le x:p,\ p+2\text{ prime}\}$, counting pairs by their lower member. For any sufficiently large integer $x$, take $k=\lfloor x/48\rfloor$ and $X=36k$. In table order the windows become $[36k,48k]$, $[36k,42k]$, and $[42k+1,48k]$. They contain exactly $2k,k,k$ eligible integers, respectively, and all three upper endpoints are at most $x$. For any one hypothesis its exception bound is eventually at most $k/2$. The set $S$ of represented eligible targets in that window therefore has size at least $k/2\ge x/192$.

Each member of $S$ is the sum of a lower twin $p\le x$ and a prime $q\le x$. Counting ordered pairs gives $|S|\le\pi_2(x)\pi(x)$. The prime-counting upper bound $\pi(x)\ll x/\log x$ now gives

$$
\pi_2(x)\gg\log x
$$

for every sufficiently large integer $x$, with the size threshold allowed to depend on the chosen hypothesis. The Lean proof counts pairs and supplies the prime-counting estimate, proves the positive-density bound for each window, and composes them to verify all three logarithmic implications. [Pair count](TwinFrequency.lean) · [Window estimates and final implications](TwinWindowFrequency.lean)

To reproduce with the project's pinned Lean and Mathlib, run the following from the repository's `lean/` directory.

```sh
lake env sh -ec '
  build=$(mktemp -d)
  cd ../research/notes
  export LEAN_PATH="$build:$LEAN_PATH"
  lean -o "$build/TwinObstruction.olean" TwinObstruction.lean
  lean -o "$build/TwinFrequency.olean" TwinFrequency.lean
  lean TwinWindowFrequency.lean
'
```
