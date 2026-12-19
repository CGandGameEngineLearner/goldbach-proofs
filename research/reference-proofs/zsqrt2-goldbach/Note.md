# A sharp finite ternary threshold in $\mathbb Z[\sqrt2]$

Every totally positive $z\in\mathbb Z[\sqrt2]$ with $37\le N(z)\le400$ is a sum of three totally positive prime elements. The rational integer $6$, of norm 36, has no such representation. Thus **37 is the least threshold for targets of norm at most 400**. A second theorem gives rational even targets of arbitrarily large norm satisfying both the ternary and Chen conclusions. [Lean proof](Zsqrt2FiniteTernaryAndChen.lean)

The project tasks are `L-goldbach-zsqrt2-totally-positive-ternary` (statement SHA-256 `20ad7f7cd272999a3326ff3010dceaae2ce04b9e4b6f9196413253c01419ba66`) and `L-goldbach-zsqrt2-chen-type` (`f564d45d5099e7a3679598465b388eb4331583d52e1dc1ec70f7f03eea830fd6`). Write $z=a+b\sqrt2$ and $N(z)=a^2-2b^2$. The registered condition for total positivity is $a>0$ and $N(z)>0$. The ternary task covers both parities. The Chen task requires $\sqrt2\mid z$ and a representation $z=p+q$ with $p$ prime and $q$ a unit or the product of two prime elements. Mitsui’s odd-target theorem and the even exceptional-set estimate give further coverage beyond norm 400. Uniform ternary coverage for sufficiently large even targets and the uniform Chen assertion remain open. [Analytic results and density proof](Mitsui.md)

## From a norm bound to a finite certificate

Multiply by $3-2\sqrt2$ when $2b>a$, and by $3+2\sqrt2$ when $2b<-a$. These inverse totally positive units preserve the norm and decrease the positive integer $a$ at each step. The final representative satisfies $|2b|\le a$, hence $a^2\le2N(z)$. For $N(z)\le400$ it lies in $1\le a\le28$, $|b|\le14$. Multiplication by the inverse unit transports any three-prime representation to the original target, including targets with arbitrarily large coefficients.

There are 238 balanced integer pairs in the stated norm interval. The first norm attained in that interval is 41. The obstruction at 36 fixes the threshold at 37 even though norms 37 through 40 have no representatives. The kernel checks that the first two primes can be selected from $2\pm\sqrt2,3,3\pm\sqrt2$ and that subtracting them leaves a totally positive prime. The test uses the project's prime norm criterion, including the inert case of a squared rational prime. For sharpness, take $z=6$. Each of three totally positive primes would need real coefficient 2. Such a prime has $\sqrt2$ coefficient $1$ or $-1$, since $2=(\sqrt2)^2$ is composite. Three odd coefficients cannot sum to zero. [Prime norm criterion](../../../lean/Conjectures/Goldbach/Zsqrt2PrimeNormCriterion.lean) [Ramification at two](../../../lean/Conjectures/Goldbach/Zsqrt2RamifiedTwo.lean) [Totally positive multiplication](../../../lean/Conjectures/Goldbach/Zsqrt2TotallyPositiveMulClosed.lean)

## An unbounded common family

For any rational prime $p\equiv3$ or $5\pmod8$, the element $p$ remains prime in $\mathbb Z[\sqrt2]$. The even rational target $p+9$ has the two decompositions

$$
p+9 = p+(2+\sqrt2)+(7-\sqrt2) = p+3\cdot3 .
$$

All displayed prime elements are totally positive. Their norms include $N(2+\sqrt2)=2$ and $N(7-\sqrt2)=47$. The Chen remainder has exactly two prime factors counted with multiplicity. Dirichlet's theorem in the class $3\pmod8$ gives arbitrarily large $p$, hence arbitrarily large target norms. [Mathlib's pinned proof of Dirichlet's theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/PrimesInAP.lean)

## Replay

From a checkout of the repository with its pinned Mathlib dependencies installed, run

```sh
cd lean
lake build +Conjectures.Goldbach.Zsqrt2RamifiedTwo \
  +Conjectures.Goldbach.Zsqrt2PrimeNormCriterion \
  +Conjectures.Goldbach.Zsqrt2TotallyPositiveMulClosed
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
  ../research/reference-proofs/zsqrt2-goldbach/Zsqrt2FiniteTernaryAndChen.lean
```

The five `#print axioms` checks cover the global necessary threshold, the finite range, its sharpness, the unbounded exact-factor family, and its implication for both registered conclusions. Each reports only `propext`, `Classical.choice` and `Quot.sound` under Lean 4.36.0.

## Multiples of eight

Every Chen representation of a rational target divisible by 8 requires a nonzero $\sqrt2$ coefficient in both summands. The appendix constructs such representations with an exact two-factor remainder on an unbounded family. [Proof and verification](Chen.md)
