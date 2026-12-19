# Chen witnesses at multiples of eight

For every rational integer $n$ divisible by 8, each representation $n=p+q$ satisfying the frozen Chen condition has nonzero $\sqrt2$ coefficients in both $p$ and $q$. The rational targets $8r$ for primes $r\equiv3,5\pmod8$ explicitly realize such representations, with all prime factors totally positive and target norm arbitrarily large. [Lean proof](Zsqrt2ChenMultiplesOfEight.lean)

The task `L-goldbach-zsqrt2-chen-type` requires a prime element $p$ and a remainder $q$ which is a unit or a product of exactly two prime elements. Its hypothesis imposes total positivity on the target and allows either sign at the summands. Hinz's theorem produces a totally positive prime summand and a totally positive remainder whose principal ideal has **at most** two prime-ideal factors counted with multiplicity. In this norm-Euclidean ring the one-factor case gives a prime remainder. The same remainder belongs to neither of the two frozen alternatives. The full assertion for every sufficiently large totally positive even target remains open. [Hinz, definition of $\Pi_m$ and main theorem, pp. 335–336](https://matwbn.icm.edu.pl/ksiazki/aa/aa58/aa5843.pdf#page=1)

## A necessary condition on the summands

For rational integers, primality in $\mathbb Z[\sqrt2]$ means that the absolute value is an ordinary prime congruent to 3 or 5 modulo 8. Suppose $p$ is rational in a Chen representation of $8k$. Then $q$ is also rational and $|q|\equiv3,5\pmod8$. Such $q$ cannot be a unit.

To test whether $q$ can be a product of two prime elements, take a rational prime $\ell\mid |q|$ congruent to 3 or 5 modulo 8. Such a divisor exists because the other odd residue classes $1,7$ form a multiplicative subgroup. The quotient $q/\ell$ has absolute value congruent to 1 or 7 modulo 8. If $q=ab$ with prime elements $a,b$, the prime $\ell$ divides one of them and is associated to that factor. Hence $q/\ell$ is associated to the other factor and must be prime, contradicting the rational prime criterion. Since the two $\sqrt2$ coefficients sum to zero, they must both be nonzero. [Registered prime norm criterion](../../../lean/Conjectures/Goldbach/Zsqrt2PrimeNormCriterion.lean)

## An unbounded exact-factor family

The identity $8=u+v$, with $u=3-2\sqrt2$ and $v=5+2\sqrt2$, has a totally positive unit $u$ of norm 1 and a totally positive prime $v$ of norm 17. For any inert rational prime $r$ as above,

$$ 8r = ru + r v . $$

Here $ru$ is a prime associate of $r$ and $rv$ is the product of the two totally positive primes $r,v$. Their $\sqrt2$ coefficients are $-2r$ and $2r$. Dirichlet's theorem supplies arbitrarily large $r$ in the class 3 modulo 8. More generally, multiplying a totally positive unit-plus-prime representation by a totally positive prime gives an exact two-factor Chen representation. [Pinned Dirichlet theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/PrimesInAP.lean)

## Which even rational residue classes admit rational witnesses?

Among the even classes modulo 8, exactly 2, 4 and 6 contain arbitrarily large targets with both a totally positive ternary representation and an exact Chen representation using rational prime elements for the first summand and both factors. The construction uses the following fixed remainders.

| Target modulo 8 | Rational prime $p$ modulo 8 | Target | Exact factorization | Binary decomposition of the remainder |
| --- | --- | --- | --- | --- |
| 2 | 3 | $p+15$ | $3\cdot5$ | $(2+\sqrt2)+(13-\sqrt2)$ |
| 4 | 3 | $p+9$ | $3\cdot3$ | $(2+\sqrt2)+(7-\sqrt2)$ |
| 6 | 5 | $p+9$ | $3\cdot3$ | $(2+\sqrt2)+(7-\sqrt2)$ |

The two nonramified quadratic summands in the table have norms 167 and 47. The zero class is excluded by the necessary condition above even when the prime factors of the rational remainder may belong to the entire ring.

## Replay

The sole import is `Zsqrt2FiniteTernaryAndChen`. Build its compiled interface as in `Mitsui.md`, then run from the repository's `lean` directory

```sh
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
  ../research/reference-proofs/zsqrt2-goldbach/Zsqrt2ChenMultiplesOfEight.lean
```

The five axiom audits report only `propext`, `Classical.choice` and `Quot.sound` under Lean 4.36.0. The obstruction and the construction use the project's algebraic results and Mathlib's Dirichlet theorem.
