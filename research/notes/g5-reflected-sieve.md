# A finite sieve for the two shifts of a Goldbach pair

[Route and task sources](../problems/goldbach/routes/g5-reflected-sieve/) ·
[Parent question](../problems/goldbach/routes/dyadic-reflection/tasks/L-goldbach-balanced-chen-prime-pairs.json)

## Scope

Fix an even integer $N$ and a finite set $S$ of integers $0\le n\le N$.
The same row carries $x=n+2$ and $y=N-n+2$. For the balanced Chen
application, give weight one to rows with $n,N-n$ prime and
$|2n-N|^2\le N$, and zero elsewhere. Both tasks allow other weights.
Neither assumes a lower bound on the number of prime pairs.

The starting point is Jianhua Yang, [*Rational values of two symmetric sums and the five-variable threshold*, v1.1.0](https://doi.org/10.5281/zenodo.25471159)
and its [public Lean release](https://github.com/HuaHuaOfficial/math/releases/tag/v1.1.0).
The links below pin the source revision. Only the finite sieve arguments
are used here. The simultaneous prime-value theorems count points in
two-dimensional boxes and do not give uniform estimates on $x+y=N+4$.

## One error per intersection

[Task 1](../problems/goldbach/routes/g5-reflected-sieve/tasks/L-goldbach-g5-reflected-block-transfer.json)
specializes the G5 [weighted moment comparison](https://github.com/HuaHuaOfficial/math/blob/e2abf1c1e4f13de468466cc1ef6f72c9c9fb8c9c/lean/ReciprocalSums/Sieve/RootMomentTransfer.lean#L74)
and [uniform depth theorem](https://github.com/HuaHuaOfficial/math/blob/e2abf1c1e4f13de468466cc1ef6f72c9c9fb8c9c/lean/ReciprocalSums/Sieve/RootUniversalSieve.lean#L54).
The event for a prime $p<u$ is $p\mid xy$. If $p\mid N+4$, the two
forbidden residues $-2,N+2$ coincide modulo $p$. Even then $p$ occurs
only once in the index set. The density for unrestricted residues would
be the number of distinct forbidden residues divided by $p$. The task
allows other models and retains the discrepancy for the actual weights.

Partition these primes by a block map $b$. Given $c,C$ with $0<c\le1$
and $C\ge0$, choose a starting depth $d$ before choosing $N$, the
partition, or the weights. Write $r_j=2(d+j)$, let $V=\prod_{p<u}(1-g_p)$
over primes, and use $X$ for the nonnegative model mass. Assume
$0\le g_p\le1-c$ and total density at most $C$ in each block. For each
subset $D$ of primes the discrepancy is

$$
e(D)=\left|\sum_{\substack{n\in S\\p\mid xy\ \forall p\in D}} w(n)
              - X\prod_{p\in D}g_p\right|.
$$

The upper error $E_+$ sums $e(D)$ over subsets meeting every cap $r_j$.
The lower error $E_-$ also admits subsets exceeding **one** cap by one.
A tuple of block subsets is recovered from its union by intersection
with each block. This explains both the support and the absence of a
multiplicity factor. The empty subset pays for any mismatch in total mass.

Let $A$ be the rows surviving all primes below $u$. The requested bounds
for nonnegative weights are $XV/2-E_-\le w(A)\le2XV+E_+$.

## Two quotient corrections on one row

[Task 2](../problems/goldbach/routes/g5-reflected-sieve/tasks/L-goldbach-g5-paired-buchstab-correction.json)
uses the public [first-factor correction](https://github.com/HuaHuaOfficial/math/blob/e2abf1c1e4f13de468466cc1ef6f72c9c9fb8c9c/lean/ReciprocalSums/Arithmetic/Buchstab.lean#L53)
and [multiplicative decomposition](https://github.com/HuaHuaOfficial/math/blob/e2abf1c1e4f13de468466cc1ef6f72c9c9fb8c9c/lean/ReciprocalSums/Arithmetic/Buchstab.lean#L118).
The [norm cutoff argument](https://github.com/HuaHuaOfficial/math/blob/e2abf1c1e4f13de468466cc1ef6f72c9c9fb8c9c/lean/ReciprocalSums/Arithmetic/Buchstab.lean#L237)
has an elementary integer specialization. Work with $2\le u\le z$
and both shifts in $[z,z^3)$. For each shifted value $t$ let $M(t)$
be its distinct prime divisors in $[u,z)$. For $p\in M(t)$ inspect
$Q=M(t/p)$. The correction is zero if $Q$ contains a smaller prime.
Otherwise it is $|Q|-1_{p\in Q}$. Add these corrections to $1-|M(t)|$
to obtain $D(t)$.

For example, take $N=46$, $n=23$, $u=5$, $z=7$. Both shifts are 25.
The row survives the first sieve. For each endpoint $Q=\{5\}$, so
the correction is zero and $D(25)=0$. Omitting the repeated-factor
subtraction would count the row at the higher cutoff. It is a valid
Chen pair, which illustrates why this route selects only a subset.

For signed weights the identity keeps $D(x)D(y)$ on the same row.
On $A$ each factor tests survival up to $z$. The strict cube cutoff
excludes three prime factors counted with multiplicity. A surviving
endpoint is prime or a product of two primes at least $z$, possibly equal.

## What remains for Goldbach

For the indicated nonnegative prime-pair weights set
$J=\sum_{n\in A}w(n)(1-D(x)D(y))$. Combining the two proposed statements
would give a sufficient test $XV/2>E_-+J$ for a balanced Chen pair.
A concrete compatible choice on a central window for large $N$ is
$z=\lfloor N^{1/3}\rfloor+1$ with $x,y\le N$ and $x,y\ge z$.
The two tasks leave the size of each of $X V$, $E_-$ and $J$ open.
The parent requires a power saving for exceptional targets. A bound for
a whole shell or two unrelated one-sided averages does not supply it.

## Overlap with existing work

* [Block brackets and the level bound](../../lean/Conjectures/Goldbach/FixedEvenBlockBonferroniBracketsAndLevel.lean#L182)
  and [factorial error bounds](../../lean/Conjectures/Goldbach/FixedEvenUniformBlockFactorialError.lean#L146)
  already cover the alternating subset algebra and model estimates.
  Neither is requested as a separate task.
* [Jacobsthal block bounds](../../lean/Conjectures/EmberEdisonNumberTheory/OaiJacobsthalMain/Jacobsthal/Estimates/BonferroniBlocks.lean#L220)
  give weighted brackets and a single-block remainder estimate.
  [PR #2970](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/2970)
  gives a finite lower bound with a per-box discrepancy hypothesis.
  Task 1 asks for both bounds with actual intersection errors on two
  different multi-block supports at one uniform depth.
* [Two sifting steps](../../lean/Conjectures/Goldbach/ExploreBuchstabTwoIterationExactDecomposition.lean#L3)
  and [labelled marks](../../lean/Conjectures/Goldbach/PortLabelledThreeMarkBuchstab.lean#L3)
  already give ordered divisibility expansions. Task 2 asks for the
  quotient form on both shifted endpoints, including the repeated
  factor and the resulting weighted identity below the cube cutoff.

Both statements use only Mathlib. The catalogue records an exploratory
link and leaves the dependencies of the parent unchanged.
