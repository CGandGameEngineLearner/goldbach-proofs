# The rank of the binary relation lattice on an initial segment of the odd primes

Let $A_m$ consist of the odd primes in $[3,m]$. For $a,b,c,d\in A_m$ with $a+b=c+d$, form the row $e_a+e_b-e_c-e_d$ in $\mathbb Z^{\mathbb N}$. Write $L_m$ for the integer span of these rows. The desk asks whether $\operatorname{rank}_{\mathbb Z} L_m=|A_m|-2$ for **every** $m\ge5$. The frozen statement has SHA-256 `8a8dd973565fc5ef8124ca98cde2a9ddfc8ffd2cb22fe1187a6681bdb924cd3e`. [Rank task](https://www.goldbach.tech/api/task?lemma=L-goldbach-r20-ring-relation-lattice-rank)

| Range | Result | Lean declaration |
| --- | --- | --- |
| Every $m\ge5$ | The rank assertion is equivalent to the existence, for each prime $p\ge7$, of odd primes $a,b,c<p$ with $p+a=b+c$. | `R20Prefix.frozen_rank_iff_descent` |
| Every $5\le m\le10^6$ | The rank is $|A_m|-2$. All prime and difference certificates run in the kernel. | `R20Prefix.rank_through_million` |
| Every $5\le m\le4\cdot10^{18}$ | The same rank follows from the published consecutive-prime gap bound 1476. This numerical input appears as a hypothesis in Lean. | `R20Prefix.rank_through_four_e18_of_reported_gap` |
| Every sufficiently large $m$ | The rank is $|A_m|-2$. Moreover, $L_m$ consists of all integer vectors supported on $A_m$ with zero total coefficient and first moment. | `R20Global.eventual_frozen_rank`, `R20Global.eventual_neutral_iff` |

Michael Nelson's *Additive Relations and Betti Growth in Goldbach Rings*, §6.2, already proves eventual integral stabilization for the variable cutoff and reports an anchor-three computation through 20,000,000. Its Lemma 6.4 cites Kátai and Phong's earlier eventual descent theorem. In their 2015 paper, **Conjecture 2** asks for the three-smaller-primes relation for every prime $p\ge7$. This note formalizes stabilization in the desk's exact lattice, identifies its all-cutoffs assertion with that conjecture, and supplies a separate kernel certificate through one million and a prime-gap transfer through $4\cdot10^{18}$. [Nelson, §6.2, Lemma 6.4, Theorem 6.5 and Corollary 6.10](https://arxiv.org/pdf/2611.14580v2#page=36) · [Kátai and Phong, p. 469, Conjecture 2 and Theorem 3](https://publi.math.unideb.hu/paper/1947/download/#page=5)

The large-cutoff theorem gives an existential starting point. Its proof supplies no numerical upper bound on that point, so the finite and eventual results leave the all-cutoffs question open.

## Why downward relations characterize the rank

Every row has zero total coefficient and first moment. On $L_m$ with $m\ge5$, forgetting the coordinates at 3 and 5 is injective. Indeed, if a vector is supported only there, the two moments give $x+y=3x+5y=0$. The rank is therefore at most $|A_m|-2$.

When a new prime $p\ge7$ enters the prefix, any row that uses $p$ on both sides vanishes. A pair $p+p$ can only be matched by $p+p$. Hence if there is no $p+a=b+c$ with the other three primes strictly smaller, the lattice equals its predecessor even though its predicted rank has increased. This proves necessity using only the upper bound at the preceding cutoff.

For sufficiency define $u_p=e_p-e_3-((p-3)/2)(e_5-e_3)$ for odd primes. A downward relation gives $u_p=(e_p+e_a-e_b-e_c)-u_a+u_b+u_c$. Induction in a fixed prefix puts every $u_p$ in $L_m$. Their restrictions give the coordinate basis on $A_m\setminus\{3,5\}$, so the restriction is an isomorphism of abelian groups. Matching these coordinates in any supported vector with both moments zero gives the integral description in the table. The stronger anchor-three task fixes $a=3$ and thus implies all the required descents. [Anchor-three task](https://www.goldbach.tech/api/task?lemma=L-goldbach-anchor-three-split)

## Smaller primes for large targets

For an odd target $p$, try odd primes $a\le p/3$. If $p+a$ has a central representation $b+c$ with both primes between $(p+a)/3$ and $2(p+a)/3$, then $b,c<p$. Distinct shifts give distinct targets in $[p,2p)$. The project's dyadic estimate bounds failed shifts by $Cp/(\log p)^{21}$. Combined with the prime number theorem, this gives at least $p/(8\log p)$ successful shifts for every sufficiently large odd $p$. A diagonal representation would require the prime $(p+a)/2$ in $(p/2,2p/3]$. Removing all such shifts leaves at least $p/(12\log p)$ with $a<b<c<p$. The dyadic bound uses lifesize1's quantitative estimates from the project's `BulkDensityOne` theorem. [Quantitative estimate](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ecd5dab7f130236ec64539f995904d073b3db7cf) · [Dyadic covering](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/77b3989e78b0895a57cc221a62794e81d72c7dae)

This proves downward relations on a tail. To control the finitely many earlier affine deviations inside a sufficiently large $L_m$, take $L=\bigcup_m L_m$, the integer span of the unrestricted binary rows. The coordinate classes in $\mathbb Z^{\mathbb N}/L$ satisfy all the binary relations. The project's all-odd-primes interpolation theorem therefore puts each $u_p$ in $L$. For a *fixed* finite prefix, a maximum over the individual certificate cutoffs captures all those deviations in one $L_m$. Apply this to the finite exceptions to downward descent and continue by induction. The collective cutoff can exceed the largest prime in the exceptional prefix. [Global interpolation](../../../lean/Conjectures/Goldbach/R20RingAffineAllOddPrimes.lean) · [Underlying proof and attributions](../../../lean/Conjectures/Goldbach/OddPrimeInterpolation.lean)

## Finite maps and the number of possible failures

For $m\ge5$, test maps $g:A_m\to H$ into any abelian group that respect every equal pair sum inside $A_m$. `R20Local.interpolates_iff` proves that every such $g$ is affine through $g(3)$ and $g(5)$ exactly when all the vectors $u_p$ for $p\in A_m$ lie in $L_m$. The reverse implication uses the quotient by the **finite** lattice. Thus local interpolation holds on every sufficiently large prefix, and requiring it on *every* prefix is equivalent to the frozen all-cutoffs rank assertion. `R20Prefix.all_ranks_iff_kataiPhong` also retains the 2015 conjecture's allowance for the prime 2. Parity and the strict inequalities eliminate that possibility.

Write $F_X$ for the primes $7\le p\le X$ without downward descent. For each $p\in F_X$ and odd prime $q<p$, the positive even difference $p-q$ has not occurred at any earlier prime endpoint. Otherwise the two pairs producing the same difference would give downward descent at $p$. Hence all the half-differences so obtained are distinct positive integers at most $\lfloor(X-3)/2\rfloor$. This gives an elementary bound at each cutoff, including those below the unknown asymptotic threshold,

$$
\sum_{p\in F_X}(\pi(p)-2)\le\left\lfloor\frac{X-3}{2}\right\rfloor.
$$

For $Y\ge3$, at most $\lfloor (Y-2)/(\pi(Y)-1)\rfloor$ primes of $(Y,2Y]$ can fail. Both floor bounds and the difference injection are kernel-checked in `R20PrimePrefixConsequences.lean`.

## Finite certificates

A direct base check supplies downward relations for all odd $7\le p\le83$. Every even difference $0\le d\le2048$ admits an odd prime $a\le79$ with $a+d$ prime. Once an odd target $p$ is above a certified prime $q>79$ with $p-q\le2048$, use $p+a=q+(a+p-q)$, with both terms on the right smaller than $p$. A list of 491 prime anchors covers every odd target through one million. The rank formula then holds at prime and composite cutoffs throughout this range.

For a larger prime $p$, one can instead choose its immediate predecessor $q$. Oliveira e Silva, Herzog and Pardi report all record prime gaps with left endpoint at most $4\cdot10^{18}$. The final record is 1476, following 1,425,172,824,437,699,411. Their table supplies the hypothesis for every right endpoint $p\le4\cdot10^{18}$. The small difference certificate covers 1476. The Lean theorem leaves the published computation explicit. [Math. Comp. 83 (2014), §2.2, Table 8, p. 2050](https://www.ams.org/mcom/2014-83-288/S0025-5718-2013-02787-1/S0025-5718-2013-02787-1.pdf#page=18)

## Replay

The proof uses the repository's Lean 4.36.0 and Mathlib `fc4f59e5`. From `lean/`, build the project inputs, then compile the reference files in order.

```sh
lake build +Conjectures.Goldbach.CentralGoldbachDyadic +Conjectures.Goldbach.R20RingAffineAllOddPrimes
proof_objects=$(mktemp -d)
lake env sh -eu -c '
  out=$1
  refs=../research/reference-proofs/r20-prime-prefix
  export LEAN_PATH="$out:$LEAN_PATH"
  for name in R20PrimePrefixRank R20PrimePrefixFinite R20PrimePrefixConsequences
  do
    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false --root="$refs" \
      -o "$out/$name.olean" "$refs/$name.lean"
  done
' sh "$proof_objects"
```
