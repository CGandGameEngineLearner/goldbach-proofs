# Chen-prime sums with a short summand

Let a Chen prime be a prime `p` for which `p + 2` has at most two prime factors, counted with multiplicity. For an integer `X`, put `Y = ⌊X^(2/3)⌋`. The theorem `GoldbachResearch.ChenDensity.popular_band` gives constants `d, k > 0` with the following property for all sufficiently large `X`. At least `d X` integers `n` in `(4X/3, 2X]`, congruent to 4 modulo 6, each admit more than `k Y / (log X)^4` distinct primes `p` such that

- `Y/2 < p ≤ Y`,
- both `p` and `n − p` are Chen primes, and
- `p³ ≤ n²` and `n ≤ p²`.

The target window in the Lean statement is also exactly the integer interval `[X + ⌊X/3⌋ + 1, 2X]` restricted to the specified residue. Theorem `shortScale_eq_floor` identifies the integer cube root used in the code with the real-power floor above. [Dyadic definitions and geometry](DyadicDensity.lean) · [Final theorem](PublicDyadicDensity.lean)

## Where the two block counts come from

Write $z_N=\lceil N^{1/10}\rceil$, $P^-(k)=k.\mathrm{minFac}$ and $V_N=\prod_{\ell<z_N,\ \ell\text{ prime}}(1-1/\ell)^{-1}$. The normalized weight is
$$
F_N(p)=V_N\Lambda(p)\,\mathbf{1}_{N/2<p\le N}\,\mathbf{1}_{\Omega(p+2)\le2}\,\mathbf{1}_{P^-(p+2)\ge z_N}.
$$
Here $\Omega(k)$ is the length of `k.primeFactorsList`. The von Mangoldt weight also counts nonprime prime powers. [Upstream definitions](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ed11bb4a8a5568d1e87ce6e5aef6c48812c001d1/lean/Conjectures/Goldbach/ChenOppositeShifts.lean#L277)

The repository's `equation_eight_one` compares a normalized Chen weight with a model, against each of the two weights used as test functions. Apply it twice and use `model_lower_on_box`. For eligible targets outside a union of at most `16 N^(1−δ)` exceptions, the normalized self-convolution is at least `c N`. Here both summands are at the same scale `N`. [Frozen comparison and model lower bound](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ed11bb4a8a5568d1e87ce6e5aef6c48812c001d1/lean/Conjectures/Goldbach/ChenOppositeShifts.lean#L34480) · [Extraction](PublicBoxInputs.lean)

Restrict the sum to good targets between `1.73 N` and `1.75 N`. There are at least `N/800` of them eventually. Both coordinates of every contributing pair lie in `(0.72 N,N]`. Summing the lower bounds and counting each ordered pair once gives a lower bound for the square of the total weight in this interval. The resulting weight is at least a constant times `N`. The normalization is bounded by a constant times `log N`, and the normalized contribution of nonprime prime powers is at most a constant times `N^(3/4) log N`. After removing it, each remaining prime has weight at most a constant times `(log N)²`. This yields at least a constant times `N/(log N)²` primes with the needed least-factor condition. [Counting the good targets](BoxMass.lean) · [Weight and prime-power estimates](PublicBoxInputs.lean)

Use this count at `N = Y` and at `N = ⌊15X/8⌋`. The first interval lies in the short block. At the second scale its lower endpoint eventually exceeds `4X/3`. All sums still lie below `2X`, since eventually `Y ≤ X/8`. A separate implication, `popular_band_of_identity`, accepts the identity-form specialization of the published one-dimensional Chen-weight estimate. [Block estimates](BlockInputs.lean) · [Bienvenu, Shao and Teräväinen, Theorem 1.1](https://msp.org/ant/2023/17-2/ant-v17-n2-p07-s.pdf)

## From block counts to popular sums

For a target `n`, the short summand avoids the four residue classes `0, −2, n, n+2` modulo each sieve prime. The four-form upper sieve bounds the number of representations by a constant times `Y/(log Y)^4` times three arithmetic factors at `n, n+2, n+4`. Their squared product has bounded mean. The product of the two block sizes gives the first moment exactly, and Cauchy–Schwarz then gives the stated multiplicity on a positive proportion of targets. [Four-form sieve](FourResidueSieve.lean) · [Singular-factor mean](SingularFactorMean.lean) · [Representation counts](PopularSums.lean) · [Moment assembly](BlockDensity.lean)

For a translated window `(T,T+H]` and fixed `0 < ε ≤ 1`, the corresponding squared-factor sum is at most `Cε (H + (T+H+4)^ε)`. The translated popular-sums theorem applies if `(T+H+4)^ε ≤ H` and the chosen blocks have the required mass and land in that window. [Translated moments](TranslatedMoment.lean)

Desk task `793d60458a7fc2ddba447acb` asks for at most `O(X^(1−δ))` eligible targets with no such representation. The positive-proportion theorem still permits order `X` exceptions. The power saving used in the block extraction applies to an auxiliary equal-scale convolution. Controlling the lower tail of the unequal-scale convolution remains open in this argument.

## Reproduction

From the repository's `lean/` directory, with its pinned Lean 4.36.0 and Mathlib cache, build the upstream module and run the research notes in dependency order. The public module has a large dependency closure.

```sh
lake build +Conjectures.Goldbach.ChenOppositeShifts:olean
lake env sh -ec '
  out=$(mktemp -d)
  export LEAN_PATH="$out:$LEAN_PATH"
  cd ../research/notes/chen-band-density
  for name in BlockInputs BoxMass PublicBoxInputs FourResidueSieve SingularFactorMean PopularSums BlockDensity DyadicDensity TranslatedMoment PublicDyadicDensity
  do
    lean -o "$out/$name.olean" "$name.lean"
  done
'
```

The last file prints the transitive axiom list of the final theorem.
