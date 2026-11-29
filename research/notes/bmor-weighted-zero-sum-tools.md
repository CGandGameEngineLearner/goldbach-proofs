# BMOR weighted zero-sum tools

This reference proof supplies explicit bounds for the finite zero contributions needed in the BMOR tail investigation associated with `L-goldbach-fixed-ap-bmor-psi` and PR #3783.

## Delivered statements

`research/reference-proofs/BmorWeightedZeroSumTools.lean` depends on Mathlib and the accepted community module `Conjectures.Goldbach.GmDirichletZeroCount`.

- `zero_reciprocal_le_of_count_from_two` bounds a weighted reciprocal-zero sum using cumulative counts valid from height 2. Zeros below height 2, including real zeros, retain their multiplicities and are charged separately using their critical-line norm lower bound.
- `primitive_zero_count_upper` applies the accepted zero-count theorem to any supplied finite family of actual critical-strip zeros. Its scale is q/(2πe), with constants A=1/π, B=0.35 and C=6.5+0.35 log(2πe).
- `primitive_zero_reciprocal_le` specializes the reciprocal estimate to analytic multiplicities of actual Dirichlet L-function zeros, under the explicitly stated critical-line hypothesis.
- `primitive_smoothed_zero_norm_le` bounds the corresponding finite zero sum for the linear averaging kernel `((x+h)^(s+1)-x^(s+1))/(h*s*(s+1))`, splitting at height T. It requires T≥2, qT/(2πe)≥1, a finite family bounded by b≥T, x>0 and h>0. It includes conductor one.

The file also retains the finite Abel-summation and high-ordinate inverse-square estimates used by these theorems.

## Scope and remaining work

The counting corollary is unconditional. The reciprocal and kernel estimates state the critical-line input explicitly. The linear kernel differs from the logarithmic triangular kernel in `GmSmoothedExplicitFormula`. Adapting the zero-sum estimate to that kernel, controlling the principal character and imprimitive-character corrections, removing smoothing, and proving the complete scalar budget for every x≥3×10^12 remain open in this investigation. The original BMOR statement also requires the range beginning at 8×10^9.

This contribution is reference research code for review and reuse. It adds no task and changes no catalogue or frozen statement. Formal desk acceptance and registration as a verified community module require the repository's separate verification process.

## Verification

Pinned toolchain Lean 4.36.0, compiler commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

The standalone file was replayed locally against the pinned Mathlib cache and the compiled accepted `GmDirichletZeroCount` module. Its four printed theorem dependencies are `propext`, `Classical.choice` and `Quot.sound`. The source contains no proof placeholders or added axioms.

After making the accepted zero-count module available in the Lean project, replay from `lean/` with

```sh
lake env lean ../research/reference-proofs/BmorWeightedZeroSumTools.lean
```

## Provenance

The community Dirichlet zero count is by @lokinko, accepted source commit ac665117273a759cee232ae3969b22e2bf1764ea. This contribution reuses that theorem and supplies the height-two, scale-preserving weighted-sum bridge.

The linear kernel and its two pointwise norm bounds are adapted from the accepted `PEqualNP.Outside.L_goldbach_grh_progression_error` proof, whose current catalogue successor is `Conjectures.Goldbach.GrhProgressionError`. They are included under the repository's Apache-2.0 license and given a local namespace so that the rest of the reference file has no dependency on that module or on GRH proof sources.

The weighted Abel estimates and bridge were developed in the Marscarponetomako workspace using Codex. MiniMax subsequently repaired the height-two and scale-rewrite compilation issues. The final standalone packaging and replay used GPT-6.1-Sol through Codex. Existing community zero counting is credited separately above.

Related discussions

- https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/3817
- https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5676
- https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/3783
