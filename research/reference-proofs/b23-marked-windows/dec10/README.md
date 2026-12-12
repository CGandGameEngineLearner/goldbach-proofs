# B23 rectangle and short-step follow-up

The December 10 supplement by **z1074797591-spec** preserves the original B23 target and weights. It follows the eight finite reference modules in the parent directory.

| Source | Contents |
| --- | --- |
| [B23ShoulderRowEstimate.lean](B23ShoulderRowEstimate.lean) | Equality with the Chowla row at the actual integer endpoints, the supported left coefficient's squared norm bound and the rectangle estimate after combining the major and minor row bounds. The interface displays the exact major-arc proposition. |
| [B23ShoulderVerifiedRectangle.lean](B23ShoulderVerifiedRectangle.lean) | Specializes the interface to the trusted major-arc proof. The resulting bound is uniform over retained labels, the two orientations and the original sharp windows, for each prescribed logarithmic saving. |
| [B23ShoulderStepIntersection.lean](B23ShoulderStepIntersection.lean) | Exact signed prefix split, the moving cutoff identity and the automatic short-step slice on an arbitrary pair pool, including the double-unmarked pool. |

The row proof groups the original signed Möbius and von Mangoldt weights. For $L=\log n$, the left squared norm is bounded by $K(n/Y)L^J$, using $q'\le n/Y$ and the sixth divisor moment. The Chowla row has squared norm at most $CnY/L^A$. Cauchy–Schwarz cancels $Y$, and choosing $A\ge J+2G$ gives the bound $O(nL^{-G})$. This is a single retained rectangle bound. Aggregation over the band, the asymptotic bad-position count and cancellation of the remaining double-unmarked sum are separate mathematical steps.

## Provenance and replay

The combined row estimates, determinant bump and divisor-moment proof fragments are adapted from **skayla2007**'s B22 proof under Apache-2.0. The source of the minor-arc theorem is **MapMaths**, the major-arc theorem is **dhw1225**, and the divisor-moment inputs come from **AnxietyYoungPoet**'s BinaryShiftShortMixedEnergy module. The pinned project source is `514ecf2557638022a33f8ef29b17a1bab192cbc2`. [B22](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0289fff902091c3fd642b3aa24edab05cd260261) · [Minor-arc source](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/e7398f631e3440b9b65ff5e34863dccc2694bc5b) · [Major-arc source](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/a7ef5653275dfeb122dde79163b8c70e9df9d466) · [BinaryShift source](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/7f4e10996b3b10cd847c1c52b84bdf506a6628b4)

Replay uses Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, the parent reference modules and the pinned trusted community modules. Use an isolated Lean search path containing the parent outputs, the project's locked dependencies and the real production `Main`. From a temporary directory with these three sources, run the following commands.

~~~sh
lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 -o B23ShoulderStepIntersection.olean B23ShoulderStepIntersection.lean
lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 -o B23ShoulderRowEstimate.olean B23ShoulderRowEstimate.lean
lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 -o B23ShoulderVerifiedRectangle.olean B23ShoulderVerifiedRectangle.lean
leanchecker B23ShoulderStepIntersection
leanchecker B23ShoulderRowEstimate
leanchecker B23ShoulderVerifiedRectangle
~~~

The verification record includes the exact source hashes and axiom output. The production dependency is supplied through the project package. The B23 specialization introduces no explicit RH or Dirichlet GRH hypothesis. [Official dependency release](https://github.com/CGandGameEngineLearner/goldbach-proofs/releases/tag/dep-lib-v1.3)
