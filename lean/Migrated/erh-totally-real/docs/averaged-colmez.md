# Averaged Colmez input and checked adapter

Source: [Yuan–Zhang, Annals 187 (2018), Theorem 1.1, pp. 534–535](https://annals.math.princeton.edu/2018/187-2/p04), DOI 10.4007/annals.2018.187.2.4. Consult together with the [2023 erratum](https://annals.math.princeton.edu/2023/198-2/p08); the erratum repairs Theorem 2.7, not the displayed Theorem 1.1 statement.

`ERHLiteratureInputs.AveragedColmez k` is a proposition supplied explicitly to conditional theorems. This repository introduces no global axiom asserting it. It states the average formula for the constructed CM hosts, for every geometric family representing all their CM types. It does not assert the full generality of the paper.

| Paper object | Formal object |
| --- | --- |
| Totally real base F | `k` with `NumberField.IsTotallyReal k` |
| CM extension E/F | `P.F` over `k`, for `P : New.Parameters k` |
| CM types Φ | `P.BottomCMType`; `P.card_bottomCMType` proves the count `2^[k:Q]` |
| h(Φ) | `M.height Φ`, defined as `New.Arakelov.faltingsHeight (M.A Φ)` |
| Finite quadratic L-function | `New.entireRayHeckeL k P.quadChar` |
| d(E/F)d(F) | `abs(discr P.F)/abs(discr k)` |

The actual `BottomCMModelFamily` contains abelian schemes over rings of integers, relative dimension, maximal-order CM action, embeddings, Lie characteristic polynomials specifying their CM types, and existence of geometric height data. It contains no freely chosen real height function. Its height is chart-independent by `BottomCMModelFamily.isFaltingsHeight_height` and `height_eq_of_isFaltingsHeight`.

The metric comparison can be read directly in `Lib/CM/Colmez/FaltingsHeight.lean`: in dimension g the dual Lie determinant has metric `pi^g * |det P|² / covol(lattice)`. In holomorphic coordinates, the top wedge with its conjugate contributes `2^g` times Euclidean volume. This is precisely the convention `(2*pi)^(-g) integral |alpha wedge conjugate alpha|`, rather than a height shifted by a constant.

The input uses an explicit derivative quotient at zero. Nonvanishing there is proved upstream (`New.Parameters.entireRayHeckeL_quadChar_at_zero_ne_zero`). `YuanZhangAnalytic` identifies the quadratic factor by its Euler product and quadratic zeta factorization. For this nonprincipal quadratic character the `entire` naming does not insert a pole-removal factor or gamma factors.

`averagedColmez_to_hAvg` specializes the formula to the existing canonical family and rewrites the CM-type count. Its other field, Galois invariance, is supplied by the already proved `ERH.bottomCMModelFamily_gal_invariant`; it is not part of the literature assumption. The adapter is a short checked proof, not a replacement height definition.

Validation: pinned upstream `1de3f476c71e21a6c31846650b0065a239cf5cf2`; targeted dependency check `20261129-164426-cb6317` checked all 1190 modules. The target has zero lint messages; some imported upstream modules emit style messages. Exact final axiom report is recorded separately when complete. A standard-axiom report for this implication does not prove its explicit Colmez hypothesis.
