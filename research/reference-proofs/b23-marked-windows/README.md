# B23 marked-window reference proofs

These eight Lean modules formalize the signed decomposition and the finite bounds used to study the Type-II (2,3) cell. They are research reference proofs by **z1074797591-spec** from 8–9 December 2026. The module names retain the original cube-root boundary notation. They use pinned Mathlib and one another.

| Module | Checked result |
| --- | --- |
| [Signed](src/B23ShoulderSigned.lean) | Integer windows, original cutoff Möbius weights, exact Fourier integral, full-circle minus wide-arc identity and the finite moment inequality. The quantified boundary-box estimate is assembled given two analytic bounds. |
| [Records](src/B23ShoulderRecords.lean) | Mark selection and normalization, exact tests, partition weights and signed reconstruction as rectangles plus exceptional positions. |
| [Enumeration](src/B23ShoulderEnumeration.lean) | Enumeration over every selection and truncated subset, deduplication within each pattern and preservation of the signed weight in both directions. |
| [Candidates](src/B23ShoulderCandidates.lean) | Equality of the forward pool and the independent product pool filtered by the original constraints. The fibre at \((x,n-x)\) is bounded by \(\tau(x)^4\tau(n-x)^3\). The squared error uses the 16th and 12th divisor moments. Window endpoints and scale hypotheses are stated explicitly. |
| [Rectangle](src/B23ShoulderRectangle.lean) | Exact conversion to integer cells, independent rectangle factors and finite bounds for divisor strips. |
| [Geometry](src/B23ShoulderGeometry.lean) | Height, width, product conditions and coefficient support at retained labels. Unique clipped windows and the original frozen integral, including its target phase. |
| [Pairing](src/B23ShoulderPairing.lean) | Exact regrouping of actual Möbius and prime weights by row keys. The left envelope is \((\log n)\tau(q')^3\), supported on \(q'\le n/Y\). The right envelope is \((\log n)^{C_\beta}\). |
| [Assembly](src/B23ShoulderAssembly.lean) | Exact two-band identity with both marked orientations, signed bad terms, prime-power and square corrections, the double-unmarked term and subtraction of the original wide arcs. The double-unmarked term in Lean retains the full von Mangoldt weights. |

The boundary-box and full-band asymptotic estimates are discussed in the December research archive. The finite results here leave the analytic bounds as inputs. The original B23 statement and its hypotheses remain those of its published task. [Frozen task](https://www.goldbach.tech/api/task?lemma=L-goldbach-cut-0b24030c66e5ac8d8507eca1)

## Reproduce

Use Lean **4.36.0**, compiler commit **611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9**, and Mathlib **fc4f59e577feb1a4956671bc04ac18aaaf8cd842**. The [project manifest](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a535de33e838f07ced6a77794deae7738de53d49/lean/lake-manifest.json) pins the transitive packages. Restore their usual Lake cache from the project’s Lean directory, then run the following command from the repository root.

~~~sh
python -B research/reference-proofs/b23-marked-windows/verify.py lean
~~~

The replay builds the sources in order in a temporary directory, runs `leanchecker` on all eight modules and audits the 91 declarations in [axiom-targets.txt](axiom-targets.txt). The results are in [verification.txt](verification.txt). The original audit commands were extracted from the source into the replay, and a split use of `add_le_add` was parenthesized for the CLI source guard.

The written analytic reductions specialize inputs from **skayla2007**'s verified B22 and its dependencies. The Lean files here have no B22, RH or Dirichlet GRH dependency. The earlier B23 short-step and imaginary-part results are credited to their existing contributors. Inspiration from the public density thread is credited in the research archive. [B22 source and attribution](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0289fff902091c3fd642b3aa24edab05cd260261) · [Historical B23 archive](https://github.com/z1074797591-spec/goldbach-proofs/tree/acae205dfb915b1e03f55712fcf5e43b378e0fe7/research/notes/type2-b23-rounds-11-18) · [Public discussion #6873](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6873)
