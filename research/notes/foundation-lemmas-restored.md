# Restoring foundation lemmas whose sources are missing

The research catalogue marks seventeen `foundation` lemmas of the Goldbach program as proved,
but none of them has a source file in the current tree. Their registered paths point at the
retired `lean/PEqualNP/Outside/` namespace, which was removed when the catalogue dropped the
legacy namespace, and no generated task under `lean/Conjectures/Cuts/` carries their statements
either. As a result the repository currently asserts these claims without a checkable proof.

This note restores the nine elementary ones. Each theorem in `FoundationLemmasRestored.lean`
restates the frozen statement from `research/gaps.json` verbatim and proves it from `Mathlib`
alone, so the claim again has a machine-checked proof in-tree:

| id | content |
| --- | --- |
| `L-goldbach-euler-loss-unit-disc` | `1 - z ≠ 0` on the open unit disc |
| `L-goldbach-arc-error-budget` | an absolute error plus a minor-arc budget leaves a positive total |
| `L-goldbach-cyclic-alias-free` | `a + b ≡ n (mod 2n+1)` with `a, b ≤ n` only when `a + b = n` |
| `L-goldbach-euler-loss-inv-loss` | `‖(1-z)⁻¹ - 1‖ ≤ r/(1-r)` on `‖z‖ ≤ r < 1` |
| `L-goldbach-phase-add` | `x ↦ exp (2π i x)` is additive-to-multiplicative |
| `L-goldbach-euler-telescope` | `∏_{j<m} (1 - 1/(j+2)²) = (m+2)/(2(m+1))` |
| `L-goldbach-euler-subproduct` | every subproduct of that telescope is `≥ 1/2` |
| `L-goldbach-exception-ltwo-split` | the `ℓ²` splitting inequality for `e + h` |
| `L-goldbach-exception-zero-weight` | a target is never `p + q` iff its log-weighted convolution vanishes |

Two remarks on the proofs. The telescoping product is a straightforward induction; the
subproduct bound needs the observation that every factor lies in `(0, 1]`, which is why the file
carries a local `prod_le_one_of_bounds` (the library version requires `MulLeftMono`, which `ℝ`
does not satisfy). For the zero-weight equivalence, `p + q = n` with both factors prime is the
only way a term of the convolution is non-zero, because `Real.log` is strictly positive on
integers bigger than one.

## What is still missing

Eight of the seventeen are listed in `research/gaps.json` but not restored here:

* `L-goldbach-character-orthogonal` and the five certificates `L-goldbach-cert-{18,49,64,121,125}`,
  which are evaluations of Ramanujan sums `∑_{b coprime q} exp (2π i a b / q) = μ(q)` at five
  non-squarefree `q`; a formal proof needs the unit-group decomposition of `(ℤ/q)ˣ` and a
  geometric-sum collapse along the fibres of the reduction map.
* `L-goldbach-harmonic-integral` and `L-goldbach-phase-variation`, which quantify the oscillation
  of the same additive character over `[0,1]` and over a discrete ladder.

They are recorded in the catalogue as proved already, so restoring them is bookkeeping rather
than new mathematics, but it closes the same gap: after this note the repository no longer
asserts nine of those claims without a proof.

[Catalogue](../gaps.json) · [Fourier route](../problems/goldbach/routes/fourier/route.json) · [Lean proof](./FoundationLemmasRestored.lean)
