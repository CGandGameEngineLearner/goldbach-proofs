import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Matveev/ZeroStatement.lean in lean-matveev-theorem v0.2.0
by Javier Cobos del Álamo and the lean-matveev-theorem contributors.
https://github.com/jcobosmeta/lean-matveev-theorem
Headers and namespaces localized for the finite-place proof.
-/

/-!
# Definitions for the zero estimate

The exponent box and the values `zeroVal` in the statement of [M] Proposition 19.2
(`Matveev/Cited/MatveevProp192.lean`).
-/


open Finset

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Matveev

/-- The exponent box `k_i ≤ L'_i`, `i ∈ {0} ∪ ι` (`none` is the index `0`). -/
noncomputable def expBox {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Option ι → ℕ) :
    Finset (Option ι → ℕ) :=
  Fintype.piFinset fun i ↦ range (L i + 1)

/-- The value `∂₀^{μ₀}∏_{j≠j₀}∂_j^{μ_j} P(x, ϑ₁^x, …, ϑₙ^x)` for
`P = Σ_{k ∈ box} c_k Y₀^{k₀}∏_j Y_j^{k_j}` (see the module docstring). -/
noncomputable def zeroVal {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℤ) (j₀ : ι)
    (ϑ : ι → ℂ) (L : Option ι → ℕ) (c : (Option ι → ℕ) → ℂ) (μ₀ : ℕ) (μ : ι → ℕ) (x : ℕ) : ℂ :=
  ∑ k ∈ expBox L, c k * ((k none).descFactorial μ₀ : ℂ) * (x : ℂ) ^ (k none - μ₀) *
    (∏ j ∈ univ.erase j₀, (((b j₀ * k (some j) - b j * k (some j₀) : ℤ)) : ℂ) ^ μ j) *
    ∏ j, ϑ j ^ (x * k (some j))

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Matveev
