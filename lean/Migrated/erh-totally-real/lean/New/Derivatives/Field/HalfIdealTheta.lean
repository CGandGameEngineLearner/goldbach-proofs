import New.Derivatives.Field.HalfIdeal

/-!
# Theta functions for the half-ideal lattice

The consumers of the dictionary lattice take it as the first argument of `New.IsThetaFunction`,
usually scaled: `IsThetaFunction (c • idealLattice (P.E s) n) F`. By
`New.Parameters.idealLattice_eq_halfIdealLattice` this is periodicity along the scaled half-ideal
lattice `c • (I⁻¹) ^ n`, `I = P.halfIdealDenom s`:

* `isThetaFunction_idealLattice_iff`, `isThetaFunction_smul_idealLattice_iff`: the two forms of the
  hypothesis are equivalent;
* `mem_smul_halfIdealLattice_iff`: the scaled lattice `c • (I⁻¹) ^ n` in coordinates, `c ≠ 0`.
-/

noncomputable section

section HalfIdealTheta

open Ideal NumberField RingOfIntegers IsDedekindDomain.HeightOneSpectrum

open scoped Pointwise nonZeroDivisors

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable {P : Parameters k} {s : ℕ} {n : Type}

/-- A function is a theta function for the dictionary lattice `idealLattice E_s n` if and only if
it is a theta function for the half-ideal lattice `(I⁻¹) ^ n`, `I = P.halfIdealDenom s`. -/
theorem isThetaFunction_idealLattice_iff [Fintype n] (F : (InfinitePlace (P.E s) × n → ℂ) → ℂ) :
    IsThetaFunction (idealLattice (P.E s) n) F ↔ IsThetaFunction (P.halfIdealLattice s n) F := by
  rw [idealLattice_eq_halfIdealLattice]

/-- The scaled form used by the consumers: a function is a theta function for
`c • idealLattice E_s n` if and only if it is a theta function for `c • (I⁻¹) ^ n`, the scaled
half-ideal lattice, `I = P.halfIdealDenom s`. -/
theorem isThetaFunction_smul_idealLattice_iff [Fintype n] (c : P.E s)
    (F : (InfinitePlace (P.E s) × n → ℂ) → ℂ) :
    IsThetaFunction (c • idealLattice (P.E s) n) F ↔
      IsThetaFunction (c • P.halfIdealLattice s n) F := by
  rw [idealLattice_eq_halfIdealLattice]

/-- The scaled half-ideal lattice in coordinates: for `c ≠ 0`, a vector `γ` lies in
`c • (I⁻¹) ^ n` if and only if every `c⁻¹ * γ i` lies in the fractional ideal `I⁻¹`,
`I = P.halfIdealDenom s`. -/
theorem mem_smul_halfIdealLattice_iff {c : P.E s} (hc : c ≠ 0) (γ : n → P.E s) :
    γ ∈ c • P.halfIdealLattice s n ↔
      ∀ i, c⁻¹ * γ i ∈ ((P.halfIdealDenom s : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹ := by
  rw [AddSubgroup.mem_pointwise_smul_iff_inv_smul_mem₀ hc, mem_halfIdealLattice]
  rfl

end New.Parameters

end HalfIdealTheta
