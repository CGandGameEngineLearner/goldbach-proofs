import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

section

noncomputable section

namespace ExplicitBounds.AbsNormFinrankPosTheory

open NumberField

def normFinrank {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def uniqueFactorizationMonoidInProof_3 {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def explicitBounds_57 {F : Type} [Field F] (X : F) : F := 4 * X / (1 + X) ^ 2

def arithmeticAbelianHeights_7 (d : ℕ) : ℕ := 100 * (d + 1) ^ 3

def arithmeticInProof_8 (d r : ℕ) : ℕ := 100 * (arithmeticAbelianHeights_7 d + (d + 1) * r ^ 4)

end ExplicitBounds.AbsNormFinrankPosTheory
