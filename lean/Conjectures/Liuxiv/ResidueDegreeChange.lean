import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Analysis.Real.Sqrt

/-! Change of residue degree under extension of the constant field.
The two towers use the same algebra structure on the top field over the base.
-/

namespace Liuxiv.ResidueDegreeChange

open Module

variable (k K V W : Type*) [Field k] [Field K] [Field V] [Field W]
  [Algebra k K] [Algebra k V] [Algebra k W] [Algebra K W] [Algebra V W]
  [IsScalarTower k K W] [IsScalarTower k V W]

theorem degree_mul :
    finrank k K * finrank K W = finrank k V * finrank V W :=
  (Module.finrank_mul_finrank k K W).trans (Module.finrank_mul_finrank k V W).symm

theorem degree_dvd : finrank k K ∣ finrank k V * finrank V W :=
  ⟨finrank K W, (degree_mul k K V W).symm⟩

theorem degree_div [Finite K] : finrank K W = finrank k V * finrank V W / finrank k K := by
  rw [← degree_mul k K V W, Nat.mul_div_cancel_left _ (Module.finrank_pos (R := k) (M := K))]

theorem card_extension [Finite K] : Nat.card K = Nat.card k ^ finrank k K :=
  Module.natCard_eq_pow_finrank (K := k) (V := K)

theorem card_towers [Finite W] :
    Nat.card K ^ finrank K W = Nat.card V ^ finrank V W := by
  rw [← card_extension K W, ← card_extension V W]

theorem sqrt_extension [Finite K] :
    Real.sqrt (Nat.card K : ℝ) = Real.sqrt (Nat.card k : ℝ) ^ finrank k K := by
  rw [card_extension k K, Nat.cast_pow]
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  symm
  rw [sq]
  rw [← mul_pow, Real.mul_self_sqrt (by positivity)]

theorem sqrt_towers [Finite K] :
    Real.sqrt (Nat.card K : ℝ) ^ finrank K W =
      Real.sqrt (Nat.card k : ℝ) ^ (finrank k V * finrank V W) := by
  rw [sqrt_extension k K, ← pow_mul, degree_mul k K V W]

end Liuxiv.ResidueDegreeChange
