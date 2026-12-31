
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.ChevalleySteinberg
import Mathlib.Data.ZMod.Basic


/-! # Small-characteristic checks in the actual matrix groups -/

namespace LFInfra.RootTits.Regression

open scoped commutatorElement

open A2 in
/-- The A₂ string still produces a nonidentity element of SL₃(𝔽₂). -/
theorem sl3_f2 :
    ⁅x .r12 (1 : ZMod 2), x .r23 (1 : ZMod 2)⁆ = x .r13 (1 : ZMod 2) ∧
    ⁅x .r12 (1 : ZMod 2), x .r23 (1 : ZMod 2)⁆ ≠ 1 := by
  simp [simple_commutator, x_eq_one]

open C2

/-- The coefficient two vanishes, but each input in Sp₄(𝔽₂) is nonidentity. -/
theorem sp4_f2_short :
    x .sub (1 : ZMod 2) ≠ 1 ∧ x .add (1 : ZMod 2) ≠ 1 ∧
    ∀ t u : ZMod 2, ⁅x .sub t, x .add u⁆ = 1 := by
  have hz : (2 : ZMod 2) = 0 := by decide
  simp [short_commutator, x_eq_one, hz]

/-- The mixed string retains both factors even in Sp₄(𝔽₂). -/
theorem sp4_f2_mixed :
    ⁅x .sub (1 : ZMod 2), x .longTwo (1 : ZMod 2)⁆ = x .add (1 : ZMod 2) * x .longOne (1 : ZMod 2) ∧
    ⁅x .sub (1 : ZMod 2), x .longTwo (1 : ZMod 2)⁆ ≠ 1 := by
  rw [mixed_commutator, one_pow, one_mul]
  refine ⟨rfl, fun he ↦ ?_⟩
  have h := congrArg (parameter .add) he
  unfold parameter at h
  simp only [val_mul, val_one, x_val, mat, four_mul, four_one, mul_one,
    mul_zero, zero_add, add_zero] at h
  exact one_ne_zero h

/-- The same short-root commutator in Sp₄(𝔽₃) has parameter `2` and survives. -/
theorem sp4_f3_short :
    ⁅x .sub (1 : ZMod 3), x .add (1 : ZMod 3)⁆ = x .longOne (2 : ZMod 3) ∧
    ⁅x .sub (1 : ZMod 3), x .add (1 : ZMod 3)⁆ ≠ 1 := by
  rw [short_commutator, mul_one, mul_one]
  exact ⟨rfl, fun he ↦ (by decide : (2 : ZMod 3) ≠ 0) ((x_eq_one _ _).mp he)⟩

end LFInfra.RootTits.Regression
