
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.WhittakerBessel.RamifiedGauss
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The primitive mod-four example, including both hypotheses of Parseval's corollary. -/


noncomputable section
namespace LFInfra.WhittakerBessel.ModFour
open Complex

def ψ : AddChar (ZMod 4) ℂ :=
  AddChar.zmodChar 4 (ζ := I) (by rw [show 4 = 2 * 2 from rfl, pow_mul, I_sq, neg_one_sq])

def χ : (ZMod 4)ˣ →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp ZMod.χ₄.toUnitHom

theorem chi_three : (χ (-1) : ℂ) = -1 := by
  change (ZMod.χ₄ (-1) : ℂ) = -1
  rw [show ZMod.χ₄ (-1) = -1 from rfl, Int.cast_neg, Int.cast_one]

theorem primitive_add : ψ.IsPrimitive := by
  apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
  intro x h
  rw [ψ, AddChar.zmodChar_apply] at h
  have cases4 : ∀ a : ZMod 4, a = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by decide
  rcases cases4 x with e | e | e | e
  · exact e
  · rw [e, pow_one] at h
    simpa using congrArg Complex.im h
  · rw [e, I_sq] at h
    norm_num at h
  · rw [e, pow_succ, I_sq] at h
    simpa using congrArg Complex.im h

theorem primitive_mul : ConductorPrimitive χ := by
  intro b hb
  have fixed : ∀ a : ZMod 4, ¬ IsUnit a → (-1 : ZMod 4) * a = a := by decide
  refine ⟨-1, fixed b hb, fun h => ?_⟩
  have t := chi_three
  rw [h, Units.val_one] at t
  norm_num at t

theorem gauss_one : gauss χ ψ 1 = 2 * I := by
  have units4 : (Finset.univ : Finset (ZMod 4)ˣ) = {1, -1} := by decide
  unfold gauss
  rw [units4, Finset.sum_pair (by decide), map_one, Units.val_one, Units.val_one,
    chi_three, Units.val_neg, Units.val_one, one_mul, one_mul, one_mul, ψ,
    AddChar.zmodChar_apply, AddChar.zmodChar_apply, show (1 : ZMod 4).val = 1 from rfl,
    show (-1 : ZMod 4).val = 3 from rfl, pow_one, pow_succ, I_sq]
  ring

theorem values :
    gauss χ ψ 0 = 0 ∧ gauss χ ψ 1 = 2 * I ∧ gauss χ ψ 2 = 0 ∧ gauss χ ψ 3 = -2 * I := by
  refine ⟨gauss_nonunit χ ψ primitive_mul (by decide), gauss_one,
    gauss_nonunit χ ψ primitive_mul (by decide), ?_⟩
  rw [show (3 : ZMod 4) = ((-1 : (ZMod 4)ˣ) : ZMod 4) from rfl,
    gauss_unit, chi_three, gauss_one, inv_neg, inv_one]
  ring

theorem norm_sq : ‖gauss χ ψ 1‖ ^ 2 = 4 ∧ (4 : ℝ) = Fintype.card (ZMod 4) := by
  rw [gauss_norm_sq χ ψ primitive_mul primitive_add, ZMod.card]
  norm_num

theorem nilpotent : (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ^ 2 = 0 := by decide

end LFInfra.WhittakerBessel.ModFour
