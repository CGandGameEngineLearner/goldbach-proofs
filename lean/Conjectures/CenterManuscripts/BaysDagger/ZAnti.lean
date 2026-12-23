import Mathlib.NumberTheory.Height.Basic
import Mathlib.NumberTheory.Height.NumberField

universe bays_u bays_v
instance baysMatrixHMulPrio {l m n α : Type*} [Fintype m] [Mul α] [AddCommMonoid α] :
    HMul (Matrix l m α) (Matrix m n α) (Matrix l n α) where
  hMul M N := fun i k => (fun j => M i j) ⬝ᵥ fun j => N j k
theorem baysNormInv {α : Type*} [NormedDivisionRing α] (a : α) : ‖a⁻¹‖ = ‖a‖⁻¹ := norm_inv a
theorem baysNormSmul {α : Type*} [NormedDivisionRing α] {β : Type*} [SeminormedAddCommGroup β] [Module α β] [NormSMulClass α β] (r : α) (x : β) : ‖r • x‖ = ‖r‖ * ‖x‖ := norm_smul r x
theorem baysFunext {α : Sort bays_u} {β : α → Sort bays_v} {f g : (a : α) → β a} (h : ∀ a, f a = g a) : f = g := funext h

namespace Height
open AdmissibleAbsValues Function Real
theorem baysHasFiniteMulSupport_iSup {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| ne_iff.mp hx
  suffices (fun v : nonarchAbsVal ↦ ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert! this with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty ι := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  fun_prop (disch := grind)
end Height
