import Mathlib

namespace GV.Grid

open Finset

lemma weights {P : Type} [LinearOrder P] (S : Finset P) :
    ∃ w : (↥S → ℝ) → Finset P → ℝ,
      (∀ U, Continuous fun a => w a U) ∧
      (∀ a U, 0 ≤ w a U) ∧
      (∀ a, (∑ U ∈ S.powerset, w a U) = 1) ∧
      (∀ a, ∀ U ∈ S.powerset, 0 < w a U → ∀ i : ↥S,
         (i.val ∈ U → 0 < a i) ∧ (a i = 1 → i.val ∈ U)) := by
  let p (a : ↥S → ℝ) (x : P) := if hx : x ∈ S then min 1 (max 0 (a ⟨x,hx⟩)) else 0
  have hp (x : P) : Continuous fun a => p a x := by
    by_cases hx : x ∈ S
    · simp only [p, dite_eq_left hx]
      exact continuous_const.min (continuous_const.max (continuous_apply _))
    · simp only [p, dite_eq_right hx]
      exact continuous_const
  have hp₀ (a : ↥S → ℝ) (x : P) : 0 ≤ p a x := by
    unfold p
    split
    · exact le_min zero_le_one (le_max_left _ _)
    · exact le_rfl
  have hp₁ (a : ↥S → ℝ) (x : P) : p a x ≤ 1 := by
    unfold p
    split
    · exact min_le_left _ _
    · exact zero_le_one
  let w (a : ↥S → ℝ) (U : Finset P) :=
    (∏ x ∈ U, p a x) * ∏ x ∈ S \ U, (1 - p a x)
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro U
    exact (continuous_finsetProd _ fun i _ => hp i).mul
      (continuous_finsetProd _ fun i _ => continuous_const.sub (hp i))
  · intro a U
    exact mul_nonneg (prod_nonneg fun i _ => hp₀ a i)
      (prod_nonneg fun i _ => sub_nonneg.mpr (hp₁ a i))
  · intro a
    simpa [w] using (prod_add (p a) (fun x => 1 - p a x) S).symm
  · intro a U _ hw i
    constructor
    · intro hi
      by_contra! hn
      have hzero : (∏ x ∈ U, p a x) = 0 := prod_eq_zero hi
        (by simp [p, i.property, max_eq_left hn])
      exact hw.ne' (by simp [w, hzero])
    · intro hi
      by_contra hn
      have hzero : (∏ x ∈ S \ U, (1 - p a x)) = 0 :=
        prod_eq_zero (mem_sdiff.mpr ⟨i.property, hn⟩) (by simp [p, i.property, hi])
      exact hw.ne' (by simp [w, hzero])

end GV.Grid
