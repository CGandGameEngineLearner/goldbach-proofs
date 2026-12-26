import Mathlib

namespace RankDescent

open scoped RealInnerProductSpace
open Finset Module Submodule

/-- The Gram determinant of three unit vectors in a plane vanishes. -/
private theorem plane_gram {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Submodule ℝ E} (hd : finrank ℝ P ≤ 2)
    {x y z : E} (hxp : x ∈ P) (hyp : y ∈ P) (hzp : z ∈ P)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    ⟪y, z⟫ ^ 2 = 1 - ⟪x, y⟫ ^ 2 - ⟪x, z⟫ ^ 2 + 2 * ⟪x, y⟫ * ⟪x, z⟫ * ⟪y, z⟫ := by
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hyy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have hzz : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz, one_pow]
  by_cases hm : y ∈ ℝ ∙ x
  · obtain ⟨t, rfl⟩ := mem_span_singleton.mp hm
    simp only [real_inner_smul_left, real_inner_smul_right, hxx] at hyy ⊢
    linear_combination (1 - ⟪x, z⟫ ^ 2) * hyy
  · have hlt : ℝ ∙ x < span ℝ ({x, y} : Set E) := by
      refine lt_of_le_not_ge ((span_singleton_le_iff_mem _ _).2 (subset_span (by simp))) ?_
      exact fun h => hm (h (subset_span (by simp)))
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
    have hr := Submodule.finrank_lt_finrank_of_lt hlt
    rw [finrank_span_singleton hx0] at hr
    have hfull : span ℝ ({x, y} : Set E) = P :=
      Submodule.eq_of_le_of_finrank_le (span_le.mpr (Set.pair_subset_iff.mpr ⟨hxp, hyp⟩))
        (hd.trans hr)
    rw [← hfull] at hzp
    obtain ⟨a, b, rfl⟩ := mem_span_pair.mp hzp
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x y, hxx, hyy] at hzz ⊢
    linear_combination (1 - ⟪x, y⟫ ^ 2) * hzz

private theorem plane_scalar (h S A : ℝ) (ha : h ≤ A) :
    h ^ 2 + S ^ 2 - (max (S - h) 0) ^ 2 / 2 ≤ A ^ 2 + (S + h - A) ^ 2 := by
  rcases le_total (S - h) 0 with hs | hs
  · rw [max_eq_right hs]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (neg_nonneg.mpr hs), sq_nonneg (A - h)]
  · rw [max_eq_left hs]
    nlinarith [sq_nonneg (2 * A - S - h)]

/-- Weighted frame energy in dimension at most two, retaining the contribution
of the distinguished vector when it carries more than half the total mass. -/
theorem plane_energy {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Finset ι) (u : ι → E) (w : ι → ℕ)
    (hu : ∀ i ∈ L, ‖u i‖ = 1)
    (hd : Module.finrank ℝ (Submodule.span ℝ (u '' (L : Set ι))) ≤ 2)
    (i : ι) (hi : i ∈ L) :
    let h : ℝ := w i
    let S : ℝ := (∑ j ∈ L, (w j : ℝ)) - h
    h ^ 2 + S ^ 2 - (max (S - h) 0) ^ 2 / 2 ≤
      ∑ a ∈ L, ∑ b ∈ L, ((w a : ℝ) * (w b : ℝ)) * ⟪u a, u b⟫ ^ 2 := by
  intro h S
  let p := fun a => ⟪u i, u a⟫
  let A := fun a => (w a : ℝ) * p a ^ 2
  let B := fun a => (w a : ℝ) * (1 - p a ^ 2)
  let R := fun a => ((w a : ℝ) * p a) • (u a - p a • u i)
  have hxx : ⟪u i, u i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu i hi, one_pow]
  have hmem : ∀ a ∈ L, u a ∈ span ℝ (u '' (L : Set ι)) :=
    fun a ha => subset_span ⟨a, ha, rfl⟩
  -- The mixed term is a squared norm, including in the collinear case.
  have he : (∑ a ∈ L, ∑ b ∈ L, ((w a : ℝ) * (w b : ℝ)) * ⟪u a, u b⟫ ^ 2) =
      (∑ a ∈ L, A a) ^ 2 + (∑ a ∈ L, B a) ^ 2 +
        2 * ⟪∑ a ∈ L, R a, ∑ a ∈ L, R a⟫ := by
    rw [sq (∑ a ∈ L, A a), sq (∑ a ∈ L, B a), sum_mul_sum, sum_mul_sum, sum_inner]
    simp only [inner_sum, Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    have hg := plane_gram hd (hmem i hi) (hmem a ha) (hmem b hb)
      (hu i hi) (hu a ha) (hu b hb)
    simp only [A, B, R, p, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right, real_inner_comm (u i) (u a), hxx]
    linear_combination ((w a : ℝ) * (w b : ℝ)) * hg
  have hmass : h ≤ ∑ a ∈ L, A a := by
    have hiA : A i = h := by simp only [A, p, h, hxx, one_pow, mul_one]
    rw [← hiA]
    exact single_le_sum (f := A) (fun a _ => by dsimp [A]; positivity) hi
  have hB : S + h - ∑ a ∈ L, A a = ∑ a ∈ L, B a := by
    simp only [A, B, S, sub_add_cancel, mul_sub, mul_one, sum_sub_distrib]
  have hs := plane_scalar h S _ hmass
  rw [hB] at hs
  rw [he]
  exact hs.trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) real_inner_self_nonneg))

end RankDescent
