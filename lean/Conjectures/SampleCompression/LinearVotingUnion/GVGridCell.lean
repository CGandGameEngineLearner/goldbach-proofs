import Mathlib

namespace GV.Grid

open Finset
open scoped Classical

variable {I A : Type} [Fintype I] [TopologicalSpace A]

/-- A nearest point gets weight one. Only the two points bracketing
the grid location can get positive weight. -/
noncomputable def cell (t : I → ℝ) (z : ℝ) (i : I) : ℝ :=
  ∏ j ∈ univ.erase i, min 1 (max 0 (2 * (z - t j) / (t i - t j)))

lemma continuous_cell (t : A → I → ℝ)
    (ht : ∀ i, Continuous fun a => t a i)
    (hinj : ∀ a, Function.Injective (t a)) (z : ℝ) (i : I) :
    Continuous fun a => cell (t a) z i := by
  unfold cell
  apply continuous_finsetProd
  intro j hj
  apply Continuous.min continuous_const
  apply Continuous.max continuous_const
  apply Continuous.div₀
  · exact continuous_const.mul (continuous_const.sub (ht j))
  · exact (ht i).sub (ht j)
  · exact fun a => sub_ne_zero.mpr ((hinj a).ne (mem_erase.mp hj).1.symm)

lemma cell_nonneg (t : I → ℝ) (z : ℝ) (i : I) :
    0 ≤ cell t z i :=
  prod_nonneg fun _ _ => le_min zero_le_one (le_max_left _ _)

lemma cell_one {t : I → ℝ} (hinj : Function.Injective t) (z : ℝ) (i : I)
    (hi : ∀ j, |z - t i| ≤ |z - t j|) :
    cell t z i = 1 := by
  apply prod_eq_one
  intro j hj
  apply min_eq_left
  apply le_max_of_le_right
  have hd : (z - t i) ^ 2 ≤ (z - t j) ^ 2 := sq_le_sq.mpr (hi j)
  rw [one_le_div_iff]
  rcases lt_or_gt_of_ne (hinj.ne (mem_erase.mp hj).1) with h | h
  · left
    refine ⟨sub_pos.mpr h, ?_⟩
    by_contra! hh
    nlinarith only [hd, mul_pos (sub_pos.mpr h) (sub_pos.mpr hh)]
  · right
    refine ⟨sub_neg.mpr h, ?_⟩
    by_contra! hh
    nlinarith only [hd, mul_pos (sub_pos.mpr h) (sub_pos.mpr hh)]

lemma cell_side {t : I → ℝ} {z : ℝ} {i j : I} (h : 0 < cell t z i) (hne : i ≠ j) :
    0 < 2 * (z - t j) / (t i - t j) := by
  by_contra! hle
  have hz : cell t z i = 0 := by
    unfold cell
    apply prod_eq_zero (mem_erase.mpr ⟨hne.symm, mem_univ _⟩)
    rw [max_eq_left hle, min_eq_right zero_le_one]
  exact h.ne' hz

lemma cell_card (t : I → ℝ) (z : ℝ) :
    (univ.filter fun i => 0 < cell t z i).card ≤ 2 := by
  let W := univ.filter fun i => 0 < cell t z i
  have hleft : (W.filter fun i => t i ≤ z).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi, hli⟩ := mem_filter.mp hi
    obtain ⟨hj, hlj⟩ := mem_filter.mp hj
    by_contra hij
    have h1 := div_pos_iff.mp (cell_side (mem_filter.mp hi).2 hij)
    have h2 := div_pos_iff.mp (cell_side (mem_filter.mp hj).2 (Ne.symm hij))
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
  have hright : (W.filter fun i => ¬ t i ≤ z).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi, hli⟩ := mem_filter.mp hi
    obtain ⟨hj, hlj⟩ := mem_filter.mp hj
    by_contra hij
    have h1 := div_pos_iff.mp (cell_side (mem_filter.mp hi).2 hij)
    have h2 := div_pos_iff.mp (cell_side (mem_filter.mp hj).2 (Ne.symm hij))
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
  have hsplit := card_filter_add_card_filter_not (s := W) (fun i => t i ≤ z)
  change W.card ≤ 2
  omega

end GV.Grid
