import Conjectures.Goldbach.PoleLong.RadialGrid

/-! Uniform perturbation estimate and a sampling theorem. A lower count in
each window suffices. No upper count or cancellation hypothesis is used. -/
noncomputable section
namespace HeckeShadow.Radial
open Finset Real
open scoped Classical

def close (m : ℕ) (s t : ℝ) : Prop := 8*(m:ℝ)^3*(s-t)^2 ≤ 1
def window (θ : ℕ → ℝ) (F : Finset ℕ) (m j : ℕ) :=
  F.filter fun p => close m (node m j) (θ p)

theorem energy_pos (m : ℕ) (c : ℕ → ℝ) : 0 ≤ energy m c := sum_nonneg fun _ _ => sq_nonneg _

theorem series_bound (m : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    series m c t ^ 2 ≤ (m:ℝ) * energy m c := by
  refine (sum_mul_sq_le_sq_mul_sq (range m) c (fun i => wave i t)).trans ?_
  rw [mul_comm (m:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (energy_pos m c)
  calc
    _ ≤ ∑ _i ∈ range m, (1:ℝ) := sum_le_sum fun i _ => by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)
    _ = _ := by simp

theorem series_variation {m : ℕ} (c : ℕ → ℝ) {s t : ℝ} (h : close m s t) :
    (series m c s - series m c t)^2 ≤ energy m c / 8 := by
  have h₁ : (∑ i ∈ range m, (wave i s - wave i t)^2) ≤ 1/8 := by
    calc
      _ ≤ ∑ _i ∈ range m, ((m:ℝ)*|s-t|)^2 := by
        refine sum_le_sum fun i hi => ?_
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        refine (abs_cos_sub_cos_le _ _).trans ?_
        rw [← mul_sub,abs_mul,Nat.abs_cast]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hi).le) (abs_nonneg _)
      _ ≤ _ := by
        rw [sum_const,card_range,nsmul_eq_mul,mul_pow,sq_abs]
        unfold close at h
        linarith
  unfold series
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (sum_mul_sq_le_sq_mul_sq (range m) c (fun i => wave i s - wave i t)).trans ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left h₁ (energy_pos _ _)

theorem close_position {m : ℕ} (hm : 0 < m) {i : ℕ} {t : ℝ} (h : close m (node m i) t) :
    |((2*(i:ℝ)+1)*π) - 2*m*t| ≤ 1 := by
  have h₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have he : (2*(i:ℝ)+1)*π - 2*m*t = 2*m*(node m i-t) := by
    unfold node
    field_simp
  rw [he]
  have hh : (2*(m:ℝ)*(node m i-t))^2 ≤ 1 := by
    unfold close at h
    refine le_trans ?_ h
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (m:ℝ))]
  nlinarith [sq_abs (2*(m:ℝ)*(node m i-t))]

theorem windows_disjoint (θ : ℕ → ℝ) (F : Finset ℕ) {m : ℕ} (hm : 0 < m) :
    (↑(range m) : Set ℕ).PairwiseDisjoint (window θ F m) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro p hi hj
  have h₁ := abs_le.mp (close_position hm (mem_filter.mp hi).2)
  have h₂ := abs_le.mp (close_position hm (mem_filter.mp hj).2)
  rcases lt_or_gt_of_ne hij with h|h
  · have hle : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hle pi_pos.le,pi_gt_three]
  · have hle : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hle pi_pos.le,pi_gt_three]

theorem single_window {θ : ℕ → ℝ} {F : Finset ℕ} {m j H : ℕ} (c : ℕ → ℝ)
    (hc : H ≤ (window θ F m j).card) :
    (H:ℝ)*(series m c (node m j)^2 - energy m c / 4) ≤
      2 * ∑ p ∈ window θ F m j, series m c (θ p)^2 := by
  obtain ⟨U,hu,hh⟩ := exists_subset_card_eq hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => sq_nonneg _) (by norm_num))
  rw [← hh,← nsmul_eq_mul,← sum_const,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hv := series_variation c (mem_filter.mp (hu hi)).2
  nlinarith [sq_nonneg (series m c (node m j) - 2*series m c (θ i))]

theorem sampling {θ : ℕ → ℝ} {F : Finset ℕ} {m K : ℕ} (hm : 0 < m)
    (hc : ∀ j ∈ range m, 8*K ≤ (window θ F m j).card) (c : ℕ → ℝ) (u : ℝ) :
    (K:ℝ) * series m c u ^ 2 ≤ ∑ p ∈ F, series m c (θ p)^2 := by
  let W := window θ F m
  have hs : (range m).biUnion W ⊆ F :=
    biUnion_subset.mpr fun _ _ => filter_subset _ _
  have hh := sum_le_sum (s:=range m) fun j hj => single_window c (hc j hj)
  rw [← mul_sum, sum_sub_distrib, sum_const,card_range,nsmul_eq_mul,← mul_sum,
    ← sum_biUnion (windows_disjoint θ F hm)] at hh
  push_cast at hh
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _)
  have hg := mul_le_mul_of_nonneg_left (grid_lower m c) (Nat.cast_nonneg (α:=ℝ) K)
  have hb := mul_le_mul_of_nonneg_left (series_bound m c u) (Nat.cast_nonneg (α:=ℝ) K)
  unfold W
  linarith

end HeckeShadow.Radial
