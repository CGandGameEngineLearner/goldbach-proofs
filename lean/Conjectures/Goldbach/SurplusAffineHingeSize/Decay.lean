import Conjectures.Goldbach.SurplusAffineHingeSize.Band

noncomputable section
open Finset Filter
open scoped Classical
namespace SASH

set_option maxHeartbeats 2500000 in
private lemma loss {R t L h : ℝ} (ht : 1 ≤ t) (hl : 1 ≤ L)
    (hr : 0 < R) (h1 : R ≤ t) (h2 : R ≤ 4*L)
    (hh : 0 ≤ h) (hh' : h ≤ L^(-0.98:ℝ)) :
    (1 + Real.sqrt (h*t)) * R^(0.72:ℝ) ≤ 5 * t^(0.73:ℝ) := by
  have ht0 : 0 < t := by linarith
  have hl0 : 0 < L := by linarith
  have ha : R^(0.72:ℝ) ≤ t^(0.73:ℝ) :=
    (Real.rpow_le_rpow hr.le h1 (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le ht (by norm_num))
  have hb : Real.sqrt h ≤ L^(-0.49:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,hh'.trans_eq ?_⟩
    rw [← Real.rpow_mul_natCast hl0.le]
    norm_num
  have hc : R^(0.49:ℝ) ≤ 4*L^(0.49:ℝ) := by
    refine (Real.rpow_le_rpow hr.le h2 (by norm_num : (0:ℝ) ≤ 0.49)).trans ?_
    rw [Real.mul_rpow (by norm_num) hl0.le]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 4) (by norm_num : (0.49:ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)) (by positivity)
  have hd : Real.sqrt h * R^(0.49:ℝ) ≤ 4 := by
    refine (mul_le_mul hb hc (by positivity) (by positivity)).trans_eq ?_
    rw [Real.rpow_neg hl0.le]
    field_simp
  have he : Real.sqrt (h*t) * R^(0.72:ℝ) ≤ 4 * t^(0.73:ℝ) := by
    rw [Real.sqrt_mul hh, Real.sqrt_eq_rpow t,
      show (0.72:ℝ) = 0.49+0.23 by norm_num, Real.rpow_add hr]
    calc
      _ = (Real.sqrt h * R^(0.49:ℝ)) * (t^((1:ℝ)/2) * R^(0.23:ℝ)) := by ring
      _ ≤ 4 * (t^((1:ℝ)/2) * t^(0.23:ℝ)) := by gcongr
      _ = _ := by rw [← Real.rpow_add ht0]; norm_num
  linarith

set_option maxHeartbeats 2500000 in
lemma decay (hb : CosineBounds) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N T : ℕ) (h : ℝ), 3 ≤ N → 1 ≤ T →
      0 ≤ h → h ≤ (Real.log N)^(-0.98:ℝ) →
      (1+Real.sqrt (h*T)) * ∑ e ∈ (Nat.primesLE N).powerset, wt e * size N T e ≤
        K * (T:ℝ)^(-0.02:ℝ) := by
  obtain ⟨C,hC,hb⟩ := dyadic_energy_core hb
  refine ⟨80*C,by positivity,?_⟩
  intro N T h hN hT hh hh'
  have hl := Energy.logN hN
  have ht : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have hN4 : N ≤ N^4 := Nat.le_self_pow (by decide) _
  have hsub : (Nat.primesLE N).powerset ⊆ (Nat.primesLE (N^4)).powerset := by
    intro e he
    apply mem_powerset.mpr
    intro p hp
    obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp (mem_powerset.mp he hp)
    exact Nat.mem_primesLE.mpr ⟨h1.trans hN4,h2⟩
  let r := min (T:ℝ) (Real.log ((N^4:ℕ):ℝ))
  have hr : r = min (T:ℝ) (4 * Real.log N) := by
    unfold r
    rw [Nat.cast_pow,Real.log_pow]
    norm_num
  have hr0 : 0 < r := by rw [hr]; exact lt_min (by linarith) (by linarith)
  have hkey := loss ht hl hr0 (min_le_left _ _) (hr.le.trans (min_le_right _ _)) hh hh'
  have hx : ∑ e ∈ (Nat.primesLE N).powerset, wt e * size N T e ≤
      16 * (C * r^(0.72:ℝ) / (T:ℝ)^(0.75:ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb (N^4) T (hN.trans hN4) hT) (by norm_num : (0:ℝ) ≤ 16))
    rw [mul_sum]
    refine (sum_le_sum_of_subset_of_nonneg hsub ?_).trans ?_
    · intro e he _
      exact mul_nonneg (wt_nonneg (mem_powerset.mp he)) (Real.sqrt_nonneg _)
    · apply sum_le_sum
      intro e he
      rw [mul_left_comm (16:ℝ)]
      exact mul_le_mul_of_nonneg_left (size_le N T e) (wt_nonneg (mem_powerset.mp he))
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  calc
    _ = 16 * C * ((1 + Real.sqrt (h*T)) * r^(0.72:ℝ)) / (T:ℝ)^(0.75:ℝ) := by ring
    _ ≤ 16 * C * (5 * (T:ℝ)^(0.73:ℝ)) / (T:ℝ)^(0.75:ℝ) := by gcongr
    _ = (80*C) * ((T:ℝ)^(0.73:ℝ) / (T:ℝ)^(0.75:ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_sub (by positivity : (0:ℝ) < T)]
      norm_num
end SASH
