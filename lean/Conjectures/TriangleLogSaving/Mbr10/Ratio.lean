import Conjectures.TriangleLogSaving.Mbr10.Weights

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real MeasureTheory MBarLog MBar Finset
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace MBR

theorem log_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y ≤ 2*x) :
    |y-x| ≤ 2*x*|log x-log y| := by
  rcases le_total x y with h1|h1
  · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    apply (log_pair_lower hx hy).trans
    exact mul_le_mul h (by simpa only [neg_sub] using neg_le_abs (log x-log y))
      (sub_nonneg.mpr (log_le_log hx h1)) (by positivity)
  · rw [abs_of_nonpos (sub_nonpos.mpr h1),neg_sub]
    apply (log_pair_lower hy hx).trans
    exact mul_le_mul (by linarith) (le_abs_self _)
      (sub_nonneg.mpr (log_le_log hy h1)) (by positivity)

theorem log_far {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : 2*x ≤ y ∨ 2*y ≤ x) :
    1/2 ≤ |log x-log y| := by
  rcases h with h|h
  · apply le_trans _ (neg_le_abs _)
    apply le_of_mul_le_mul_left _ hy
    linarith [log_pair_lower hx hy]
  · apply le_trans _ (le_abs_self _)
    apply le_of_mul_le_mul_left _ hx
    linarith [log_pair_lower hy hx]

theorem decay_gap {K : ℕ} (hK : 1 ≤ K) {d : ℝ} (hd : 1 ≤ 2*K*|d|) :
    ht K * ‖F (ht K*d)‖ ≤ 1440 := by
  have hp : (0:ℝ) < K := by exact_mod_cast hK
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hd 2
  rw [mul_pow,sq_abs,one_pow] at h
  have h1 : ht K ≤ 4*(ht K*d)^2 := by
    unfold ht at *
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (K:ℝ))]
  apply (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
  linarith [F_decay (ht K*d)]

theorem ratio_range {K i j : ℕ} (hi : i ∈ grid K) (hj : j ∈ grid K) (h : j < i) :
    1 < (i:ℝ)/j ∧ (i:ℝ)/j ≤ K := by
  obtain ⟨ai,bi⟩ := grid_range hi
  obtain ⟨aj,bj⟩ := grid_range hj
  have hp : 0 < (j:ℝ) := by linarith
  constructor
  · rw [lt_div_iff₀ hp,one_mul]
    exact_mod_cast h
  · exact (div_le_self (by positivity) (by linarith)).trans bi

theorem ratio_gap {K i j m : ℕ} (hi : i ∈ grid K) (hj : j ∈ grid K)
    (hm : m ∈ cutband ((i:ℝ)/j)) :
    1 ≤ 2*K*|log ((i:ℝ)/j)-log m| := by
  obtain ⟨ai,bi⟩ := grid_range hi
  obtain ⟨aj,bj⟩ := grid_range hj
  have hp : 0 < (j:ℝ) := by linarith
  have hx : 0 < (i:ℝ)/j := div_pos (by linarith) hp
  obtain ⟨hm,hne⟩ := mem_filter.mp hm
  have hy : 0 < (m:ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
  by_cases h2 : (m:ℝ) ≤ 2*(i/j:ℝ)
  · have hmi : (m:ℤ)*j-i ≠ 0 := by
      intro hh
      apply hne
      rw [eq_div_iff hp.ne']
      exact_mod_cast sub_eq_zero.mp hh
    have h1 : (1:ℝ) ≤ |(m:ℝ)*j-i| := by exact_mod_cast Int.one_le_abs hmi
    have he : (m:ℝ)*j-i = ((m:ℝ)-i/j)*j := by field_simp
    rw [he,abs_mul,abs_of_pos hp] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right (log_gap hx hy h2) hp.le).trans
      (by rw [mul_right_comm, mul_assoc (2:ℝ) ((i:ℝ)/j) _,div_mul_cancel₀ _ hp.ne']
          exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
  · have hlog := log_far hx hy (Or.inl (le_of_not_ge h2))
    exact le_trans (by norm_num : (1:ℝ) ≤ 2*1*(1/2)) (mul_le_mul
      (by linarith) hlog (by norm_num) (by positivity))

theorem ratio_off {K i j : ℕ} (hi : i ∈ grid K) (hj : j ∈ grid K) (h : j < i) :
    (∑ m ∈ cutband ((i:ℝ)/j), wt (ht K) ((i:ℝ)/j) m) ≤ 207360 * sqrt K := by
  have hK : 1 ≤ K := by have := mem_Icc.mp hi; omega
  obtain ⟨hx,hx'⟩ := ratio_range hi hj h
  let x := (i:ℝ)/j
  calc
    _ ≤ ∑ m ∈ cutband x, 1440 * coeff x m := by
      apply sum_le_sum
      intro m hm
      rw [wt,mul_right_comm]
      exact mul_le_mul_of_nonneg_right (decay_gap hK (ratio_gap hi hj hm))
        (coeff_nonneg x m)
    _ ≤ ∑ m ∈ band x, 1440 * coeff x m :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        mul_nonneg (by norm_num) (coeff_nonneg _ _)
    _ ≤ _ := by
      rw [←mul_sum]
      linarith [coeff_mass hx.le,sqrt_le_sqrt hx']

def divPeak (i j : ℕ) := if j ∣ i then peak (i/j) else 0
def ratioErr (C : ℝ) (K : ℕ) := C*(L (ht K))^2 + 207360 * sqrt K
def gap (i j : ℕ) := 1 / ((i:ℝ)-j)

theorem divPeak_nn (i j : ℕ) : 0 ≤ divPeak i j := by
  unfold divPeak
  split
  · exact peak_nn _
  · exact le_rfl

theorem divPeak_hit {i j m : ℕ} (hj : 0 < j) (h : (m:ℝ) = (i:ℝ)/j) :
    peak m ≤ divPeak i j := by
  have he : i = m*j := by
    rw [eq_div_iff (by positivity)] at h
    exact_mod_cast h.symm
  have hm : j ∣ i := ⟨m,by rw [he,mul_comm]⟩
  rw [divPeak,ite_eq_left hm,Nat.div_eq_of_eq_mul_left hj he]

theorem ratioErr_nn {C : ℝ} (hc : 0 < C) (K : ℕ) : 0 ≤ ratioErr C K := by
  unfold ratioErr
  positivity

theorem ratio_spec {rh : RiemannHypothesis} {C : ℝ} (hc : landau rh C)
    {K i j : ℕ} (hi : i ∈ grid K) (hj : j ∈ grid K) (h : j < i) :
    spec rh (ht K) ((i:ℝ)/j) ≤ ht K * divPeak i j + ratioErr C K * K * gap i j := by
  obtain ⟨hx,hx'⟩ := ratio_range hi hj h
  obtain ⟨aj,bj⟩ := mem_Icc.mp hj
  have hjp : 0 < j := by omega
  have hk : 1 ≤ K := by omega
  have hip : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hz := landau_ineq hc hx (hx'.trans (ht_ge hk)) (divPeak_nn i j)
    (fun _ hm => divPeak_hit hjp hm)
  have hr := hz.trans (add_le_add le_rfl (ratio_off hi hj h))
  have hd : 0 < (i:ℝ) - j := sub_pos.mpr (by exact_mod_cast h)
  rw [inv_div,show 1 - (j:ℝ)/i = ((i:ℝ)-j)/i by field_simp] at hr
  apply sub_le_iff_le_add'.mp
  apply le_trans (b:=ratioErr C K / (((i:ℝ)-j)/i))
  · rw [le_div_iff₀ (div_pos hd hip),mul_comm]
    exact hr
  rw [div_div_eq_mul_div,gap,←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (grid_range hi).2 (ratioErr_nn hc.1 K)) hd.le

end MBR
end
