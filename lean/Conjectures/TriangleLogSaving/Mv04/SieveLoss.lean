import Conjectures.TriangleLogSaving.Mv04.SieveLocal
import Conjectures.TriangleLogSaving.Mv04.OuterScale

open Finset Filter
open scoped Classical
noncomputable section
namespace MVFour.Sieve
open ErdosStraus.PrimeEstimates.Mertens

variable {n d r z p : ℕ} {S : Finset ℕ}

lemma omega_log (hd : 0 < d) :
    (d.primeFactors.card:ℝ) ≤ 2 * Real.log d := by
  have hh : 2 ^ d.primeFactors.card ≤ d := by
    calc
      _ ≤ ∏ p ∈ d.primeFactors, p := pow_card_le_prod _ _ _
        (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
  have h := Real.log_le_log (by positivity : 0 < (2:ℝ)^d.primeFactors.card)
    (show (2:ℝ)^d.primeFactors.card ≤ d by exact_mod_cast hh)
  rw [Real.log_pow] at h
  have ht : 1/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  linarith only [h,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) d.primeFactors.card)]

lemma divisor_tail (hd : 0 < d) (hdn : d ≤ n) (hu : 0 < z)
    (hs : S ⊆ d.primeFactors) (hR : 2*Real.log n ≤ z) :
    (∑ p ∈ S.filter (z < ·), 1/(p:ℝ)) ≤ 1 := by
  calc
    _ ≤ ∑ _p ∈ S.filter (z < ·), 1/(z:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (mem_filter.mp hp).2.le)
    _ ≤ 1 := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < (z:ℝ)),one_mul]
      have hc := card_le_card ((filter_subset (z < ·) S).trans hs)
      exact (Nat.cast_le.mpr hc).trans ((omega_log hd).trans
        ((mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hd)
          (Nat.cast_le.mpr hdn)) (by norm_num : (0:ℝ) ≤ 2)).trans hR))

lemma small_tail {C : ℝ} (hC : ∀ z : ℕ, 2 ≤ z → ∀ A ⊆ primesUpTo z,
      ∑ p ∈ A, 1/(p:ℝ) ≤ Real.log (Real.log z) + C)
    (hd : 0 < d) (hdn : d ≤ n) (hz : 2 ≤ z)
    (hs : S ⊆ d.primeFactors) (hR : 2*Real.log n ≤ z) :
    (∑ p ∈ S, 1/(p:ℝ)) ≤ Real.log (Real.log z) + (C+1) := by
  have hsub : S.filter (fun p => ¬ z < p) ⊆ primesUpTo z := by
    intro p hp
    obtain ⟨hp,hl⟩ := mem_filter.mp hp
    exact mem_primesUpTo.mpr ⟨Nat.prime_of_mem_primeFactors (hs hp),le_of_not_gt hl⟩
  have hsum := sum_filter_add_sum_filter_not S (z < ·) (fun p => 1/(p:ℝ))
  linarith only [hsum, hC z hz _ hsub,divisor_tail hd hdn (by omega : 0 < z) hs hR]

lemma exp_bound (c : ℝ) (b : ℕ) {C X t : ℝ} (ht : 0 < t)
    (hh : X ≤ Real.log t + C) (hb : (b:ℝ) = c) :
    Real.exp (c * X) ≤ Real.exp (c*C) * t^b := by
  have hc : 0 ≤ c := hb ▸ Nat.cast_nonneg b
  apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hc)).trans_eq
  rw [mul_add,add_comm,Real.exp_add,← hb,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log ht]

set_option maxRecDepth 8000 in
lemma loss_scale (C : ℝ) (hr : 2 ≤ r) (hl : Real.log n ≤ (r:ℝ)^563)
    (hC : ∀ z : ℕ, 2 ≤ z → ∀ A ⊆ primesUpTo z,
      ∑ p ∈ A, 1/(p:ℝ) ≤ Real.log (Real.log z) + C)
    (hd : 0 < d) (hdn : d ≤ n) (hs : S ⊆ d.primeFactors) :
    Real.exp (3 * ∑ p ∈ S, 1/(p:ℝ)) ≤ Real.exp (3*(C+1)) * 564^3 * (r:ℝ)^3 := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hz : 2 ≤ r^564 := hr.trans (le_self_pow₀ (by omega) (by decide))
  have hR : 2*Real.log n ≤ ((r^564:ℕ):ℝ) := by
    rw [Nat.cast_pow,pow_succ' _ 563]
    exact (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)).trans
      (mul_le_mul_of_nonneg_right hr' (by positivity))
  have ht := Real.log_pos (by exact_mod_cast (show 1 < r^564 by omega) : (1:ℝ) < ((r^564:ℕ):ℝ))
  apply (exp_bound 3 3 ht (small_tail hC hd hdn hz hs hR) (by norm_num)).trans
  have hlog : Real.log ((r^564:ℕ):ℝ) ≤ 564 * (r:ℝ) := by
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos (by positivity : 0 < (r:ℝ))).trans (by linarith)) (by positivity)
  rw [mul_assoc (Real.exp _),← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hlog _) (by positivity)

theorem divisor_loss : ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, 0 < d → d ≤ n → ∀ S ⊆ d.primeFactors,
      2 * Real.exp (3 * ∑ p ∈ S, 1/(p:ℝ)) ≤ (par n:ℝ)^4 := by
  obtain ⟨C,_,hC⟩ := MvPairEight.prime_budget
  let D := Real.exp (3*(C+1))*564^3
  filter_upwards [Outer.scales,Outer.par_top.eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop.comp Outer.par_top).eventually_ge_atTop (2*D)] with n hs hr hD
  intro d hd hdn S hsub
  have hh := loss_scale C hr hs.2.2.1 hC hd hdn hsub
  rw [pow_succ' _ 3]
  apply (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hD (by positivity)

end MVFour.Sieve
