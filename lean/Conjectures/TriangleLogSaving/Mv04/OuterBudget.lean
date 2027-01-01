import Conjectures.TriangleLogSaving.Mv04.OuterScale
import Conjectures.TriangleLogSaving.Mv04.OuterSample

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from TriangleLogSaving.Mv08.Conclusion.
open Finset Filter MvPairEight MvPairEight.Distribution MvPairEight.ModelTransfer
open scoped Classical
noncomputable section
namespace MVFour.Outer
set_option maxRecDepth 8000 in
private lemma log_two_pow_le (t : ℕ) : Real.log ((2^t:ℕ):ℝ) ≤ (t:ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])

set_option maxRecDepth 8000 in
private lemma exceptional_exp {C : ℝ} {P : Finset ℕ} {z t : ℕ} (hz : z = 2^t)
    (hz2 : 2 ≤ z) (hp : ∑ p ∈ P, 1/(p:ℝ) ≤ Real.log (Real.log z) + C) :
    Real.exp (8 * ∑ p ∈ P, 1/(p:ℝ)) ≤ (t:ℝ)^8 * Real.exp (8*C) := by
  have hl : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 8))).trans ?_
  rw [mul_add,Real.exp_add,show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
    Real.exp_log hl]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le
    (hz ▸ log_two_pow_le t : Real.log z ≤ (t:ℝ)) 8) (Real.exp_pos _).le

private lemma exceptional_limit (a b k : ℕ) (C : ℝ) :
    ∀ᶠ r : ℕ in atTop, 8 * (((r:ℝ)^a)^8 * Real.exp (8*C) / 2^r) *
      (14*(r:ℝ)) * (2*(r:ℝ)^b) ≤ 1 / (r:ℝ)^k := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (a*8 + 1 + b + k)
    (by norm_num : (1:ℝ) < 2)
  have hlim : Tendsto (fun r : ℕ => (224*Real.exp (8*C)) *
      ((r:ℝ)^(a*8 + 1 + b + k) / 2^r)) atTop (nhds 0) := by
    simpa using ht.const_mul (224*Real.exp (8*C))
  filter_upwards [eventually_ge_atTop 1, hlim.eventually_lt_const zero_lt_one] with r hr h
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h.le
  rw [pow_add, pow_add, pow_succ (r:ℝ) (a*8), pow_mul]
  ring

set_option maxRecDepth 8000 in
theorem tail_small :
    ∀ᶠ n : ℕ in atTop,
    modelTail (oddPrimes (radius (par n))) (U n) (Y n) (par n) ≤ 1 / (par n:ℝ)^567 := by
  obtain ⟨C,_,hp⟩ := prime_budget
  filter_upwards [scales, eventually_ge_atTop 1,
    par_top.eventually (exceptional_limit 560 563 567 C)] with n hs hn hb
  obtain ⟨hr,hlog,hpow,_,_,hsize,_⟩ := hs
  let r := par n
  let z := radius r
  let P := oddPrimes z
  let h := U n
  have hz : 2 ≤ z := radius_two hr
  have h1 := exceptional_exp (t:=r^560) rfl hz (hp z hz P (oddPrimes_sub z))
  rw [Nat.cast_pow] at h1
  have h2 := vm_near hsize (estrip h (Y n)) (by
    intro e he
    exact ⟨(mem_filter.mp he).2.2, (mem_Icc.mp (mem_filter.mp he).1).2⟩)
  have h3 : (∑ b ∈ Icc 1 h, 1/(b:ℝ)) ≤ 2*(r:ℝ)^563 := by
    refine (harmonic_upper h).trans ?_
    have hcut : 1 ≤ h ∧ h^4 ≤ n := cut_bounds (j:=4) hn
    have hl := Real.log_le_log (Nat.cast_pos.mpr hcut.1)
      (Nat.cast_le (α:=ℝ) |>.mpr ((le_self_pow₀ hcut.1 (by decide : 4 ≠ 0)).trans hcut.2))
    unfold r
    linarith only [hlog,hpow,hl]
  have hv : 0 ≤ ∑ e ∈ estrip h (Y n), vm e / e := sum_nonneg fun _ _ =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  unfold modelTail
  refine le_trans ?_ hb
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h1 (by positivity)) (by positivity))
    h2 hv (by positivity)) h3 (by positivity) (by positivity)

end MVFour.Outer
