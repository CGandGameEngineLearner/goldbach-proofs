import Conjectures.TriangleLogSaving.Mbr10.Sifted
import Conjectures.TriangleLogSaving.Mbr10.Landau

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real MeasureTheory MBarLog MBar Finset
open scoped Classical ArithmeticFunction.vonMangoldt
noncomputable section
namespace MBR

def peak (m : ℕ) := Λ m / Real.sqrt m

theorem peak_nn (m : ℕ) : 0 ≤ peak m :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sqrt_nonneg _)

def wt (T x : ℝ) (m : ℕ) := T * coeff x m * ‖F (T*(log x-log m))‖
def cutband (x : ℝ) : Finset ℕ := (band x).filter (fun m : ℕ => (m:ℝ) ≠ x)

theorem wt_nn {T : ℝ} (hT : 0 ≤ T) (x : ℝ) (m : ℕ) : 0 ≤ wt T x m :=
  mul_nonneg (mul_nonneg hT (coeff_nonneg _ _)) (norm_nonneg _)

theorem wing_top {x : ℝ} (_hx : 1 ≤ x) (m : ℕ) :
    coeff x m ≤ peak m := by
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  apply mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
  rw [wing]
  exact max_le (by norm_num) (by
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg (log m-log x))),
      Real.exp_pos (-log x)])

theorem hit_weight {T x : ℝ} (hx : 1 ≤ x) {m : ℕ} (hm : (m:ℝ) = x) :
    wt T x m = (1-x⁻¹) * T * peak m := by
  have hp : 0 < x := by linarith
  have hl := log_nonneg hx
  rw [wt,coeff,peak,hm,sub_self,mul_zero,F_0,norm_one,mul_one,
    wing_in hl (by linarith : log x ≤ 2 * log x),sub_self,abs_zero,neg_zero,Real.exp_zero,
    Real.exp_neg,Real.exp_log hp]
  ring

/-- Extension of the finite prime expansion from Mbr19.Weights to real x. -/
theorem pavg_real {T : ℝ} (hT : 0 < T) (x : ℝ) :
    pavg T x = (T:ℂ) * ∑ m ∈ band x, (coeff x m:ℂ) * F (T*(log x-log m)) := by
  have he (m : ℕ) (s : ℝ) :
      kernel T x s*((coeff x m:ℂ)*wave (log m) (-s)) =
      (coeff x m:ℂ)*((w (s/T):ℂ)*wave (log x-log m) s) := by
    have hw : wave (log x) s*wave (log m) (-s) = wave (log x-log m) s := by
      unfold wave
      rw [←Complex.exp_add]
      push_cast
      congr 1
      ring
    rw [kernel,←hw]
    ring
  have hi (m : ℕ) : Continuous (fun s =>
      (coeff x m:ℂ)*((w (s/T):ℂ)*wave (log x-log m) s)) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp
      (w_cont.comp (continuous_id.div_const T))).mul (wave_cont _))
  unfold pavg primes
  simp_rw [mul_sum,he]
  rw [intervalIntegral.integral_finsetSum (fun m _ => (hi m).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro m _
  rw [intervalIntegral.integral_const_mul,F_scale hT]
  ring

theorem pavg_upper {T x a : ℝ} (hT : 0 < T) (hx : 1 < x) (ha : 0 ≤ a)
    (hh : ∀ n : ℕ, (n:ℝ) = x → peak n ≤ a) :
    ‖pavg T x‖ ≤ (1 - x⁻¹) * T * a + ∑ m ∈ cutband x, wt T x m := by
  have hi : 0 < 1-x⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hx)
  have he : ‖pavg T x‖ ≤ ∑ m ∈ band x, wt T x m := by
    rw [pavg_real hT,mul_sum]
    apply (norm_sum_le _ _).trans_eq
    apply sum_congr rfl
    intro m _
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs,abs_of_pos hT,abs_of_nonneg (coeff_nonneg x m),
      wt,mul_assoc]
  apply he.trans
  rw [←sum_filter_add_sum_filter_not (band x) (fun m : ℕ => (m:ℝ)=x)]
  apply add_le_add _ le_rfl
  let B := (band x).filter fun m : ℕ => (m:ℝ) = x
  have hs : B ⊆ {⌊x⌋₊} := by
    intro m hm
    simp only [mem_singleton]
    rw [←(mem_filter.mp hm).2, Nat.floor_natCast]
  calc
    _ ≤ ∑ _m ∈ B, (1-x⁻¹)*T*a := by
      apply sum_le_sum
      intro n hn
      have hx' := (mem_filter.mp hn).2
      rw [hit_weight hx.le hx']
      exact mul_le_mul_of_nonneg_left (hh n hx') (by positivity)
    _ ≤ ∑ _m ∈ ({⌊x⌋₊}:Finset ℕ), (1-x⁻¹)*T*a :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
    _ = _ := sum_singleton _ _

def spec (rh : RiemannHypothesis) (T x : ℝ) := 2*π*‖zsum rh T x‖
def landau (rh : RiemannHypothesis) (C : ℝ) :=
  0 < C ∧ ∀ T x : ℝ, 1 ≤ T → 1 ≤ x → x ≤ T →
    ‖pavg T x + (mainScale x:ℂ) * zsum rh T x‖ ≤ C*(L T)^2

theorem landau_ineq {rh : RiemannHypothesis} {C T x a : ℝ} (hc : landau rh C)
    (hx : 1 < x) (hxt : x ≤ T) (ha : 0 ≤ a)
    (hh : ∀ n : ℕ, (n:ℝ) = x → peak n ≤ a) :
    (1-x⁻¹) * (spec rh T x - T * a) ≤ C*(L T)^2 + ∑ m ∈ cutband x, wt T x m := by
  have hT := hx.trans_le hxt
  have hp : 0 < T := by linarith
  have hi : 0 < 1-x⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hx)
  have h1 := hc.2 T x hT.le hx.le hxt
  have h2 := norm_sub_le (pavg T x + (mainScale x:ℂ)*zsum rh T x) (pavg T x)
  have h3 := h2.trans (add_le_add h1 (pavg_upper hp hx ha hh))
  rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,mainScale,
    abs_of_pos (by positivity)] at h3
  unfold spec
  linarith

theorem ht_cast (K : ℕ) : ((K^2:ℕ):ℝ) = ht K := by rw [ht,Nat.cast_pow]

theorem sqrt_ht (K : ℕ) : sqrt (ht K) = K := sqrt_sq (by positivity)

end MBR
end
