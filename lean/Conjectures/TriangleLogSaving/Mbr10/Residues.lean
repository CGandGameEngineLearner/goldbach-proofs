import Conjectures.TriangleLogSaving.Mbr10.Shape

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real MeasureTheory Set MBarLog AM110Seed
open AnalyticNumberTheory.RiemannZeta Filter Topology
noncomputable section
namespace MBR

/-- A pointwise estimate with both height and index retained. The proof adapts
the elementary shape estimates of Mbr19.Logs. -/
theorem triv_sharp {x s : ℝ} (hx : 1 ≤ x) (hs : 0 < s) (n : ℕ) :
    ‖plot (log x) (-s) (trivialZetaZero n)‖ ≤ 48 / ((n:ℝ)+1+s)^2 := by
  let z := trivialZetaZero n-1/2+cz (-s)
  have hz : z.re = -2*((n:ℝ)+1)-1/2 := by norm_num [z,trivialZetaZero,cz,Complex.mul_re]
  have hi : z.im = -s := by norm_num [z,trivialZetaZero,cz,Complex.mul_im]
  have hn : (0:ℝ) ≤ n := by positivity
  have hr : z.re ≤ -1 := by rw [hz]; linarith
  have h1 : (n:ℝ)+1+s ≤ 2*‖1-z‖ := by
    have a := (le_abs_self _).trans (Complex.abs_re_le_norm (1-z))
    have b := (le_abs_self _).trans (Complex.abs_im_le_norm (1-z))
    rw [Complex.sub_re,Complex.one_re,hz] at a
    rw [Complex.sub_im,Complex.one_im,hi] at b
    linarith
  have h2 : (n:ℝ)+1+s ≤ 2*‖1+z‖ := by
    have a := (neg_le_abs _).trans (Complex.abs_re_le_norm (1+z))
    have b := (neg_le_abs _).trans (Complex.abs_im_le_norm (1+z))
    rw [Complex.add_re,Complex.one_re,hz] at a
    rw [Complex.add_im,Complex.one_im,hi] at b
    linarith
  have hd : ((n:ℝ)+1+s)^2 ≤ 4*‖1-z^2‖ := by
    rw [show (1:ℂ)-z^2 = (1-z)*(1+z) by ring, norm_mul,sq]
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)
  have hl := log_nonneg hx
  have hq : Real.exp (z.re*log x) ≤ Real.exp (-log x) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have ht : Real.exp (z.re*(2*log x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hB : bound (log x) z.re ≤ 2*tiny (log x) := by
    unfold bound tiny
    rw [max_eq_left (show z.re ≤ 0 by linarith),zero_mul,Real.exp_zero]
    nlinarith [mul_le_mul_of_nonneg_left ht (Real.exp_pos (-log x)).le,
      mul_nonneg hl (Real.exp_pos (-log x)).le]
  apply (le_div_iff₀ (by positivity : 0 < ((n:ℝ)+1+s)^2)).mpr
  refine (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans ?_
  change ‖shape _ z‖ * _ ≤ _
  linarith [shape_num hl z,(scalar_aux hx).1]

theorem telescoping {s : ℝ} (hs : 0 < s) :
    HasSum (fun n : ℕ => ((n:ℝ)+s)⁻¹ - (((n+1:ℕ):ℝ)+s)⁻¹) s⁻¹ := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (by
    intro n
    push_cast
    apply sub_nonneg.mpr
    rw [←one_div,←one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)) _).mpr
  simp_rw [Finset.sum_range_sub' (fun n : ℕ => ((n:ℝ)+s)⁻¹), Nat.cast_zero,zero_add]
  have h := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right (atTop (α:=ℕ)) s tendsto_natCast_atTop_atTop)
  simpa [Function.comp_def] using h.const_sub s⁻¹

theorem triv_total {x s : ℝ} (hx : 1 ≤ x) (hs : 0 < s) :
    ‖∑' n, plot (log x) (-s) (trivialZetaZero n)‖ ≤ 48/s := by
  have hh := (telescoping hs).mul_left 48
  apply (zsum_le hh.summable _).trans
  · rw [hh.tsum_eq,div_eq_mul_inv]
  intro n
  apply (triv_sharp hx hs n).trans
  push_cast
  rw [←mul_one_div 48 _]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h : 0 < (n:ℝ)+s := by positivity
  rw [show (n:ℝ)+1+s = (n:ℝ)+s+1 by ring]
  generalize (n:ℝ)+s = a at h ⊢
  field_simp
  linarith

theorem pole_sharp {x s : ℝ} (hx : 1 ≤ x) (hs : 1 ≤ s) (hxs : x ≤ s) :
    ‖plot (log x) (-s) 1‖ ≤ 90/s := by
  let z : ℂ := 1-1/2+cz (-s)
  have hz : z.re = 1/2 := by norm_num [z,cz,Complex.mul_re]
  have hi : |z.im| = |s| := by norm_num [z,cz,Complex.mul_im]
  have hl := Real.log_nonneg hx
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨he,ht⟩ := root_power hx
  have hn := shape_num hl z
  rw [hz,bound,max_eq_right (by norm_num : (0:ℝ) ≤ 1/2),he,
    show 1/2*(2*Real.log x) = Real.log x by ring,Real.exp_log hx0,Real.exp_neg,
    Real.exp_log hx0] at hn
  have hr : Real.sqrt x ≤ s := by
    nlinarith [sq_sqrt hx0.le]
  have hv : x⁻¹*(1+x+2*Real.log x*x) ≤ 2+2*Real.log x := by
    rw [←div_eq_inv_mul]
    apply (div_le_iff₀ hx0).mpr
    linarith
  have hd := denom_min z (by rw [hz]; norm_num) (by rw [hz];norm_num)
  rw [hi,abs_of_pos hs0] at hd
  apply (le_div_iff₀ hs0).mpr
  apply le_of_mul_le_mul_right _ hs0
  change ‖shape _ z‖ * _ * _ ≤ _
  nlinarith [mul_le_mul_of_nonneg_left
    (show s*s ≤ 9*‖1-z^2‖ by nlinarith) (norm_nonneg (shape (log x) z)),
    log_le_sub_one_of_pos hx0]

end MBR
end
