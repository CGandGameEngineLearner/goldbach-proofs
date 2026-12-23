import Conjectures.TriangleLogSaving.Mbr07
import Conjectures.PaperProblems.PrimitiveLDistinctGain.OneSidedZeroCount

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Complex Real Filter MeasureTheory Set
open scoped Topology BigOperators ComplexConjugate Interval Classical
open Conjectures.Goldbach.GmDirichletZeroCountAux
noncomputable section
namespace MBR.Kernel

/- The next digamma estimate is adapted from the Goldbach community module
Conjectures.PaperProblems.PrimitiveLDistinctGain.OneSidedZeroCount. -/
lemma norm_digamma_sub_log_im_le {w : ℂ} (hre0 : 0 < w.re) (hre3 : |w.re| ≤ 3)
    (him : 2 ≤ |w.im|) :
    ‖Complex.digamma w - (Real.log |w.im| : ℂ)‖ ≤ 7 := by
  have hst := TernaryGoldbach.RSBounds.BacklundZeta23.StirlingVert.digamma_stirling hre0 (by linarith)
  have h1 : ‖(1 / 2 : ℂ) / w‖ ≤ 1 / 4 := by
    rw [norm_div]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hw : 2 ≤ ‖w‖ := him.trans (Complex.abs_im_le_norm w)
    rw [div_le_iff₀ (by linarith)]; linarith
  have h2 : 3 / w.im ^ 2 ≤ 3 / 4 := by
    have hsq : 4 ≤ w.im ^ 2 := by nlinarith [sq_abs w.im]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h3 : ‖Complex.log w - (Real.log |w.im| : ℂ)‖ ≤ 5 := by
    have him0 : 0 < |w.im| := by linarith
    have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_im, abs_zero] at him; linarith
    have hnorm_ge : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    have hnorm_le : ‖w‖ ≤ 3 * |w.im| := by
      have := Complex.norm_le_abs_re_add_abs_im w; linarith
    have hre_diff : |(Complex.log w - (Real.log |w.im| : ℂ)).re| ≤ Real.log 3 := by
      rw [Complex.sub_re, Complex.log_re, Complex.ofReal_re]
      have h1' : 0 ≤ Real.log ‖w‖ - Real.log |w.im| :=
        sub_nonneg.mpr (Real.log_le_log him0 hnorm_ge)
      have h2' : Real.log ‖w‖ - Real.log |w.im| ≤ Real.log 3 := by
        rw [← Real.log_div (norm_pos_iff.mpr hw0).ne' him0.ne']
        exact Real.log_le_log (div_pos (norm_pos_iff.mpr hw0) him0) ((div_le_iff₀ him0).mpr hnorm_le)
      rw [abs_of_nonneg h1']; exact h2'
    have him_diff : |(Complex.log w - (Real.log |w.im| : ℂ)).im| ≤ Real.pi := by
      rw [Complex.sub_im, Complex.log_im, Complex.ofReal_im, sub_zero]
      exact Complex.abs_arg_le_pi w
    have hlog3 : Real.log 3 ≤ 1.5 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      have h3' : Real.log 3 = Real.log (3 / 2) + Real.log 2 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      linarith [Real.log_two_lt_d9]
    have hsum := Complex.norm_le_abs_re_add_abs_im (Complex.log w - (Real.log |w.im| : ℂ))
    linarith [Real.pi_lt_d2]
  have hid : Complex.digamma w - (Real.log |w.im| : ℂ) =
      (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) - (1 / 2 : ℂ) / w +
        (Complex.log w - (Real.log |w.im| : ℂ)) := by ring
  rw [hid]
  have t1 := norm_add_le ((Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) - (1 / 2 : ℂ) / w)
    (Complex.log w - (Real.log |w.im| : ℂ))
  have t2 := norm_sub_le (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) ((1 / 2 : ℂ) / w)
  linarith

end MBR.Kernel
end
