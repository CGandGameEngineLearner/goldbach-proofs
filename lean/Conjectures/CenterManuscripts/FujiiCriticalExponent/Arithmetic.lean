import Conjectures.CenterManuscripts.FujiiOriginalFailure.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Sources: LargeScaleArithmetic
-/

noncomputable section
open Set Real
namespace Fujii.LargeScaleArithmetic

def remainder (y : ℝ) : ℝ :=
  (2 / 45) * y ^ 2 * exp (-y / 6) - 2 * y ^ 2 * exp (-y / 2) + 100 * y * exp (-y)

private def positivePart (y : ℝ) : ℝ :=
  (2 / 45) * (y ^ 2 * exp (-y / 6)) + 100 * (y * exp (-y))

private def credit (y : ℝ) : ℝ := 2 * (y ^ 2 * exp (-y / 2))

private theorem remainder_eq (y : ℝ) : remainder y = positivePart y - credit y := by
  unfold remainder positivePart credit
  ring

private theorem quadratic_antitone (k : ℝ) (hk : 0 < k) :
    AntitoneOn (fun y : ℝ => y ^ 2 * exp (-y / k)) (Ici (2 * k)) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y => (2*y - y^2/k) * exp (-y/k))
    (convex_Ici _) (by fun_prop)
  · intro y _
    have hd := ((hasDerivAt_id y).pow 2).mul (((hasDerivAt_id y).neg.div_const k).exp)
    convert hd.hasDerivWithinAt using 1 <;> first | (funext t; simp) | (dsimp; ring)
  · intro y hy
    have hyk : 2*k ≤ y := interior_subset hy
    have hy₀ : 0 ≤ y := by linarith
    apply mul_nonpos_of_nonpos_of_nonneg _ (exp_pos _).le
    apply sub_nonpos.mpr
    apply (le_div_iff₀ hk).mpr
    nlinarith only [mul_nonneg hy₀ (sub_nonneg.mpr hyk)]

private theorem linear_antitone : AntitoneOn (fun y : ℝ => y * exp (-y)) (Ici 1) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y => (1-y) * exp (-y))
    (convex_Ici _) (by fun_prop)
  · intro y _
    have hd := (hasDerivAt_id y).mul (hasDerivAt_id y).neg.exp
    convert hd.hasDerivWithinAt using 1 <;> first | (funext t; simp) | (dsimp; ring)
  · intro y hy
    have hy₁ : 1 ≤ y := interior_subset hy
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy₁) (exp_pos _).le

private theorem positivePart_le {l y : ℝ} (hl : 12 ≤ l) (hly : l ≤ y) :
    positivePart y ≤ positivePart l := by
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by norm_num : 0 ≤ (2 / 45 : ℝ))
    exact quadratic_antitone 6 (by norm_num) (by change 2 * 6 ≤ l; linarith)
      (by change 2 * 6 ≤ y; linarith) hly
  · apply mul_le_mul_of_nonneg_left _ (by norm_num : 0 ≤ (100 : ℝ))
    exact linear_antitone (by change 1 ≤ l; linarith) (by change 1 ≤ y; linarith) hly

private theorem credit_le {y u : ℝ} (hy : 4 ≤ y) (hyu : y ≤ u) : credit u ≤ credit y := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : 0 ≤ (2 : ℝ))
  exact quadratic_antitone 2 (by norm_num) (by change 2 * 2 ≤ y; linarith)
    (by change 2 * 2 ≤ u; linarith) hyu

private theorem bounded_interval {l y u b : ℝ} (hl : 12 ≤ l) (hly : l ≤ y) (hyu : y ≤ u)
    (hbound : positivePart l - credit u < b) : remainder y < b := by
  rw [remainder_eq]
  exact (sub_le_sub (positivePart_le hl hly) (credit_le (by linarith) hyu)).trans_lt hbound

private theorem start_lower : 13.815510 < log ((10 : ℝ)^6) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  dyadic_interval [prec := 35]

private theorem coeff_eq : (2 / 45 : ℝ) = ((2 / 45 : ℚ) : ℝ) := by norm_num
private theorem sixth_eq : (6 : ℝ)⁻¹ = ((1 / 6 : ℚ) : ℝ) := by norm_num
private theorem half_eq : (2 : ℝ)⁻¹ = (0.5 : ℝ) := by norm_num

theorem remainder_lt_0678 {y : ℝ} (h₀ : log ((10 : ℝ)^6) ≤ y) (h₁ : y ≤ 16) :
    remainder y < 0.678 := by
  exact bounded_interval (l := 13.815510) (by norm_num) (start_lower.le.trans h₀) h₁
    (by simp only [positivePart, credit]; rw [coeff_eq]; simp only [div_eq_mul_inv, sixth_eq, half_eq]; dyadic_interval [prec := 35])

theorem remainder_lt_0674 {y : ℝ} (h₀ : 16 ≤ y) (h₁ : y ≤ 17) : remainder y < 0.674 := by
  exact bounded_interval (by norm_num) h₀ h₁ (by simp only [positivePart, credit]; rw [coeff_eq]; simp only [div_eq_mul_inv, sixth_eq, half_eq]; dyadic_interval [prec := 35])

theorem remainder_lt_0677 {y : ℝ} (h₀ : 17 ≤ y) (h₁ : y ≤ 18) : remainder y < 0.677 := by
  exact bounded_interval (by norm_num) h₀ h₁ (by simp only [positivePart, credit]; rw [coeff_eq]; simp only [div_eq_mul_inv, sixth_eq, half_eq]; dyadic_interval [prec := 35])

theorem remainder_lt_0682 {y : ℝ} (h₀ : 18 ≤ y) (h₁ : y ≤ 20) : remainder y < 0.682 := by
  exact bounded_interval (by norm_num) h₀ h₁ (by simp only [positivePart, credit]; rw [coeff_eq]; simp only [div_eq_mul_inv, sixth_eq, half_eq]; dyadic_interval [prec := 35])

theorem remainder_lt_0636 {y : ℝ} (hy : 20 ≤ y) : remainder y < 0.636 := by
  have hc : 0 ≤ credit y := by unfold credit; positivity
  rw [remainder_eq]
  exact ((sub_le_self _ hc).trans (positivePart_le (by norm_num) hy)).trans_lt (by simp only [positivePart]; rw [coeff_eq]; simp only [div_eq_mul_inv, sixth_eq]; dyadic_interval [prec := 35])

theorem remainder_lt_0682_everywhere {y : ℝ} (hy : log ((10 : ℝ)^6) ≤ y) : remainder y < 0.682 := by
  by_cases h₁ : y ≤ 16
  · exact (remainder_lt_0678 hy h₁).trans (by norm_num)
  by_cases h₂ : y ≤ 17
  · exact (remainder_lt_0674 (le_of_not_ge h₁) h₂).trans (by norm_num)
  by_cases h₃ : y ≤ 18
  · exact (remainder_lt_0677 (le_of_not_ge h₂) h₃).trans (by norm_num)
  by_cases h₄ : y ≤ 20
  · exact remainder_lt_0682 (le_of_not_ge h₃) h₄
  · exact (remainder_lt_0636 (le_of_not_ge h₄)).trans (by norm_num)

theorem remainder_lt_0683 {y : ℝ} (hy : log ((10 : ℝ)^6) ≤ y) : remainder y < 0.683 :=
  (remainder_lt_0682_everywhere hy).trans (by norm_num)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem harmonic_640_enclosure : (703946488 / 100000000 : ℚ) < harmonic 640 ∧
    harmonic 640 < 703946490 / 100000000 := by decide +kernel

private theorem euler_enclosure : 0.5764 < eulerMascheroniConstant ∧ eulerMascheroniConstant < 0.578 := by
  have h₁ : (703946488 / 100000000 : ℝ) < harmonic 640 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr harmonic_640_enclosure.1
  have h₂ : (harmonic 640 : ℝ) < 703946490 / 100000000 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr harmonic_640_enclosure.2
  have h₃ : (6.461468 : ℝ) < log 640 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    dyadic_interval [prec := 35]
  have h₄ : log 641 < (6.463030 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    dyadic_interval [prec := 35]
  have h₅ : (harmonic 640 : ℝ) - log 641 < eulerMascheroniConstant := by
    simpa only [eulerMascheroniSeq, Nat.cast_ofNat, show (640 : ℝ) + 1 = 641 by norm_num]
      using eulerMascheroniSeq_lt_eulerMascheroniConstant 640
  have h₆ : eulerMascheroniConstant < (harmonic 640 : ℝ) - log 640 := by
    simpa only [eulerMascheroniSeq', ite_eq_right (by decide : (640 : ℕ) ≠ 0), Nat.cast_ofNat]
      using eulerMascheroniConstant_lt_eulerMascheroniSeq' 640
  constructor <;> linarith only [h₁, h₂, h₃, h₄, h₅, h₆]

theorem digamma_majorant_rounding : -eulerMascheroniConstant + π^2 / 120 < -0.494 := by
  have h : 0 < (3.1416 - π) * (3.1416 + π) :=
    mul_pos (sub_pos.mpr Real.pi_lt_d4) (by linarith only [Real.pi_pos])
  nlinarith only [euler_enclosure.1, h]

theorem square_mean_exp_gt {a : ℝ} (ha : 10 ≤ a) : 0.9715 < exp (-eulerMascheroniConstant / (2*a)) := by
  have h : (0.9715 : ℝ) < exp (-0.0289) := by dyadic_interval [prec := 28]
  apply h.trans_le (Real.exp_le_exp.mpr ?_)
  apply (le_div_iff₀ (by linarith only [ha] : 0 < 2*a)).mpr
  linarith only [ha, euler_enclosure.2]

theorem gamma_majorant_rounding :
    (20 / 17 : ℝ) * ((421 / 400) * (2 * (20 / 17)^3 + 20 / exp 3) +
      (2 - 2 * 0.494) * (20 / 17)) < 2.582^2 := by
  have he : exp (-3 : ℝ) < 0.049788 := by dyadic_interval [prec := 26]
  rw [show 20 / exp (3 : ℝ) = 20 * exp (-3) by rw [Real.exp_neg, div_eq_mul_inv]]
  linarith only [he]

theorem zero_sum_rounding {B : ℝ} (hB : B ≤ 1 / 6) : 2.582 * B / (1 - B / 8) < 0.44 := by
  apply (div_lt_iff₀ (by linarith : 0 < 1 - B / 8)).mpr
  linarith only [hB]

theorem square_cutoff_gt_599 {y : ℝ} (hy : log ((10 : ℝ)^6) ≤ y) : 599 < exp (15*y/32) := by
  have h : (599 : ℝ) < exp (15 * 13.815510 * 0.03125) := by
    dyadic_interval [prec := 24]
  exact h.trans_le (Real.exp_le_exp.mpr (by linarith only [start_lower.le.trans hy]))

theorem square_tails_lt_0003 {a y : ℝ} (ha : 10 ≤ a) (hy : log ((10 : ℝ)^6) ≤ y) :
    (y + 2 + (2 + 8/y) * (y/32 + 1/20)) * exp (-(2*a + 1)*y/32) +
      (y + 2) * (1 + exp (a*y/16)) * exp (-exp (a*y/16)) < 0.003 := by
  have hstart := start_lower.le.trans hy
  have ypos : 0 < y := by linarith only [hstart]
  have hay : 10*y ≤ a*y := mul_le_mul_of_nonneg_right ha ypos.le
  have h8 : 8/y ≤ 1 := (div_le_iff₀ ypos).mpr (by linarith only [hstart])
  have hbracket : y + 2 + (2 + 8/y) * (y/32 + 1/20) ≤ 1.25*y := by
    have hprod := mul_le_mul_of_nonneg_right (show 2 + 8/y ≤ 3 by linarith only [h8])
      (show 0 ≤ y/32 + 1/20 by positivity)
    linarith only [hprod, hstart]
  have hlin : (0.65625*y) * exp (-(0.65625*y)) ≤
      (0.65625*13.815510) * exp (-(0.65625*13.815510)) :=
    linear_antitone (by norm_num : 1 ≤ (0.65625 : ℝ)*13.815510)
      (by change 1 ≤ 0.65625*y; linarith only [hstart]) (by linarith only [hstart])
  have hlower : (y + 2 + (2 + 8/y) * (y/32 + 1/20)) * exp (-(2*a + 1)*y/32) < 0.0021 := calc
    _ ≤ (1.25*y) * exp (-(0.65625*y)) :=
      mul_le_mul hbracket (Real.exp_le_exp.mpr (by linarith only [hay])) (exp_pos _).le (by positivity)
    _ ≤ 1.25 * 13.815510 * exp (-(0.65625*13.815510)) := by linarith only [hlin]
    _ < 0.0021 := by dyadic_interval [prec := 30]
  let z := exp (a*y/16)
  have hs : y/2 ≤ a*y/16 := by linarith only [hay, ypos]
  have hz : 20 ≤ z := calc
    (20 : ℝ) ≤ exp 4 := by dyadic_interval [prec := 10]
    _ ≤ z := Real.exp_le_exp.mpr (by linarith only [hs, hstart])
  have hprefix : y + 2 ≤ 2*z := by
    dsimp [z]
    linarith only [hs, Real.add_one_le_exp (a*y/16)]
  have hprod := mul_le_mul hprefix (show 1 + z ≤ 2*z by linarith only [hz])
    (show 0 ≤ 1 + z by linarith only [hz]) (show 0 ≤ 2*z by linarith only [hz])
  have hquad : z^2 * exp (-z) ≤ (20 : ℝ)^2 * exp (-20) := by
    simpa only [div_one] using
      quadratic_antitone 1 (by norm_num) (by norm_num : 2*(1 : ℝ) ≤ 20)
        (by change 2*1 ≤ z; linarith only [hz]) hz
  have hupper : (y + 2) * (1 + z) * exp (-z) < 0.000004 := calc
    _ ≤ (2*z) * (2*z) * exp (-z) := mul_le_mul_of_nonneg_right hprod (exp_pos _).le
    _ ≤ 4 * (20 : ℝ)^2 * exp (-20) := by linarith only [hquad]
    _ < 0.000004 := by dyadic_interval [prec := 38]
  change _ + (y + 2) * (1 + z) * exp (-z) < _
  linarith only [hlower, hupper]

def cubeResidues : Finset ℕ := {7, 11, 19, 23, 31, 43, 47, 59}

theorem cube_residue_classes : ∀ r : Fin 60,
    (r.val % 4 = 3 ∧ r.val % 3 ≠ 0 ∧ r.val % 5 ≠ 0) ↔ r.val ∈ cubeResidues := by decide +kernel

theorem cube_period_rounding : ∀ r : Fin 60,
    15 * (1 + (cubeResidues.filter (· ≤ r.val)).card) ≤ 2 * r.val + 29 := by decide +kernel

theorem cube_weight_rounding : (0.969 : ℝ) < 1 - (89 / 100)^30 := by norm_num

theorem square_constant_rounding {m : ℝ} (hm : 0.9715 < m) : -2*m + 0.003 < -1.940 := by
  linarith only [hm]

theorem cube_offset_rounding : (1/2 : ℝ) + (2 - 9.69)/3 < -2 := by norm_num

theorem scaled_lt_neg_0817_of_display {q y v m : ℝ} (hy : log ((10 : ℝ)^6) ≤ y)
    (hv : v ≤ m) (hm : 0 ≤ m)
    (hdisplay : q ≤ y * (max v 0 - m) + 0.44 - 1.940 + remainder y) : q < -0.817 := by
  have hy₀ : 0 ≤ y := (show 0 ≤ (13.815510 : ℝ) by norm_num).trans (start_lower.le.trans hy)
  have hsign := mul_nonpos_of_nonneg_of_nonpos hy₀ (sub_nonpos.mpr (max_le hv hm))
  linarith only [hdisplay, hsign, remainder_lt_0683 hy]

theorem expRace_lt_of_large_display {a X m : ℝ} {V : ℝ → ℝ} (hX : (10 : ℝ)^6 ≤ X)
    (hm : 0 ≤ m) (hcrit : IsLUB (Set.range V) m)
    (hdisplay : (log X)^2 / sqrt X * Fujii.expRace a X ≤
      log X * (max (V (log X)) 0 - m) + 0.44 - 1.940 + remainder (log X)) :
    Fujii.expRace a X < -0.8 * sqrt X / (log X)^2 := by
  have hy := Real.log_le_log (by norm_num : 0 < (10 : ℝ)^6) hX
  have hs := Real.sqrt_pos_of_pos (lt_of_lt_of_le (by norm_num : 0 < (10 : ℝ)^6) hX)
  have hlog : 0 < log X := (show 0 < (13.815510 : ℝ) by norm_num).trans_le (start_lower.le.trans hy)
  have hscaled := scaled_lt_neg_0817_of_display hy (hcrit.1 (Set.mem_range_self _)) hm hdisplay
  apply (lt_div_iff₀ (sq_pos_of_pos hlog)).mpr
  rw [mul_comm (Fujii.expRace a X)]
  apply (div_lt_iff₀ hs).mp
  calc
    (log X)^2 * Fujii.expRace a X / sqrt X = (log X)^2 / sqrt X * Fujii.expRace a X := by ring
    _ < -0.817 := hscaled
    _ < -0.8 := by norm_num

end Fujii.LargeScaleArithmetic

end
