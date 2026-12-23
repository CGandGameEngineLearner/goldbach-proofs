import Conjectures.TriangleLogSaving.Mbr10.Shape
import Conjectures.TriangleLogSaving.Mbr19.Spectral

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real MeasureTheory Set MBarLog MBar AM110Seed
open AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
noncomputable section
namespace MBR

/-- The Lipschitz taper controls smearing even when the center is near an endpoint.
The estimate uses the pulse majorant from the community proof of MBR19. -/
theorem scaled_conv {X b y : ℝ} (hx : 0 < X) (hb : 0 ≤ b)
    (hy : 0 ≤ y) (hy' : y ≤ 3*X) :
    ‖(∫ s in X..2*X, (w (s/X) : ℂ) * phased b y s) -
       (cutw X y : ℂ) * (∫ s, phased b y s)‖ ≤ (1440*lb X+2880)/X := by
  have ha := phased_cont hb y
  have hc : Continuous fun s => (w (s/X) : ℂ) * phased b y s :=
    (Complex.continuous_ofReal.comp (w_cont.comp (continuous_id.div_const _))).mul ha
  have hd : Continuous fun s => (cutw X y : ℂ) * phased b y s :=
    continuous_const.mul ha
  have h1 :
      ‖(∫ s in X..2*X, (w (s/X) : ℂ) * phased b y s) -
       (cutw X y : ℂ) * (∫ s in X..2*X, phased b y s)‖ ≤ 720/X*(2*lb X) := by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub
      (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _)]
    have hq (s : ℝ) (hs : s ∈ Ioc X (2*X)) :
        ‖(w (s/X):ℂ) * phased b y s - (cutw X y:ℂ) * phased b y s‖ ≤
          720/X * |dif y s| := by
      rw [←sub_mul,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        dif,abs_mul,abs_of_nonneg (show 0 ≤ pulse y s by unfold pulse; positivity)]
      apply (mul_le_mul (cutw_lip hx ⟨hs.1.le,hs.2⟩ y) (phased_bound hb y s)
        (norm_nonneg _) (by positivity)).trans_eq
      unfold pulse lorentz
      ring
    apply (intervalIntegral.norm_integral_le_of_norm_le (by linarith : X ≤ 2*X)
      (Filter.Eventually.of_forall hq)
      ((continuous_const.mul (dif_cont y).abs).intervalIntegrable _ _)).trans
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (abs_dif_bound hx hy hy') (by positivity)
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((cutw X y : ℂ) *
    (∫ s in X..2*X, phased b y s)) _).trans
  rw [←mul_sub]
  have h2 := (mass_tail (by linarith : X ≤ 2*X) (cutw_nn X y) ha
    (phased_bound hb y)).trans (mul_le_mul_of_nonneg_left (pulse_mass hx y)
      (by norm_num : (0:ℝ) ≤ 6))
  exact (add_le_add h1 h2).trans_eq (by ring)

def actual (Z : ZetaZeroEnumeration) (b X s : ℝ) :=
  ∑ n ∈ posNum Z (3*X), plot b (-s) (Z.zero n)

theorem actual_cont (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis)
    {b : ℝ} (hb : 0 ≤ b) (X : ℝ) : Continuous (actual Z b X) := by
  unfold actual
  apply continuous_finsetSum
  intro n _
  have h (s : ℝ) : plot b (-s) (Z.zero n) = hcap b ((Z.zero n).im-s) := by
    rw [←plot_crit,critPt_eta (root_re rh (Z.mem_strip n))]
  simp_rw [h]
  exact (hcap_cont hb).comp (continuous_const.sub continuous_id)

def smeared (Z : ZetaZeroEnumeration) (X x : ℝ) :=
  ∫ s in X..2*X, kernel X x s * actual Z (log x) X s

def mainScale (x : ℝ) := 2*π*(1-x⁻¹)

theorem smeared_eq (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis)
    (X : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    smeared Z X x = ∑ n ∈ posNum Z (3*X),
      ∫ s in X..2*X, (w (s/X) : ℂ) * phased (log x) (Z.zero n).im s := by
  have h (s : ℝ) (n : ℕ) :
      kernel X x s * plot (log x) (-s) (Z.zero n) =
      (w (s/X) : ℂ) * phased (log x) (Z.zero n).im s := by
    rw [kernel,phased,←plot_crit,critPt_eta (root_re rh (Z.mem_strip n)),mul_assoc]
  unfold smeared actual
  simp_rw [Finset.mul_sum,h]
  exact intervalIntegral.integral_finsetSum fun n _ =>
    ((Complex.continuous_ofReal.comp (w_cont.comp (continuous_id.div_const X))).mul
      (phased_cont (log_nonneg hx) (Z.zero n).im)).intervalIntegrable _ _

theorem smeared_bound (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X x : ℝ, 1 ≤ X → 1 ≤ x →
      ‖smeared Z X x - (mainScale x:ℂ)*zsum rh X x‖ ≤ C*(L X)^2 := by
  obtain ⟨B,hB,hb⟩ := card_bound Z rh
  refine ⟨B*18000,by positivity,?_⟩
  intro X x hX hx
  have hX0 : 0 < X := by linarith
  have hx0 : 0 < x := by linarith
  have hL := L_pos hX
  rw [smeared_eq Z rh X hx,zsum_eq Z rh,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hterm (n : ℕ) (hn : n ∈ posNum Z (3*X)) :
      ‖(∫ s in X..2*X, (w (s/X) : ℂ) * phased (log x) (Z.zero n).im s) -
        (mainScale x:ℂ)*((cutw X (Z.zero n).im:ℂ)*wave (log x) (Z.zero n).im)‖ ≤
        18000*L X/X := by
    obtain ⟨h,h'⟩ := (mem_posNum_iff Z (3*X) n).mp hn
    have ha := scaled_conv hX0 (log_nonneg hx) h.le h'
    rw [phased_mass (log_nonneg hx),Real.exp_neg,Real.exp_log hx0] at ha
    rw [mainScale,Complex.ofReal_mul,show ((2*π:ℝ):ℂ) * ((1-x⁻¹:ℝ):ℂ) *
      ((cutw X (Z.zero n).im:ℂ)*wave (log x) (Z.zero n).im) =
      (cutw X (Z.zero n).im:ℂ)*(((2*π:ℝ):ℂ) * ((1-x⁻¹:ℝ):ℂ) *
      wave (log x) (Z.zero n).im) by ring]
    exact ha.trans (div_le_div_of_nonneg_right (by linarith [L_one hX,lb_bound hX]) hX0.le)
  apply (Finset.sum_le_sum hterm).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (hb X hX) (by positivity : 0 ≤ 18000*L X/X)).trans_eq
  field_simp

end MBR
end
