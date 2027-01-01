import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP3Cauchy

open MeasureTheory Filter Topology
open scoped Classical

namespace GeoMovingDisc

open GeoFreeBdy GeoFreeBdy.IntReg

private lemma dx_sub_fpm {f g : ℂ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℂ) :
    dx (fun w => f w - g w) z = dx f z - dx g z :=
  deriv_sub (hasDerivAt_x_comp (hf z)).differentiableAt (hasDerivAt_x_comp (hg z)).differentiableAt

private lemma dy_sub_fpm {f g : ℂ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℂ) :
    dy (fun w => f w - g w) z = dy f z - dy g z :=
  deriv_sub (hasDerivAt_y_comp (hf z)).differentiableAt (hasDerivAt_y_comp (hg z)).differentiableAt

/-- Auxiliary smooth amplitude-cutoff holomorphic approximant `F_+`. -/
noncomputable def mp3Fp (P_g : ℂ → ℂ) (us : ℂ → ℝ) (w : ℂ) : ℂ :=
  if ‖P_g w‖ ^ 2 ≤ 1 / 16 then 0 else
    ((ampCut (‖P_g w‖ ^ 2) / ‖P_g w‖ * Real.exp (us w) : ℝ) : ℂ) * P_g w

/-- Auxiliary smooth amplitude-cutoff holomorphic approximant `F_-`. -/
noncomputable def mp3Fm (P_g : ℂ → ℂ) (us : ℂ → ℝ) (w : ℂ) : ℂ :=
  if ‖P_g w‖ ^ 2 ≤ 1 / 16 then 0 else
    ((ampCut (‖P_g w‖ ^ 2) / ‖P_g w‖ * Real.exp (-us w) : ℝ) : ℂ) * starRingEnd ℂ (P_g w)

lemma contDiff_mp3Fp {P_g : ℂ → ℂ} {us : ℂ → ℝ}
    (hPg : ContDiff ℝ smTop P_g) (hus : ContDiff ℝ smTop us) :
    ContDiff ℝ smTop (mp3Fp P_g us) := by
  have hns : ContDiff ℝ smTop (fun q => ‖P_g q‖ ^ 2) := by
    have heq : (fun q => ‖P_g q‖ ^ 2) = fun q => (P_g q).re ^ 2 + (P_g q).im ^ 2 :=
      funext fun q => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]; exact ((Complex.reCLM.contDiff.comp hPg).pow 2).add ((Complex.imCLM.contDiff.comp hPg).pow 2)
  refine contDiff_iff_contDiffAt.mpr fun w => ?_
  by_cases h0 : ‖P_g w‖ ^ 2 < 1 / 9
  · have hev : mp3Fp P_g us =ᶠ[𝓝 w] fun _ => 0 :=
      Filter.eventually_of_mem ((isOpen_lt hns.continuous (continuous_const (y := (1 / 9 : ℝ)))).mem_nhds h0) fun q hq => by
        dsimp [mp3Fp]; by_cases hle : ‖P_g q‖ ^ 2 ≤ 1 / 16
        · exact ite_eq_left hle
        · have hlt : ‖P_g q‖ ^ 2 < 1 / 9 := hq
          rw [ite_eq_right hle, ampCut_zero_of_le hlt.le]; simp
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hpos : 0 < ‖P_g w‖ ^ 2 := lt_of_lt_of_le (by norm_num) (not_lt.mp h0)
    have hgt : 1 / 16 < ‖P_g w‖ ^ 2 := lt_of_lt_of_le (by norm_num) (not_lt.mp h0)
    have hsq_cd : ContDiffAt ℝ smTop (fun q => ‖P_g q‖) w := by
      have heq : (fun q => ‖P_g q‖) = fun q => Real.sqrt (‖P_g q‖ ^ 2) :=
        funext fun q => (Real.sqrt_sq (norm_nonneg _)).symm
      rw [heq]
      have hs : ContDiffAt ℝ smTop Real.sqrt (‖P_g w‖ ^ 2) := by
        change ContDiffAt ℝ (⊤ : ℕ∞) Real.sqrt _; exact contDiffAt_infty.mpr fun _ => Real.contDiffAt_sqrt hpos.ne'
      exact hs.comp w hns.contDiffAt
    have hne : ‖P_g w‖ ≠ 0 := by nlinarith only [hpos, norm_nonneg (P_g w)]
    have hev : mp3Fp P_g us =ᶠ[𝓝 w] fun q =>
        ((ampCut (‖P_g q‖ ^ 2) / ‖P_g q‖ * Real.exp (us q) : ℝ) : ℂ) * P_g q :=
      Filter.eventually_of_mem ((isOpen_lt (continuous_const (y := (1 / 16 : ℝ))) hns.continuous).mem_nhds hgt) fun q hq => by
        dsimp [mp3Fp]; exact ite_eq_right (not_le.mpr hq)
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp w
      ((((contDiff_ampCut.comp hns).contDiffAt.div hsq_cd hne)).mul
        (Real.contDiff_exp.comp hus).contDiffAt)).mul hPg.contDiffAt).congr_of_eventuallyEq hev

lemma contDiff_mp3Fm {P_g : ℂ → ℂ} {us : ℂ → ℝ}
    (hPg : ContDiff ℝ smTop P_g) (hus : ContDiff ℝ smTop us) :
    ContDiff ℝ smTop (mp3Fm P_g us) := by
  have hns : ContDiff ℝ smTop (fun q => ‖P_g q‖ ^ 2) := by
    have heq : (fun q => ‖P_g q‖ ^ 2) = fun q => (P_g q).re ^ 2 + (P_g q).im ^ 2 :=
      funext fun q => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]; exact ((Complex.reCLM.contDiff.comp hPg).pow 2).add ((Complex.imCLM.contDiff.comp hPg).pow 2)
  refine contDiff_iff_contDiffAt.mpr fun w => ?_
  by_cases h0 : ‖P_g w‖ ^ 2 < 1 / 9
  · have hev : mp3Fm P_g us =ᶠ[𝓝 w] fun _ => 0 :=
      Filter.eventually_of_mem ((isOpen_lt hns.continuous (continuous_const (y := (1 / 9 : ℝ)))).mem_nhds h0) fun q hq => by
        dsimp [mp3Fm]; by_cases hle : ‖P_g q‖ ^ 2 ≤ 1 / 16
        · exact ite_eq_left hle
        · have hlt : ‖P_g q‖ ^ 2 < 1 / 9 := hq
          rw [ite_eq_right hle, ampCut_zero_of_le hlt.le]; simp
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hpos : 0 < ‖P_g w‖ ^ 2 := lt_of_lt_of_le (by norm_num) (not_lt.mp h0)
    have hgt : 1 / 16 < ‖P_g w‖ ^ 2 := lt_of_lt_of_le (by norm_num) (not_lt.mp h0)
    have hsq_cd : ContDiffAt ℝ smTop (fun q => ‖P_g q‖) w := by
      have heq : (fun q => ‖P_g q‖) = fun q => Real.sqrt (‖P_g q‖ ^ 2) :=
        funext fun q => (Real.sqrt_sq (norm_nonneg _)).symm
      rw [heq]
      have hs : ContDiffAt ℝ smTop Real.sqrt (‖P_g w‖ ^ 2) := by
        change ContDiffAt ℝ (⊤ : ℕ∞) Real.sqrt _; exact contDiffAt_infty.mpr fun _ => Real.contDiffAt_sqrt hpos.ne'
      exact hs.comp w hns.contDiffAt
    have hne : ‖P_g w‖ ≠ 0 := by nlinarith only [hpos, norm_nonneg (P_g w)]
    have hev : mp3Fm P_g us =ᶠ[𝓝 w] fun q =>
        ((ampCut (‖P_g q‖ ^ 2) / ‖P_g q‖ * Real.exp (-us q) : ℝ) : ℂ) * starRingEnd ℂ (P_g q) :=
      Filter.eventually_of_mem ((isOpen_lt (continuous_const (y := (1 / 16 : ℝ))) hns.continuous).mem_nhds hgt) fun q hq => by
        dsimp [mp3Fm]; exact ite_eq_right (not_le.mpr hq)
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp w
      ((((contDiff_ampCut.comp hns).contDiffAt.div hsq_cd hne)).mul
        (Real.contDiff_exp.comp hus.neg).contDiffAt)).mul (Complex.conjCLE.contDiff.comp hPg).contDiffAt).congr_of_eventuallyEq hev

lemma norm_mp3Fp_le_exp (P_g : ℂ → ℂ) (us : ℂ → ℝ) (w : ℂ) :
    ‖mp3Fp P_g us w‖ ≤ Real.exp (us w) := by
  dsimp [mp3Fp]; split_ifs with hle; · simp; positivity
  have hpos : 0 < ‖P_g w‖ := by nlinarith only [not_le.mp hle, norm_nonneg (P_g w)]
  rw [norm_mul, Complex.norm_of_nonneg (by have := (ampCut_mem_Icc (‖P_g w‖ ^ 2)).1; positivity),
      show ampCut (‖P_g w‖ ^ 2) / ‖P_g w‖ * Real.exp (us w) * ‖P_g w‖ =
        ampCut (‖P_g w‖ ^ 2) * Real.exp (us w) by field_simp [hpos.ne']]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (ampCut_mem_Icc _).2

lemma norm_mp3Fm_le_exp (P_g : ℂ → ℂ) (us : ℂ → ℝ) (w : ℂ) :
    ‖mp3Fm P_g us w‖ ≤ Real.exp (-us w) := by
  dsimp [mp3Fm]; split_ifs with hle; · simp; positivity
  have hpos : 0 < ‖P_g w‖ := by nlinarith only [not_le.mp hle, norm_nonneg (P_g w)]
  rw [norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (by have := (ampCut_mem_Icc (‖P_g w‖ ^ 2)).1; positivity),
      show ampCut (‖P_g w‖ ^ 2) / ‖P_g w‖ * Real.exp (-us w) * ‖P_g w‖ =
        ampCut (‖P_g w‖ ^ 2) * Real.exp (-us w) by field_simp [hpos.ne']]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (ampCut_mem_Icc _).2

lemma mp3Fp_mul_mp3Fm (P_g : ℂ → ℂ) (us : ℂ → ℝ) (w : ℂ) :
    mp3Fp P_g us w * mp3Fm P_g us w = ((ampCut (‖P_g w‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  by_cases h0 : ‖P_g w‖ ^ 2 ≤ 1 / 9
  · dsimp [mp3Fp, mp3Fm]; rw [ampCut_zero_of_le h0]; split_ifs <;> simp
  · have hgt : 1 / 16 < ‖P_g w‖ ^ 2 := lt_of_lt_of_le (by norm_num) (not_le.mp h0).le
    have hpos : 0 < ‖P_g w‖ := by nlinarith only [hgt, norm_nonneg (P_g w)]
    dsimp [mp3Fp, mp3Fm]; rw [ite_eq_right (not_le.mpr hgt), ite_eq_right (not_le.mpr hgt)]
    have hpp : P_g w * starRingEnd ℂ (P_g w) = ((‖P_g w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc (((ampCut (‖P_g w‖ ^ 2) / ‖P_g w‖ * Real.exp (us w) : ℝ) : ℂ) * P_g w) *
          (((ampCut (‖P_g w‖ ^ 2) / ‖P_g w‖ * Real.exp (-us w) : ℝ) : ℂ) * starRingEnd ℂ (P_g w))
        = ((ampCut (‖P_g w‖ ^ 2) / ‖P_g w‖) ^ 2 * (Real.exp (us w) * Real.exp (-us w)) : ℝ) *
          (P_g w * starRingEnd ℂ (P_g w)) := by push_cast; ring
      _ = ((ampCut (‖P_g w‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, hpp]; push_cast
          field_simp [hpos.ne']

/-- Pointwise exact `∂̄` bound for both `mp3Fp` and `mp3Fm` at `w`. -/
lemma mp3_dbar_pt {P_g : ℂ → ℂ} {us Bs g₁ g₂ : ℂ → ℝ} {C_a m M_D rX rY : ℝ} {w : ℂ}
    (hCa_pos : 0 < C_a) (hCa : ∀ t, |deriv ampCut t| ≤ C_a)
    (hm_pos : 0 < m) (hm_def : m = Real.exp (M_D / 2))
    (hrX : 0 ≤ rX) (hrY : 0 ≤ rY)
    (hPg : ContDiff ℝ smTop P_g) (hus : ContDiff ℝ smTop us)
    (hP_le1 : ‖P_g w‖ ≤ 1) (hus_bd : |us w| ≤ M_D / 2 + 2)
    (hXn : ‖deriv (fun t : ℝ => P_g (w + (t : ℂ))) 0 - Complex.I * (g₁ w : ℂ) * P_g w‖ = rX)
    (hYn : ‖deriv (fun t : ℝ => P_g (w + Complex.I * (t : ℂ))) 0 - Complex.I * (g₂ w : ℂ) * P_g w‖ = rY)
    (hBx : dx Bs w = -(starRingEnd ℂ (P_g w) * (deriv (fun t : ℝ => P_g (w + Complex.I * (t : ℂ))) 0 - Complex.I * (g₂ w : ℂ) * P_g w)).im)
    (hBy : dy Bs w = (starRingEnd ℂ (P_g w) * (deriv (fun t : ℝ => P_g (w + (t : ℂ))) 0 - Complex.I * (g₁ w : ℂ) * P_g w)).im)
    (hux : dx us w = g₂ w - dx Bs w)
    (huy : dy us w = -g₁ w - dy Bs w) :
    ‖deriv (fun t : ℝ => mp3Fp P_g us (w + (t : ℂ))) 0 +
      Complex.I * deriv (fun t : ℝ => mp3Fp P_g us (w + Complex.I * (t : ℂ))) 0‖ ≤
      Real.exp 2 * m * (if ‖P_g w‖ ^ 2 ≤ 1 / 4 then (12 * C_a + 16) * (rX + rY + 2) * (1 - ‖P_g w‖ ^ 2)
        else 4 * (1 - ‖P_g w‖ ^ 2) * (rX + rY)) ∧
    ‖deriv (fun t : ℝ => mp3Fm P_g us (w + (t : ℂ))) 0 +
      Complex.I * deriv (fun t : ℝ => mp3Fm P_g us (w + Complex.I * (t : ℂ))) 0‖ ≤
      Real.exp 2 * m * (if ‖P_g w‖ ^ 2 ≤ 1 / 4 then (12 * C_a + 16) * (rX + rY + 2) * (1 - ‖P_g w‖ ^ 2)
        else 4 * (1 - ‖P_g w‖ ^ 2) * (rX + rY)) := by
  have h1f_nn : 0 ≤ 1 - ‖P_g w‖ ^ 2 := by nlinarith only [hP_le1, norm_nonneg (P_g w)]
  have he_p : Real.exp (us w) ≤ Real.exp 2 * m := by
    rw [hm_def, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hus_bd).2])
  have he_m : Real.exp (-us w) ≤ Real.exp 2 * m := by
    rw [hm_def, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hus_bd).1])
  let a : ℂ → ℝ := fun q => (P_g q).re
  let b : ℂ → ℝ := fun q => (P_g q).im
  have ha_cd : ContDiff ℝ smTop a := Complex.reCLM.contDiff.comp hPg
  have hb_cd : ContDiff ℝ smTop b := Complex.imCLM.contDiff.comp hPg
  have hns_eq : ∀ q, ‖P_g q‖ ^ 2 = a q ^ 2 + b q ^ 2 := fun q => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [a, b, sq]
  have hns_c : Continuous (fun q => ‖P_g q‖ ^ 2) := hPg.continuous.norm.pow 2
  have htx : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
    have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
    simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
  have hty : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
    have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
    simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
  by_cases hzero : ‖P_g w‖ ^ 2 < 1 / 9
  · have hnb : mp3Fp P_g us =ᶠ[𝓝 w] fun _ => 0 :=
      Filter.eventually_of_mem ((isOpen_lt hns_c (continuous_const (y := (1 / 9 : ℝ)))).mem_nhds hzero) fun q hq => by
        dsimp [mp3Fp]; by_cases hle : ‖P_g q‖ ^ 2 ≤ 1 / 16
        · exact ite_eq_left hle
        · have hlt : ‖P_g q‖ ^ 2 < 1 / 9 := hq
          rw [ite_eq_right hle, ampCut_zero_of_le hlt.le]; simp
    have hnb' : mp3Fm P_g us =ᶠ[𝓝 w] fun _ => 0 :=
      Filter.eventually_of_mem ((isOpen_lt hns_c (continuous_const (y := (1 / 9 : ℝ)))).mem_nhds hzero) fun q hq => by
        dsimp [mp3Fm]; by_cases hle : ‖P_g q‖ ^ 2 ≤ 1 / 16
        · exact ite_eq_left hle
        · have hlt : ‖P_g q‖ ^ 2 < 1 / 9 := hq
          rw [ite_eq_right hle, ampCut_zero_of_le hlt.le]; simp
    have hfp_x : deriv (fun t : ℝ => mp3Fp P_g us (w + (t : ℂ))) 0 = 0 :=
      (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hnb htx)).trans (deriv_const 0 0)
    have hfp_y : deriv (fun t : ℝ => mp3Fp P_g us (w + Complex.I * (t : ℂ))) 0 = 0 :=
      (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hnb hty)).trans (deriv_const 0 0)
    have hfm_x : deriv (fun t : ℝ => mp3Fm P_g us (w + (t : ℂ))) 0 = 0 :=
      (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hnb' htx)).trans (deriv_const 0 0)
    have hfm_y : deriv (fun t : ℝ => mp3Fm P_g us (w + Complex.I * (t : ℂ))) 0 = 0 :=
      (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hnb' hty)).trans (deriv_const 0 0)
    rw [hfp_x, hfp_y, hfm_x, hfm_y]
    simp only [mul_zero, add_zero, norm_zero]
    exact ⟨by split_ifs <;> positivity, by split_ifs <;> positivity⟩
  have hf2_lo : 1 / 9 ≤ ‖P_g w‖ ^ 2 := not_lt.mp hzero
  have hf_lo : 1 / 3 ≤ ‖P_g w‖ := by nlinarith only [hf2_lo, norm_nonneg (P_g w)]
  have hf_pos : 0 < ‖P_g w‖ := by linarith only [hf_lo]
  have hgt16 : 1 / 16 < ‖P_g w‖ ^ 2 := by linarith only [hf2_lo]
  have hax_d := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_x_comp (ha_cd.differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv (ha_cd.differentiable smTop_ne_zero w)).symm)
  have hbx_d := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_x_comp (hb_cd.differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv (hb_cd.differentiable smTop_ne_zero w)).symm)
  have hay_d := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_y_comp (ha_cd.differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv (ha_cd.differentiable smTop_ne_zero w)).symm)
  have hby_d := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_y_comp (hb_cd.differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv (hb_cd.differentiable smTop_ne_zero w)).symm)
  have hPg_dx : deriv (fun t : ℝ => P_g (w + (t : ℂ))) 0 = (dx a w : ℂ) + Complex.I * (dx b w : ℂ) := by
    have heq : (fun t : ℝ => P_g (w + (t : ℂ))) = fun t : ℝ => (a (w + (t : ℂ)) : ℂ) + Complex.I * (b (w + (t : ℂ)) : ℂ) :=
      funext fun t => by apply Complex.ext <;> simp [a, b]
    rw [heq]; exact (hax_d.add (hbx_d.const_mul Complex.I)).deriv
  have hPg_dy : deriv (fun t : ℝ => P_g (w + Complex.I * (t : ℂ))) 0 = (dy a w : ℂ) + Complex.I * (dy b w : ℂ) := by
    have heq : (fun t : ℝ => P_g (w + Complex.I * (t : ℂ))) = fun t : ℝ => (a (w + Complex.I * (t : ℂ)) : ℂ) + Complex.I * (b (w + Complex.I * (t : ℂ)) : ℂ) :=
      funext fun t => by apply Complex.ext <;> simp [a, b]
    rw [heq]; exact (hay_d.add (hby_d.const_mul Complex.I)).deriv
  have hBx_ab : dx Bs w = -(a w * dy b w - b w * dy a w - g₂ w * (a w ^ 2 + b w ^ 2)) := by
    rw [hBx, hPg_dy]; simp [a, b, Complex.mul_im]; ring
  have hBy_ab : dy Bs w = a w * dx b w - b w * dx a w - g₁ w * (a w ^ 2 + b w ^ 2) := by
    rw [hBy, hPg_dx]; simp [a, b, Complex.mul_im]; ring
  have hgrad_f2 : |2 * (a w * dx a w + b w * dx b w)| ≤ 2 * ‖P_g w‖ * rX ∧
      |2 * (a w * dy a w + b w * dy b w)| ≤ 2 * ‖P_g w‖ * rY := by
    have hx_re : a w * dx a w + b w * dx b w =
        (starRingEnd ℂ (P_g w) * (deriv (fun t : ℝ => P_g (w + (t : ℂ))) 0 - Complex.I * (g₁ w : ℂ) * P_g w)).re := by
      rw [hPg_dx]; simp [a, b, Complex.mul_re]; ring
    have hy_re : a w * dy a w + b w * dy b w =
        (starRingEnd ℂ (P_g w) * (deriv (fun t : ℝ => P_g (w + Complex.I * (t : ℂ))) 0 - Complex.I * (g₂ w : ℂ) * P_g w)).re := by
      rw [hPg_dy]; simp [a, b, Complex.mul_re]; ring
    constructor
    · rw [hx_re, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hle := Complex.abs_re_le_norm (starRingEnd ℂ (P_g w) * (deriv (fun t : ℝ => P_g (w + (t : ℂ))) 0 - Complex.I * (g₁ w : ℂ) * P_g w))
      rw [norm_mul, Complex.norm_conj, hXn] at hle; linarith only [hle]
    · rw [hy_re, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hle := Complex.abs_re_le_norm (starRingEnd ℂ (P_g w) * (deriv (fun t : ℝ => P_g (w + Complex.I * (t : ℂ))) 0 - Complex.I * (g₂ w : ℂ) * P_g w))
      rw [norm_mul, Complex.norm_conj, hYn] at hle; linarith only [hle]
  have hgrad_B : |dx Bs w| ≤ rY ∧ |dy Bs w| ≤ rX := by
    constructor
    · rw [hBx, abs_neg]
      exact (Complex.abs_im_le_norm _).trans (by rw [norm_mul, Complex.norm_conj, hYn]; exact mul_le_of_le_one_left hrY hP_le1)
    · rw [hBy]
      exact (Complex.abs_im_le_norm _).trans (by rw [norm_mul, Complex.norm_conj, hXn]; exact mul_le_of_le_one_left hrX hP_le1)
  let f2 := a w ^ 2 + b w ^ 2
  have hf2_eq : f2 = ‖P_g w‖ ^ 2 := (hns_eq w).symm
  have hf2_pos : 0 < f2 := by rw [hf2_eq]; positivity
  have hf2_x : HasDerivAt (fun t : ℝ => a (w + (t : ℂ)) ^ 2 + b (w + (t : ℂ)) ^ 2) (2 * (a w * dx a w + b w * dx b w)) 0 := by
    have h1 := ((hasDerivAt_x_comp (ha_cd.differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv (ha_cd.differentiable smTop_ne_zero w)).symm).pow 2
    have h2 := ((hasDerivAt_x_comp (hb_cd.differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv (hb_cd.differentiable smTop_ne_zero w)).symm).pow 2
    exact (h1.add h2).congr_deriv (by simp only [Complex.ofReal_zero, add_zero, Nat.cast_ofNat]; ring)
  have hf2_y : HasDerivAt (fun t : ℝ => a (w + Complex.I * (t : ℂ)) ^ 2 + b (w + Complex.I * (t : ℂ)) ^ 2) (2 * (a w * dy a w + b w * dy b w)) 0 := by
    have h1 := ((hasDerivAt_y_comp (ha_cd.differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv (ha_cd.differentiable smTop_ne_zero w)).symm).pow 2
    have h2 := ((hasDerivAt_y_comp (hb_cd.differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv (hb_cd.differentiable smTop_ne_zero w)).symm).pow 2
    exact (h1.add h2).congr_deriv (by simp only [Complex.ofReal_zero, mul_zero, add_zero, Nat.cast_ofNat]; ring)
  have hrp1 : f2 ^ (-(1 / 2 : ℝ)) = (‖P_g w‖)⁻¹ := by
    rw [hf2_eq, Real.rpow_neg (by positivity), ← Real.rpow_natCast ‖P_g w‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  have hfac_n : f2 ^ (-(3 / 2 : ℝ)) = (‖P_g w‖ ^ 3)⁻¹ := by
    rw [hf2_eq, Real.rpow_neg (by positivity), ← Real.rpow_natCast ‖P_g w‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  let α_d := deriv ampCut f2
  have hcalc_pm : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
      let G : ℂ → ℂ := fun q => if ‖P_g q‖ ^ 2 ≤ 1 / 16 then 0 else
        ((ampCut (‖P_g q‖ ^ 2) / ‖P_g q‖ * Real.exp (σ * us q) : ℝ) : ℂ) *
          (if σ = 1 then P_g q else starRingEnd ℂ (P_g q))
      ‖deriv (fun t : ℝ => G (w + (t : ℂ))) 0 + Complex.I * deriv (fun t : ℝ => G (w + Complex.I * (t : ℂ))) 0‖ ≤
        Real.exp 2 * m * (if ‖P_g w‖ ^ 2 ≤ 1 / 4 then (12 * C_a + 16) * (rX + rY + 2) * (1 - ‖P_g w‖ ^ 2)
          else 4 * (1 - ‖P_g w‖ ^ 2) * (rX + rY)) := by
    intro σ hσ G
    have hG_ev : G =ᶠ[𝓝 w] fun q =>
        ((ampCut (a q ^ 2 + b q ^ 2) * (a q ^ 2 + b q ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (σ * us q) : ℝ) : ℂ) *
          (if σ = 1 then P_g q else starRingEnd ℂ (P_g q)) :=
      Filter.eventually_of_mem ((isOpen_lt (continuous_const (y := (1 / 16 : ℝ))) hns_c).mem_nhds hgt16) fun q hq => by
        dsimp [G]; rw [ite_eq_right (not_le.mpr hq)]; congr 1; congr 1; congr 1
        rw [← hns_eq q, Real.rpow_neg (by positivity),
            ← Real.rpow_natCast ‖P_g q‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        norm_num; rw [div_eq_mul_inv]
    have hsc_x : HasDerivAt (fun t : ℝ => ampCut (a (w + (t : ℂ)) ^ 2 + b (w + (t : ℂ)) ^ 2) *
        (a (w + (t : ℂ)) ^ 2 + b (w + (t : ℂ)) ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (σ * us (w + (t : ℂ))))
        ((α_d * (2 * (a w * dx a w + b w * dx b w)) * (‖P_g w‖)⁻¹ +
          ampCut f2 * (-(1 / 2) * (‖P_g w‖ ^ 3)⁻¹ * (2 * (a w * dx a w + b w * dx b w))) +
          ampCut f2 * (‖P_g w‖)⁻¹ * (σ * dx us w)) * Real.exp (σ * us w)) 0 := by
      have hc1 := (contDiff_ampCut.differentiable smTop_ne_zero _).hasDerivAt.comp 0 hf2_x
      have hc2 := (Real.hasDerivAt_rpow_const (Or.inl (by simpa only [Complex.ofReal_zero, add_zero] using hf2_pos.ne')) (p := -(1 / 2 : ℝ))).comp 0 hf2_x
      have hc3 := (((hasDerivAt_x_comp (hus.differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv (hus.differentiable smTop_ne_zero w)).symm).const_mul σ).exp
      exact ((hc1.mul hc2).mul hc3).congr_deriv (by
        simp only [Function.comp_apply, Pi.mul_apply, Complex.ofReal_zero, add_zero]
        rw [show a w ^ 2 + b w ^ 2 = f2 from rfl, hrp1, show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num, hfac_n]
        dsimp [α_d]; ring)
    have hsc_y : HasDerivAt (fun t : ℝ => ampCut (a (w + Complex.I * (t : ℂ)) ^ 2 + b (w + Complex.I * (t : ℂ)) ^ 2) *
        (a (w + Complex.I * (t : ℂ)) ^ 2 + b (w + Complex.I * (t : ℂ)) ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (σ * us (w + Complex.I * (t : ℂ))))
        ((α_d * (2 * (a w * dy a w + b w * dy b w)) * (‖P_g w‖)⁻¹ +
          ampCut f2 * (-(1 / 2) * (‖P_g w‖ ^ 3)⁻¹ * (2 * (a w * dy a w + b w * dy b w))) +
          ampCut f2 * (‖P_g w‖)⁻¹ * (σ * dy us w)) * Real.exp (σ * us w)) 0 := by
      have hc1 := (contDiff_ampCut.differentiable smTop_ne_zero _).hasDerivAt.comp 0 hf2_y
      have hc2 := (Real.hasDerivAt_rpow_const (Or.inl (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hf2_pos.ne')) (p := -(1 / 2 : ℝ))).comp 0 hf2_y
      have hc3 := (((hasDerivAt_y_comp (hus.differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv (hus.differentiable smTop_ne_zero w)).symm).const_mul σ).exp
      exact ((hc1.mul hc2).mul hc3).congr_deriv (by
        simp only [Function.comp_apply, Pi.mul_apply, Complex.ofReal_zero, mul_zero, add_zero]
        rw [show a w ^ 2 + b w ^ 2 = f2 from rfl, hrp1, show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num, hfac_n]
        dsimp [α_d]; ring)
    let Qw : ℂ := if σ = 1 then P_g w else starRingEnd ℂ (P_g w)
    have hQw_n : ‖Qw‖ = ‖P_g w‖ := by dsimp [Qw]; split_ifs <;> simp
    have he_σ : Real.exp (σ * us w) ≤ Real.exp 2 * m := by
      rcases hσ with rfl | rfl <;> [simpa using he_p; simpa using he_m]
    have hfn : (‖P_g w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf_pos.ne'
    have hf2c : (f2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf2_pos.ne'
    have hfsq3 : ((‖P_g w‖ ^ 3 : ℝ) : ℂ) = ((‖P_g w‖ : ℝ) : ℂ) * (f2 : ℂ) := by
      rw [hf2_eq]; push_cast; ring
    have hmain_id : deriv (fun t : ℝ => G (w + (t : ℂ))) 0 + Complex.I * deriv (fun t : ℝ => G (w + Complex.I * (t : ℂ))) 0 =
        ((Real.exp (σ * us w) : ℝ) : ℂ) * Qw * (‖P_g w‖)⁻¹ *
          (((α_d * (2 * (a w * dx a w + b w * dx b w)) : ℝ) : ℂ) +
            Complex.I * ((α_d * (2 * (a w * dy a w + b w * dy b w)) : ℝ) : ℂ)) +
        ((Real.exp (σ * us w) * ampCut f2 : ℝ) : ℂ) * (Qw / ((‖P_g w‖ : ℝ) : ℂ)) *
          ((σ * (1 - f2) / f2 : ℝ) : ℂ) * ((dx Bs w : ℂ) + Complex.I * (dy Bs w : ℂ)) := by
      rw [show deriv (fun t : ℝ => G (w + (t : ℂ))) 0 = deriv (fun t : ℝ => ((ampCut (a (w + (t : ℂ)) ^ 2 + b (w + (t : ℂ)) ^ 2) * (a (w + (t : ℂ)) ^ 2 + b (w + (t : ℂ)) ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (σ * us (w + (t : ℂ))) : ℝ) : ℂ) * (if σ = 1 then P_g (w + (t : ℂ)) else starRingEnd ℂ (P_g (w + (t : ℂ))))) 0 from Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hG_ev htx),
          show deriv (fun t : ℝ => G (w + Complex.I * (t : ℂ))) 0 = deriv (fun t : ℝ => ((ampCut (a (w + Complex.I * (t : ℂ)) ^ 2 + b (w + Complex.I * (t : ℂ)) ^ 2) * (a (w + Complex.I * (t : ℂ)) ^ 2 + b (w + Complex.I * (t : ℂ)) ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (σ * us (w + Complex.I * (t : ℂ))) : ℝ) : ℂ) * (if σ = 1 then P_g (w + Complex.I * (t : ℂ)) else starRingEnd ℂ (P_g (w + Complex.I * (t : ℂ))))) 0 from Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hG_ev hty)]
      have hscx_c := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hsc_x
      have hscy_c := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hsc_y
      rcases hσ with rfl | rfl
      · have hQx : HasDerivAt (fun t : ℝ => P_g (w + (t : ℂ))) ((dx a w : ℂ) + Complex.I * (dx b w : ℂ)) 0 := by
          have heq : (fun t : ℝ => P_g (w + (t : ℂ))) = fun t : ℝ => (a (w + (t : ℂ)) : ℂ) + Complex.I * (b (w + (t : ℂ)) : ℂ) :=
            funext fun t => by apply Complex.ext <;> simp [a, b]
          rw [heq]; exact hax_d.add (hbx_d.const_mul Complex.I)
        have hQy : HasDerivAt (fun t : ℝ => P_g (w + Complex.I * (t : ℂ))) ((dy a w : ℂ) + Complex.I * (dy b w : ℂ)) 0 := by
          have heq : (fun t : ℝ => P_g (w + Complex.I * (t : ℂ))) = fun t : ℝ => (a (w + Complex.I * (t : ℂ)) : ℂ) + Complex.I * (b (w + Complex.I * (t : ℂ)) : ℂ) :=
            funext fun t => by apply Complex.ext <;> simp [a, b]
          rw [heq]; exact hay_d.add (hby_d.const_mul Complex.I)
        simp only [↓reduceIte, Qw]
        have hdxG : deriv (fun t : ℝ => ((ampCut (a (w + (t : ℂ)) ^ 2 + b (w + (t : ℂ)) ^ 2) * (a (w + (t : ℂ)) ^ 2 + b (w + (t : ℂ)) ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (1 * us (w + (t : ℂ))) : ℝ) : ℂ) * P_g (w + (t : ℂ))) 0 =
            (Complex.ofRealCLM ((α_d * (2 * (a w * dx a w + b w * dx b w)) * ‖P_g w‖⁻¹ + ampCut f2 * (-(1 / 2) * (‖P_g w‖ ^ 3)⁻¹ * (2 * (a w * dx a w + b w * dx b w))) + ampCut f2 * ‖P_g w‖⁻¹ * (1 * dx us w)) * Real.exp (1 * us w))) * P_g w +
            ((ampCut f2 * f2 ^ (-(1 / 2 : ℝ)) * Real.exp (1 * us w) : ℝ) : ℂ) * ((dx a w : ℂ) + Complex.I * (dx b w : ℂ)) := by
          have hd := (hscx_c.mul hQx).deriv
          exact hd.trans (by simp only [Function.comp_apply, Complex.ofReal_zero, add_zero, Complex.ofRealCLM_apply]; rfl)
        have hdyG : deriv (fun t : ℝ => ((ampCut (a (w + Complex.I * (t : ℂ)) ^ 2 + b (w + Complex.I * (t : ℂ)) ^ 2) * (a (w + Complex.I * (t : ℂ)) ^ 2 + b (w + Complex.I * (t : ℂ)) ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (1 * us (w + Complex.I * (t : ℂ))) : ℝ) : ℂ) * P_g (w + Complex.I * (t : ℂ))) 0 =
            (Complex.ofRealCLM ((α_d * (2 * (a w * dy a w + b w * dy b w)) * ‖P_g w‖⁻¹ + ampCut f2 * (-(1 / 2) * (‖P_g w‖ ^ 3)⁻¹ * (2 * (a w * dy a w + b w * dy b w))) + ampCut f2 * ‖P_g w‖⁻¹ * (1 * dy us w)) * Real.exp (1 * us w))) * P_g w +
            ((ampCut f2 * f2 ^ (-(1 / 2 : ℝ)) * Real.exp (1 * us w) : ℝ) : ℂ) * ((dy a w : ℂ) + Complex.I * (dy b w : ℂ)) := by
          have hd := (hscy_c.mul hQy).deriv
          exact hd.trans (by simp only [Function.comp_apply, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofRealCLM_apply]; rfl)
        rw [hdxG, hdyG]
        simp only [Complex.ofRealCLM_apply]
        have hfsq3' : (‖P_g w‖ ^ 3)⁻¹ = (‖P_g w‖ * f2)⁻¹ := by rw [hf2_eq]; ring
        rw [hrp1, hfsq3', hux, huy, hBx_ab, hBy_ab,
            show P_g w = (a w : ℂ) + Complex.I * (b w : ℂ) by apply Complex.ext <;> simp [a, b]]
        have hfn' : ((‖(a w : ℂ) + Complex.I * (b w : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by
          simpa [show (a w : ℂ) + Complex.I * (b w : ℂ) = P_g w by apply Complex.ext <;> simp [a, b]] using hfn
        have hfn_r : ‖(a w : ℂ) + Complex.I * (b w : ℂ)‖ ≠ 0 := by
          simpa [show (a w : ℂ) + Complex.I * (b w : ℂ) = P_g w by apply Complex.ext <;> simp [a, b]] using hf_pos.ne'
        push_cast; field_simp [hfn', hfn_r, hf2c, hf2_pos.ne']
        simp only [← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
        apply Complex.ext <;> (simp [f2, sq]; ring)
      · have hQx : HasDerivAt (fun t : ℝ => starRingEnd ℂ (P_g (w + (t : ℂ)))) ((dx a w : ℂ) - Complex.I * (dx b w : ℂ)) 0 := by
          have heq : (fun t : ℝ => starRingEnd ℂ (P_g (w + (t : ℂ)))) = fun t : ℝ => (a (w + (t : ℂ)) : ℂ) - Complex.I * (b (w + (t : ℂ)) : ℂ) :=
            funext fun t => by apply Complex.ext <;> simp [a, b]
          rw [heq]; exact hax_d.sub (hbx_d.const_mul Complex.I)
        have hQy : HasDerivAt (fun t : ℝ => starRingEnd ℂ (P_g (w + Complex.I * (t : ℂ)))) ((dy a w : ℂ) - Complex.I * (dy b w : ℂ)) 0 := by
          have heq : (fun t : ℝ => starRingEnd ℂ (P_g (w + Complex.I * (t : ℂ)))) = fun t : ℝ => (a (w + Complex.I * (t : ℂ)) : ℂ) - Complex.I * (b (w + Complex.I * (t : ℂ)) : ℂ) :=
            funext fun t => by apply Complex.ext <;> simp [a, b]
          rw [heq]; exact hay_d.sub (hby_d.const_mul Complex.I)
        simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, Qw]
        have hdxG : deriv (fun t : ℝ => ((ampCut (a (w + (t : ℂ)) ^ 2 + b (w + (t : ℂ)) ^ 2) * (a (w + (t : ℂ)) ^ 2 + b (w + (t : ℂ)) ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-1 * us (w + (t : ℂ))) : ℝ) : ℂ) * starRingEnd ℂ (P_g (w + (t : ℂ)))) 0 =
            (Complex.ofRealCLM ((α_d * (2 * (a w * dx a w + b w * dx b w)) * ‖P_g w‖⁻¹ + ampCut f2 * (-(1 / 2) * (‖P_g w‖ ^ 3)⁻¹ * (2 * (a w * dx a w + b w * dx b w))) + ampCut f2 * ‖P_g w‖⁻¹ * (-1 * dx us w)) * Real.exp (-1 * us w))) * starRingEnd ℂ (P_g w) +
            ((ampCut f2 * f2 ^ (-(1 / 2 : ℝ)) * Real.exp (-1 * us w) : ℝ) : ℂ) * ((dx a w : ℂ) - Complex.I * (dx b w : ℂ)) := by
          have hd := (hscx_c.mul hQx).deriv
          exact hd.trans (by simp only [Function.comp_apply, Complex.ofReal_zero, add_zero, Complex.ofRealCLM_apply]; rfl)
        have hdyG : deriv (fun t : ℝ => ((ampCut (a (w + Complex.I * (t : ℂ)) ^ 2 + b (w + Complex.I * (t : ℂ)) ^ 2) * (a (w + Complex.I * (t : ℂ)) ^ 2 + b (w + Complex.I * (t : ℂ)) ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-1 * us (w + Complex.I * (t : ℂ))) : ℝ) : ℂ) * starRingEnd ℂ (P_g (w + Complex.I * (t : ℂ)))) 0 =
            (Complex.ofRealCLM ((α_d * (2 * (a w * dy a w + b w * dy b w)) * ‖P_g w‖⁻¹ + ampCut f2 * (-(1 / 2) * (‖P_g w‖ ^ 3)⁻¹ * (2 * (a w * dy a w + b w * dy b w))) + ampCut f2 * ‖P_g w‖⁻¹ * (-1 * dy us w)) * Real.exp (-1 * us w))) * starRingEnd ℂ (P_g w) +
            ((ampCut f2 * f2 ^ (-(1 / 2 : ℝ)) * Real.exp (-1 * us w) : ℝ) : ℂ) * ((dy a w : ℂ) - Complex.I * (dy b w : ℂ)) := by
          have hd := (hscy_c.mul hQy).deriv
          exact hd.trans (by simp only [Function.comp_apply, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofRealCLM_apply]; rfl)
        rw [hdxG, hdyG]
        simp only [Complex.ofRealCLM_apply]
        have hfsq3' : (‖P_g w‖ ^ 3)⁻¹ = (‖P_g w‖ * f2)⁻¹ := by rw [hf2_eq]; ring
        rw [hrp1, hfsq3', hux, huy, hBx_ab, hBy_ab,
            show starRingEnd ℂ (P_g w) = (a w : ℂ) - Complex.I * (b w : ℂ) by apply Complex.ext <;> simp [a, b],
            show P_g w = (a w : ℂ) + Complex.I * (b w : ℂ) by apply Complex.ext <;> simp [a, b]]
        have hfn' : ((‖(a w : ℂ) + Complex.I * (b w : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by
          simpa [show (a w : ℂ) + Complex.I * (b w : ℂ) = P_g w by apply Complex.ext <;> simp [a, b]] using hfn
        have hfn_r : ‖(a w : ℂ) + Complex.I * (b w : ℂ)‖ ≠ 0 := by
          simpa [show (a w : ℂ) + Complex.I * (b w : ℂ) = P_g w by apply Complex.ext <;> simp [a, b]] using hf_pos.ne'
        push_cast; field_simp [hfn', hfn_r, hf2c, hf2_pos.ne']
        simp only [← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
        apply Complex.ext <;> (simp [f2, sq]; ring)
    rw [hmain_id]
    have hcut_bd : ‖((Real.exp (σ * us w) : ℝ) : ℂ) * Qw * (‖P_g w‖)⁻¹ *
          (((α_d * (2 * (a w * dx a w + b w * dx b w)) : ℝ) : ℂ) +
            Complex.I * ((α_d * (2 * (a w * dy a w + b w * dy b w)) : ℝ) : ℂ))‖ ≤
        if ‖P_g w‖ ^ 2 ≤ 1 / 4 then Real.exp 2 * m * (2 * C_a * (rX + rY)) else 0 := by
      split_ifs with h4
      · have hα_le : |α_d| ≤ C_a := hCa _
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
            hQw_n, Complex.norm_of_nonneg (by positivity)]
        rw [show Real.exp (σ * us w) * ‖P_g w‖ * ‖P_g w‖⁻¹ *
              ‖((α_d * (2 * (a w * dx a w + b w * dx b w)) : ℝ) : ℂ) +
                Complex.I * ((α_d * (2 * (a w * dy a w + b w * dy b w)) : ℝ) : ℂ)‖ =
            Real.exp (σ * us w) *
              ‖((α_d * (2 * (a w * dx a w + b w * dx b w)) : ℝ) : ℂ) +
                Complex.I * ((α_d * (2 * (a w * dy a w + b w * dy b w)) : ℝ) : ℂ)‖ by field_simp [hf_pos.ne']]
        have hsum : ‖((α_d * (2 * (a w * dx a w + b w * dx b w)) : ℝ) : ℂ) +
            Complex.I * ((α_d * (2 * (a w * dy a w + b w * dy b w)) : ℝ) : ℂ)‖ ≤
            2 * C_a * (rX + rY) := by
          calc _ ≤ |α_d * (2 * (a w * dx a w + b w * dx b w))| + |α_d * (2 * (a w * dy a w + b w * dy b w))| := by
                have := norm_add_le ((α_d * (2 * (a w * dx a w + b w * dx b w)) : ℝ) : ℂ)
                  (Complex.I * ((α_d * (2 * (a w * dy a w + b w * dy b w)) : ℝ) : ℂ))
                rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_eq_abs, Real.norm_eq_abs] at this
                exact this
            _ = |α_d| * (|2 * (a w * dx a w + b w * dx b w)| + |2 * (a w * dy a w + b w * dy b w)|) := by
                rw [abs_mul α_d, abs_mul α_d]; ring
            _ ≤ C_a * (2 * ‖P_g w‖ * rX + 2 * ‖P_g w‖ * rY) :=
                mul_le_mul hα_le (add_le_add hgrad_f2.1 hgrad_f2.2) (by positivity) hCa_pos.le
            _ ≤ 2 * C_a * (rX + rY) := by
                have hc0 : 0 ≤ C_a * (rX + rY) := by positivity
                nlinarith only [hP_le1, hCa_pos, hrX, hrY, hc0]
        exact mul_le_mul he_σ hsum (norm_nonneg _) (by positivity)
      · have hα0 : α_d = 0 := by
          have hev_a : ampCut =ᶠ[𝓝 f2] fun _ => 1 :=
            Filter.eventually_of_mem (Ioi_mem_nhds (a := (1 / 4 : ℝ)) (by rw [hf2_eq]; exact not_le.mp h4)) fun t ht =>
              ampCut_one_of_ge (le_of_lt ht)
          dsimp [α_d]; rw [hev_a.deriv_eq, deriv_const]
        simp [hα0]
    have hsec_bd : ‖((Real.exp (σ * us w) * ampCut f2 : ℝ) : ℂ) * (Qw / ((‖P_g w‖ : ℝ) : ℂ)) *
          ((σ * (1 - f2) / f2 : ℝ) : ℂ) * ((dx Bs w : ℂ) + Complex.I * (dy Bs w : ℂ))‖ ≤
        Real.exp 2 * m * ((if ‖P_g w‖ ^ 2 ≤ 1 / 4 then 9 else 4) * (1 - ‖P_g w‖ ^ 2)) * (rX + rY) := by
      rw [norm_mul, norm_mul, norm_mul, norm_div, hQw_n, Complex.norm_of_nonneg hf_pos.le,
          div_self hf_pos.ne', mul_one,
          Complex.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (ampCut_mem_Icc _).1),
          Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
          show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul,
          abs_of_nonneg (by rw [hf2_eq]; exact h1f_nn), abs_of_pos hf2_pos, hf2_eq]
      have hgb : ‖(dx Bs w : ℂ) + Complex.I * (dy Bs w : ℂ)‖ ≤ rX + rY := by
        calc _ ≤ |dx Bs w| + |dy Bs w| := by
              have := norm_add_le (dx Bs w : ℂ) (Complex.I * (dy Bs w : ℂ))
              simpa only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] using this
          _ ≤ rY + rX := add_le_add hgrad_B.1 hgrad_B.2
          _ = rX + rY := add_comm _ _
      have h1e : Real.exp (σ * us w) * ampCut (‖P_g w‖ ^ 2) ≤ Real.exp 2 * m :=
        (mul_le_of_le_one_right (Real.exp_pos _).le (ampCut_mem_Icc _).2).trans he_σ
      have hf2_inv : (1 - ‖P_g w‖ ^ 2) / ‖P_g w‖ ^ 2 ≤ (if ‖P_g w‖ ^ 2 ≤ 1 / 4 then 9 else 4) * (1 - ‖P_g w‖ ^ 2) := by
        split_ifs with h4
        · rw [div_le_iff₀ (by positivity : 0 < ‖P_g w‖ ^ 2)]; nlinarith only [hf2_lo, h1f_nn]
        · rw [div_le_iff₀ (by positivity : 0 < ‖P_g w‖ ^ 2)]; nlinarith only [not_le.mp h4, h1f_nn]
      exact mul_le_mul (mul_le_mul h1e hf2_inv (by positivity) (by positivity)) hgb (norm_nonneg _) (by positivity)
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add hcut_bd hsec_bd
      _ ≤ _ := by
          split_ifs with h4
          · have h12' : 3 / 4 ≤ 1 - ‖P_g w‖ ^ 2 := by linarith only [h4]
            have h1 : 2 * C_a * (rX + rY) ≤ 12 * C_a * (rX + rY + 2) * (1 - ‖P_g w‖ ^ 2) := by
              have hxy : 0 ≤ C_a * (rX + rY) := by positivity
              nlinarith only [h12', hxy, hCa_pos, hrX, hrY]
            have h2 : 9 * (1 - ‖P_g w‖ ^ 2) * (rX + rY) ≤ 16 * (rX + rY + 2) * (1 - ‖P_g w‖ ^ 2) := by
              nlinarith only [h12', hrX, hrY]
            nlinarith only [h1, h2, show 0 ≤ Real.exp 2 * m by positivity]
          · linarith only [mul_nonneg (mul_nonneg (by positivity : 0 ≤ Real.exp 2 * m) h1f_nn)
              (by positivity : 0 ≤ rX + rY)]
  have hfp_eq : mp3Fp P_g us = fun q => if ‖P_g q‖ ^ 2 ≤ 1 / 16 then 0 else
      ((ampCut (‖P_g q‖ ^ 2) / ‖P_g q‖ * Real.exp ((1 : ℝ) * us q) : ℝ) : ℂ) *
        (if (1 : ℝ) = 1 then P_g q else starRingEnd ℂ (P_g q)) := funext fun q => by
    dsimp [mp3Fp]; simp
  have hfm_eq : mp3Fm P_g us = fun q => if ‖P_g q‖ ^ 2 ≤ 1 / 16 then 0 else
      ((ampCut (‖P_g q‖ ^ 2) / ‖P_g q‖ * Real.exp ((-1 : ℝ) * us q) : ℝ) : ℂ) *
        (if (-1 : ℝ) = 1 then P_g q else starRingEnd ℂ (P_g q)) := funext fun q => by
    dsimp [mp3Fm]; simp [show (-1 : ℝ) ≠ 1 by norm_num]
  exact ⟨hfp_eq ▸ hcalc_pm 1 (Or.inl rfl), hfm_eq ▸ hcalc_pm (-1) (Or.inr rfl)⟩

end GeoMovingDisc
