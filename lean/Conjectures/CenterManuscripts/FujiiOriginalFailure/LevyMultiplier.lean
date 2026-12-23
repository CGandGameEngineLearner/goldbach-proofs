import Conjectures.CenterManuscripts.FujiiOriginalFailure.DigammaDifference
import Mathlib.Analysis.Calculus.ParametricIntegral

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace Fujii


def levyPhase (γ v : ℝ) : ℂ :=
  Complex.exp (-((γ : ℂ) * Complex.I) * v) - 1 + (γ : ℂ) * Complex.I * v


def levyDensity (a c v : ℝ) : ℝ :=
  Real.exp (-c * v) / (v * (1 - Real.exp (-a * v)))


def levyIntegrand (a c γ v : ℝ) : ℂ := levyPhase γ v * (levyDensity a c v : ℂ)

@[simp] theorem levyPhase_zero (v : ℝ) : levyPhase 0 v = 0 := by simp [levyPhase]

@[simp] theorem levyIntegrand_zero (a c v : ℝ) : levyIntegrand a c 0 v = 0 := by
  simp [levyIntegrand]

private theorem hasDerivAt_levyPhase (γ v : ℝ) :
    HasDerivAt (fun t : ℝ => levyPhase t v)
      (Complex.I * v * (1 - Complex.exp (-((γ : ℂ) * Complex.I) * v))) γ := by
  have h := (hasDerivAt_id (γ : ℂ)).mul_const Complex.I
  convert (((h.neg.mul_const (v : ℂ)).cexp.sub_const 1).add (h.mul_const (v : ℂ))).comp_ofReal using 1
  · rfl
  · simp only [Pi.neg_apply, id_eq, one_mul, neg_mul]; ring

private lemma mul_levyDensity {v : ℝ} (hv : 0 < v) (a c : ℝ) :
    v * levyDensity a c v = Real.exp (-c * v) / (1 - Real.exp (-a * v)) := by
  calc
    _ = (v * v⁻¹) * (Real.exp (-c * v) / (1 - Real.exp (-a * v))) := by
      simp only [levyDensity, div_eq_mul_inv, mul_inv_rev]; ring
    _ = _ := by simp [hv.ne']


theorem hasDerivAt_levyIntegrand {v : ℝ} (hv : 0 < v) (a c γ : ℝ) :
    HasDerivAt (fun t : ℝ => levyIntegrand a c t v) (Complex.I * digammaLaplaceKernel a c γ v) γ := by
  have h := (hasDerivAt_levyPhase γ v).mul_const (levyDensity a c v : ℂ)
  convert h using 1
  · rfl
  · unfold digammaLaplaceKernel
    rw [← mul_levyDensity hv, Complex.ofReal_mul]
    ring


theorem norm_levyIntegrand_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (γ : ℝ) {v : ℝ} (hv : 0 < v) :
    ‖levyIntegrand a c γ v‖ ≤ γ ^ 2 * (2 / c + 1 / a) * Real.exp (-(c / 2) * v) := by
  let B := (2 / c + 1 / a) * Real.exp (-(c / 2) * v)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have h := (convex_Icc (-|γ|) |γ|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => levyIntegrand a c t v) (C := |γ| * B)
    (fun t _ => (hasDerivAt_levyIntegrand hv a c t).hasDerivWithinAt)
    (fun t ht => by
      rw [norm_mul, Complex.norm_I, one_mul]
      apply (norm_digammaLaplaceKernel_le ha hc t hv).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ht) hB)
    (x := (0 : ℝ)) (y := γ) ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
    ⟨neg_abs_le γ, le_abs_self γ⟩
  simp only [levyIntegrand_zero, sub_zero, Real.norm_eq_abs] at h
  calc
    _ ≤ _ := h
    _ = |γ| ^ 2 * (2 / c + 1 / a) * Real.exp (-(c / 2) * v) := by dsimp [B]; ring
    _ = _ := by rw [sq_abs]

private lemma integrableOn_levyMajorant {c : ℝ} (hc : 0 < c) (B : ℝ) :
    IntegrableOn (fun v : ℝ => B * Real.exp (-(c / 2) * v)) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hc)) 0).const_mul B


theorem integrableOn_levyIntegrand {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (γ : ℝ) :
    IntegrableOn (levyIntegrand a c γ) (Ioi 0) := by
  apply (integrableOn_levyMajorant hc (γ ^ 2 * (2 / c + 1 / a))).mono'
  · unfold levyIntegrand levyPhase levyDensity; fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    exact norm_levyIntegrand_le ha hc γ hv


theorem integral_norm_const_mul_levyIntegrand_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (γ : ℝ) (b : ℂ) :
    (∫ v in Ioi (0 : ℝ), ‖b * levyIntegrand a c γ v‖) ≤
      ‖b‖ * γ ^ 2 * (2 / c + 1 / a) * (2 / c) := by
  let B := ‖b‖ * γ ^ 2 * (2 / c + 1 / a)
  calc
    _ ≤ ∫ v in Ioi (0 : ℝ), B * Real.exp (-(c / 2) * v) := by
      apply integral_mono_ae ((integrableOn_levyIntegrand ha hc γ).const_mul b).norm
        (integrableOn_levyMajorant hc B)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
      rw [norm_mul]
      simpa only [B, mul_assoc] using mul_le_mul_of_nonneg_left (norm_levyIntegrand_le ha hc γ hv) (norm_nonneg b)
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hc))]
      simp [B, div_eq_mul_inv, mul_assoc]


theorem hasDerivAt_integral_levyIntegrand {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (γ : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ v in Ioi (0 : ℝ), levyIntegrand a c t v)
      (Complex.I * ((Complex.digamma (((c : ℂ) + γ * Complex.I) / a) -
        Complex.digamma ((c : ℂ) / a)) / a)) γ := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let R := |γ| + 1
  have hR : Ioo (-R) R ∈ 𝓝 γ := Ioo_mem_nhds (by dsimp [R]; linarith [neg_abs_le γ])
    (by dsimp [R]; linarith [le_abs_self γ])
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t v => levyIntegrand a c t v) (F' := fun t v => Complex.I * digammaLaplaceKernel a c t v)
    (bound := fun v => R * (2 / c + 1 / a) * Real.exp (-(c / 2) * v)) hR
    (Eventually.of_forall fun t => (integrableOn_levyIntegrand ha hc t).aestronglyMeasurable)
    (integrableOn_levyIntegrand ha hc γ)
    (integrableOn_const_mul_digammaLaplaceKernel ha hc γ Complex.I).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
      intro t ht
      rw [norm_mul, Complex.norm_I, one_mul]
      exact (norm_digammaLaplaceKernel_le ha hc t hv).trans <|
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
          (by positivity)) (Real.exp_pos _).le)
    (integrableOn_levyMajorant hc _) (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
      exact fun t _ => hasDerivAt_levyIntegrand hv a c t)
  dsimp only [μ] at h
  rw [digammaDifference_eq_integral ha hc γ, ← integral_const_mul]
  exact h.2


theorem logGamma_sub_eq_levyIntegral {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (γ : ℝ) :
    logGamma (((c : ℂ) + γ * Complex.I) / a) - logGamma ((c : ℂ) / a) =
      (γ : ℂ) * Complex.I * Complex.digamma ((c : ℂ) / a) / a +
        ∫ v in Ioi (0 : ℝ), levyIntegrand a c γ v := by
  let D (t : ℝ) := logGamma (((c : ℂ) + t * Complex.I) / a) - logGamma ((c : ℂ) / a) -
    ((t : ℂ) * Complex.I * Complex.digamma ((c : ℂ) / a) / a + ∫ v in Ioi (0 : ℝ), levyIntegrand a c t v)
  have hd (t : ℝ) : HasDerivAt D 0 t := by
    have hz : 0 < (((c : ℂ) + t * Complex.I) / a).re := by simpa using div_pos hc ha
    have harg := (((hasDerivAt_id (t : ℂ)).mul_const Complex.I).const_add (c : ℂ)).div_const (a : ℂ)
    have hlog := ((hasDerivAt_logGamma_digamma hz).comp (t : ℂ) harg).comp_ofReal
    have hlin := ((((hasDerivAt_id (t : ℂ)).mul_const Complex.I).mul_const
      (Complex.digamma ((c : ℂ) / a))).div_const (a : ℂ)).comp_ofReal
    convert (hlog.sub_const (logGamma ((c : ℂ) / a))).sub
      (hlin.add (hasDerivAt_integral_levyIntegrand ha hc t)) using 1
    · rfl
    · simp only [one_mul]; ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) γ 0
  have hzero : D 0 = 0 := by simp [D]
  rw [hzero] at hconst
  exact sub_eq_zero.mp hconst


theorem norm_integral_levyIntegrand_Ioc_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (γ : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ‖∫ v in Ioc (0 : ℝ) ε, levyIntegrand a c γ v‖ ≤ γ ^ 2 * (2 / c + 1 / a) * ε := by
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 ε)
    (f := levyIntegrand a c γ) (C := γ ^ 2 * (2 / c + 1 / a))
    (by simp [Real.volume_Ioc]) (fun v hv => by
      apply (norm_levyIntegrand_le ha hc γ hv.1).trans
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr <|
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos hc).le) hv.1.le))
  simpa only [Real.volume_real_Ioc_of_le hε, sub_zero] using hb

private lemma levyGap_pos {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    0 < 1 - Real.exp (-a * v) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hv))

private lemma levyGap_mono {a v ε : ℝ} (ha : 0 < a) (h : ε ≤ v) :
    1 - Real.exp (-a * ε) ≤ 1 - Real.exp (-a * v) :=
  sub_le_sub_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ha.le))) _

theorem measurable_levyDensity (a c : ℝ) : Measurable (levyDensity a c) := by
  have hnum : Continuous (fun v : ℝ => Real.exp (-c * v)) := by fun_prop
  have hden : Continuous (fun v : ℝ => v * (1 - Real.exp (-a * v))) := by fun_prop
  exact hnum.measurable.div hden.measurable


theorem levyDensity_pos {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (c : ℝ) :
    0 < levyDensity a c v := div_pos (Real.exp_pos _) (mul_pos hv (levyGap_pos ha hv))


theorem integrableOn_levyDensity_Ioi {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε) :
    IntegrableOn (levyDensity a c) (Ioi ε) := by
  have hint := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) ε).div_const
    (ε * (1 - Real.exp (-a * ε)))
  apply hint.mono'
  · exact (measurable_levyDensity a c).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    rw [Real.norm_eq_abs, abs_of_pos (levyDensity_pos ha (hε.trans hv) c)]
    apply div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos hε (levyGap_pos ha hε))
    exact mul_le_mul hv.le (levyGap_mono ha hv.le) (levyGap_pos ha hε).le (hε.trans hv).le


theorem integrableOn_mul_levyDensity_Ioi {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε) :
    IntegrableOn (fun v => v * levyDensity a c v) (Ioi ε) := by
  have hint := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) ε).div_const (1 - Real.exp (-a * ε))
  apply hint.mono'
  · exact (measurable_id.mul (measurable_levyDensity a c)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have hv' := hε.trans hv
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hv' (levyDensity_pos ha hv' c)), mul_levyDensity hv']
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (levyGap_pos ha hε) (levyGap_mono ha hv.le)


theorem ofReal_re_digamma {x : ℝ} (hx : 0 < x) :
    ((Complex.digamma (x : ℂ)).re : ℂ) = Complex.digamma (x : ℂ) := by
  have hlog := (hasDerivAt_logGamma_digamma (z := (x : ℂ)) hx).comp_ofReal
  have hreal := ((Real.differentiableOn_Gamma_Ioi.differentiableAt (Ioi_mem_nhds hx)).hasDerivAt.log
    (Real.Gamma_pos_of_pos hx).ne').ofReal_comp
  have heq := hlog.unique (hreal.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hx] with t ht using logGamma_real ht))
  rw [heq]
  rfl


def levyDrift (a r c : ℝ) : ℝ := r * (Complex.digamma ((c : ℂ) / a)).re / a

theorem ofReal_levyDrift {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (r : ℝ) :
    (levyDrift a r c : ℂ) = (r : ℂ) * Complex.digamma ((c : ℂ) / a) / a := by
  have h := ofReal_re_digamma (div_pos hc ha)
  rw [Complex.ofReal_div] at h
  simp only [levyDrift, Complex.ofReal_div, Complex.ofReal_mul, h]


def levyDensityDiff (a₁ r₁ a₂ r₂ c v : ℝ) : ℝ :=
  r₂ * levyDensity a₂ c v - r₁ * levyDensity a₁ c v

private lemma levyPhase_mul_densityDiff_eq (a₁ r₁ a₂ r₂ c γ : ℝ) :
    (fun v => levyPhase γ v * (levyDensityDiff a₁ r₁ a₂ r₂ c v : ℂ)) =
      fun v => (r₂ : ℂ) * levyIntegrand a₂ c γ v - (r₁ : ℂ) * levyIntegrand a₁ c γ v := by
  funext v
  simp only [levyDensityDiff, levyIntegrand, Complex.ofReal_sub, Complex.ofReal_mul]
  ring


theorem integrableOn_levyPhase_mul_densityDiff {a₁ a₂ c : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c) (r₁ r₂ γ : ℝ) :
    IntegrableOn (fun v => levyPhase γ v * (levyDensityDiff a₁ r₁ a₂ r₂ c v : ℂ)) (Ioi 0) := by
  rw [levyPhase_mul_densityDiff_eq]
  exact ((integrableOn_levyIntegrand ha₂ hc γ).const_mul (r₂ : ℂ)).sub
    ((integrableOn_levyIntegrand ha₁ hc γ).const_mul (r₁ : ℂ))


theorem scaled_logGamma_sub_sub_eq_levyIntegral {a₁ a₂ c : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c) (r₁ r₂ γ : ℝ) :
    (r₂ : ℂ) * (logGamma (((c : ℂ) + γ * Complex.I) / a₂) - logGamma ((c : ℂ) / a₂)) -
      (r₁ : ℂ) * (logGamma (((c : ℂ) + γ * Complex.I) / a₁) - logGamma ((c : ℂ) / a₁)) =
      (γ : ℂ) * Complex.I * ((levyDrift a₂ r₂ c - levyDrift a₁ r₁ c : ℝ) : ℂ) +
        ∫ v in Ioi (0 : ℝ), levyPhase γ v * (levyDensityDiff a₁ r₁ a₂ r₂ c v : ℂ) := by
  rw [logGamma_sub_eq_levyIntegral ha₂ hc γ, logGamma_sub_eq_levyIntegral ha₁ hc γ,
    Complex.ofReal_sub, ofReal_levyDrift ha₂ hc, ofReal_levyDrift ha₁ hc,
    levyPhase_mul_densityDiff_eq, integral_sub ((integrableOn_levyIntegrand ha₂ hc γ).const_mul (r₂ : ℂ))
      ((integrableOn_levyIntegrand ha₁ hc γ).const_mul (r₁ : ℂ)), integral_const_mul, integral_const_mul]
  ring

private lemma mellinSymbol_ratio_exp (a r c γ : ℝ) :
    mellinSymbol a r ((c : ℂ) + γ * Complex.I) / mellinSymbol a r (c : ℂ) =
      Complex.exp ((r : ℂ) * (logGamma (((c : ℂ) + γ * Complex.I) / a) - logGamma ((c : ℂ) / a))) := by
  simp only [mellinSymbol, ← Complex.exp_sub]
  congr 1
  ring


theorem mellinSymbol_ratio_eq_levyExp {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (r γ : ℝ) :
    mellinSymbol a r ((c : ℂ) + γ * Complex.I) / mellinSymbol a r (c : ℂ) =
      Complex.exp ((γ : ℂ) * Complex.I * (levyDrift a r c : ℂ) +
        (r : ℂ) * ∫ v in Ioi (0 : ℝ), levyIntegrand a c γ v) := by
  rw [mellinSymbol_ratio_exp, logGamma_sub_eq_levyIntegral ha hc γ, ofReal_levyDrift ha hc]
  congr 1
  ring


theorem mellinSymbol_ratio_div_ratio_eq_levyExp {a₁ a₂ c : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c) (r₁ r₂ γ : ℝ) :
    (mellinSymbol a₂ r₂ ((c : ℂ) + γ * Complex.I) / mellinSymbol a₂ r₂ (c : ℂ)) /
      (mellinSymbol a₁ r₁ ((c : ℂ) + γ * Complex.I) / mellinSymbol a₁ r₁ (c : ℂ)) =
      Complex.exp ((γ : ℂ) * Complex.I * ((levyDrift a₂ r₂ c - levyDrift a₁ r₁ c : ℝ) : ℂ) +
        ∫ v in Ioi (0 : ℝ), levyPhase γ v * (levyDensityDiff a₁ r₁ a₂ r₂ c v : ℂ)) := by
  rw [mellinSymbol_ratio_exp a₂, mellinSymbol_ratio_exp a₁, ← Complex.exp_sub,
    scaled_logGamma_sub_sub_eq_levyIntegral ha₁ ha₂ hc]

end Fujii
