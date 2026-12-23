import Conjectures.CenterManuscripts.FujiiOriginalFailure.LevyMultiplier
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open MeasureTheory ProbabilityTheory Complex Filter Set
open scoped Topology ENNReal NNReal
namespace Fujii

private def jumpPower (P : ProbabilityMeasure ℝ) : ℕ → ProbabilityMeasure ℝ
  | 0 => (Measure.dirac 0).toProbabilityMeasure
  | n+1 => ((jumpPower P n : Measure ℝ) ∗ (P : Measure ℝ)).toProbabilityMeasure

private lemma charFun_jumpPower (P : ProbabilityMeasure ℝ) (n : ℕ) (t : ℝ) :
    charFun (jumpPower P n : Measure ℝ) t = (charFun (P : Measure ℝ) t)^n := by
  induction n with
  | zero => simp [jumpPower]
  | succ n ih => rw [jumpPower, Measure.coe_toProbabilityMeasure, charFun_conv, ih, pow_succ]

private def compoundMeasure (m : ℝ≥0) (P : ProbabilityMeasure ℝ) : Measure ℝ :=
  Measure.sum (fun n ↦ ENNReal.ofReal (Real.exp (-m) * (m:ℝ)^n / n.factorial) • (jumpPower P n : Measure ℝ))

private instance compoundMeasure_probability (m : ℝ≥0) (P : ProbabilityMeasure ℝ) : IsProbabilityMeasure (compoundMeasure m P) where
  measure_univ := by
    rw [compoundMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (hasSum_one_poissonMeasure m).summable,
      (hasSum_one_poissonMeasure m).tsum_eq, ENNReal.ofReal_one]

private lemma charFun_compoundMeasure (m : ℝ≥0) (P : ProbabilityMeasure ℝ) (t : ℝ) :
    charFun (compoundMeasure m P) t = Complex.exp ((m:ℂ) * (charFun (P : Measure ℝ) t - 1)) := by
  let f (v : ℝ) := Complex.exp ((t : ℂ)*v*I)
  have hi : Integrable f (compoundMeasure m P) := (integrable_const (1:ℝ)).mono' (by dsimp [f]; fun_prop)
    (.of_forall fun v ↦ by simp [f, Complex.norm_exp, Complex.mul_re, Complex.mul_im])
  have hchar (n : ℕ) : (∫ v, f v ∂(jumpPower P n : Measure ℝ)) = charFun (P : Measure ℝ) t ^ n := by
    rw [← charFun_jumpPower P n t, charFun_apply_real]
  rw [charFun_apply_real (μ := compoundMeasure m P) t]
  change (∫ v, f v ∂compoundMeasure m P) = _
  rw [compoundMeasure, integral_sum_measure hi]
  have hp (n : ℕ) : 0 ≤ Real.exp (-(m:ℝ)) * (m:ℝ)^n / n.factorial := by positivity
  simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (hp _)]
  simp only [Complex.real_smul, hchar]
  let z := charFun (P : Measure ℝ) t
  have hs := (NormedSpace.expSeries_div_hasSum_exp ((m:ℂ)*z)).tsum_eq
  rw [← Complex.exp_eq_exp_ℂ] at hs
  change _ = Complex.exp ((m:ℂ)*(z-1))
  rw [mul_sub, mul_one, sub_eq_add_neg, add_comm, Complex.exp_add, ← hs, ← tsum_mul_left]
  apply tsum_congr; intro n
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_exp, Complex.ofReal_neg, mul_pow]; dsimp [z]; ring



theorem exists_charFun_compensated_density {D : ℝ → ℝ} (hmeas : Measurable D)
    (hD : Integrable D) (hV : Integrable (fun v ↦ v * D v)) (hn : ∀ v, 0 ≤ D v) (b : ℝ) :
    ∃ P : ProbabilityMeasure ℝ, ∀ t : ℝ, charFun (P : Measure ℝ) t =
      Complex.exp ((t : ℂ)*I*b + ∫ v : ℝ, levyPhase t v * (D v : ℂ)) := by
  let m := ∫ v, D v
  have hm : 0 ≤ m := integral_nonneg hn
  rcases hm.eq_or_lt with hzero | hpos
  · have hz := (integral_eq_zero_iff_of_nonneg_ae (.of_forall hn) hD).mp hzero.symm
    refine ⟨(Measure.dirac b).toProbabilityMeasure, fun t ↦ ?_⟩
    have hi : (∫ v : ℝ, levyPhase t v * (D v : ℂ)) = 0 := integral_eq_zero_of_ae (by
      filter_upwards [hz] with v hv; simp [show D v = 0 from hv])
    rw [hi, add_zero, Measure.coe_toProbabilityMeasure, charFun_apply_real, integral_dirac]; congr 1; ring
  let q (v : ℝ) := D v / m
  have hq : Measurable q := hmeas.div_const _
  have hqpos (v : ℝ) : 0 ≤ q v := div_nonneg (hn v) hm
  let μ := volume.withDensity (fun v ↦ ENNReal.ofReal (q v))
  have : IsProbabilityMeasure μ := ⟨by
    rw [show μ univ = _ from withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hD.div_const m) (.of_forall hqpos)]
    simp only [integral_div, show (∫ v, D v) = m from rfl, div_self hpos.ne', ENNReal.ofReal_one]⟩
  let P := (μ.map (fun v ↦ -v)).toProbabilityMeasure
  let rate : ℝ≥0 := ⟨m,hm⟩
  let M := compoundMeasure rate P
  let B := b + ∫ v, v*D v
  have : IsProbabilityMeasure (M.map (· + B)) := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr (compoundMeasure_probability rate P)
  refine ⟨(M.map (· + B)).toProbabilityMeasure, ?_⟩
  intro t
  let e (v : ℝ) := Complex.exp (-((t:ℂ)*I)*v)
  have he : Continuous e := by dsimp [e]; fun_prop
  have hi : Integrable (fun v ↦ e v * (D v:ℂ)) := hD.norm.mono'
    (he.aestronglyMeasurable.mul hD.ofReal.aestronglyMeasurable) (.of_forall fun v ↦ by
      simp [e, Complex.norm_exp, Complex.mul_re, Complex.mul_im])
  have hchar : (m:ℂ) * charFun (P : Measure ℝ) t = ∫ v : ℝ, e v * (D v:ℂ) := by
    change (m:ℂ) * charFun (μ.map (-·)) t = _
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
      show μ = _ from rfl, integral_withDensity_eq_integral_toReal_smul (by fun_prop : Measurable (fun v ↦ ENNReal.ofReal (q v))) (by simp), ← integral_const_mul]
    apply integral_congr_ae; apply Eventually.of_forall; intro v
    change (m:ℂ) * ((ENNReal.ofReal (q v)).toReal • _) = e v * (D v:ℂ)
    rw [ENNReal.toReal_ofReal (hqpos v), Complex.real_smul]
    dsimp only [q, e]; rw [ofReal_div, ofReal_neg, show (t:ℂ)* -(v:ℂ)*I = -((t:ℂ)*I)*v by ring]
    field_simp [Complex.ofReal_ne_zero.mpr hpos.ne']
  have hf (v : ℝ) : levyPhase t v * (D v:ℂ) =
      (e v * (D v:ℂ) - (D v:ℂ)) + (t:ℂ)*I*((v*D v : ℝ):ℂ) := by
    simp only [levyPhase, e, ofReal_mul]; ring
  have hphase : (∫ v : ℝ, levyPhase t v * (D v:ℂ)) =
      (m:ℂ) * charFun (P : Measure ℝ) t - m + (t:ℂ)*I*((∫ v, v*D v:ℝ):ℂ) := by
    simp_rw [hf]
    have hsub : Integrable (fun v ↦ e v * (D v:ℂ) - (D v:ℂ)) := hi.sub hD.ofReal
    have hmul : Integrable (fun v ↦ (t:ℂ)*I*((v*D v : ℝ):ℂ)) := hV.ofReal.const_mul _
    have hiD : Integrable (fun v ↦ (D v:ℂ)) := hD.ofReal
    rw [integral_add hsub hmul, integral_sub hi hiD, integral_const_mul,
      integral_complex_ofReal, integral_complex_ofReal, ← hchar]
  rw [Measure.coe_toProbabilityMeasure, charFun_map_add_const]
  have hM : charFun M t = Complex.exp ((m:ℂ) * (charFun (P : Measure ℝ) t - 1)) :=
    charFun_compoundMeasure rate P t
  rw [hM, ← Complex.exp_add, hphase]
  congr 1; simp [B]; ring



theorem exists_raceTranslationLaw_of_tendsto {P : ℕ → ProbabilityMeasure ℝ} {f : ℝ → ℂ}
    (hf : ContinuousAt f 0) (h : ∀ t, Tendsto (fun n ↦ charFun (P n : Measure ℝ) t) atTop (𝓝 (f t))) :
    ∃ Q : ProbabilityMeasure ℝ, ∀ t, charFun (Q : Measure ℝ) t = f t := by
  have ht := isTightMeasureSet_of_tendsto_charFun hf h
  have hk : IsCompact (closure (range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    change IsTightMeasureSet ((fun q : ProbabilityMeasure ℝ ↦ (q : Measure ℝ)) '' range P)
    rw [← range_comp]
    exact ht
  obtain ⟨Q, _, φ, hφ, hQ⟩ := hk.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  exact ⟨Q, fun t ↦ tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hQ t)
    ((h t).comp hφ.tendsto_atTop)⟩

end Fujii
