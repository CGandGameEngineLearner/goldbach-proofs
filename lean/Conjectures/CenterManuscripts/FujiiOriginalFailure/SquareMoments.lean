import Conjectures.CenterManuscripts.FujiiOriginalFailure.ExponentialMellin
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open MeasureTheory Set Complex Filter
open scoped Topology
namespace Fujii

private theorem square_continuousOn {K : ℝ → ℂ} (hK : ContinuousOn K (Ioi 0)) :
    ContinuousOn (fun v : ℝ => K (v ^ 2)) (Ioi 0) :=
  hK.comp (continuous_pow 2).continuousOn (by
    intro v hv
    change 0 < v ^ 2
    exact pow_pos (mem_Ioi.mp hv) 2)

private theorem log_continuousOn_pos : ContinuousOn Real.log (Ioi 0) :=
  continuousOn_of_forall_continuousAt fun _ hv => Real.continuousAt_log (ne_of_gt hv)


private def squareWeight (δ v : ℝ) : ℝ := v ^ (-(2 * δ)) + v ^ (2 * δ)

private theorem square_line_integrable {K : ℝ → ℂ} (hK : ContinuousOn K (Ioi 0))
    {b : ℝ} (hb : MellinConvergent K (1 / 2 + (b : ℂ))) :
    IntegrableOn (fun v : ℝ => v ^ (2 * b) * ‖K (v ^ 2)‖) (Ioi 0) := by
  let s : ℂ := 1 + 2 * (b : ℂ)
  have hs : MellinConvergent (fun v : ℝ => K (v ^ 2)) s := by
    simp_rw [← Real.rpow_two]
    apply (MellinConvergent.comp_rpow (f := K) (s := s) (by norm_num : (2 : ℝ) ≠ 0)).mpr
    convert hb using 1
    push_cast
    dsimp [s]
    ring
  have hn := (mellin_convergent_iff_norm (T := Ioi 0) (Subset.rfl) measurableSet_Ioi
    ((square_continuousOn hK).aestronglyMeasurable measurableSet_Ioi)).mp hs
  have he : s.re - 1 = 2 * b := by simp [s]
  simpa only [he] using hn

private theorem squareWeight_integrable {K : ℝ → ℂ} (hK : ContinuousOn K (Ioi 0)) {δ : ℝ}
    (hl : MellinConvergent K (1 / 2 - (δ : ℂ))) (hr : MellinConvergent K (1 / 2 + (δ : ℂ))) :
    IntegrableOn (fun v : ℝ => squareWeight δ v * ‖K (v ^ 2)‖) (Ioi 0) := by
  have hleft := square_line_integrable hK (b := -δ) (by simpa [sub_eq_add_neg] using hl)
  convert hleft.add (square_line_integrable hK hr) using 1
  funext v
  simp [squareWeight, add_mul]

private theorem exp_abs_le_weight {v : ℝ} (hv : 0 < v) (δ : ℝ) :
    Real.exp (2 * (δ * |Real.log v|)) ≤ squareWeight δ v := by
  rw [squareWeight, Real.rpow_def_of_pos hv, Real.rpow_def_of_pos hv]
  rcases le_or_gt 0 (Real.log v) with h | h
  · rw [abs_of_nonneg h, show 2 * (δ * Real.log v) = Real.log v * (2 * δ) by ring]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  · rw [abs_of_neg h, show 2 * (δ * -Real.log v) = Real.log v * -(2 * δ) by ring]
    exact le_add_of_nonneg_right (Real.exp_pos _).le

private theorem log_sq_le_weight {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) :
    Real.log v ^ 2 ≤ (1 / δ ^ 2) * squareWeight δ v := by
  let x := δ * |Real.log v|
  have hx : 0 ≤ x := mul_nonneg hδ.le (abs_nonneg _)
  have hx' : x ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]
  have hs : x ^ 2 ≤ squareWeight δ v := calc
    x ^ 2 ≤ (Real.exp x) ^ 2 := by gcongr
    _ = Real.exp (2 * x) := by rw [sq, ← Real.exp_add, two_mul]
    _ ≤ _ := exp_abs_le_weight hv δ
  rw [show x ^ 2 = δ ^ 2 * Real.log v ^ 2 by simp [x, mul_pow]] at hs
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (sq_pos_of_pos hδ), mul_comm]
  exact hs

private theorem cpow_log_le_weight {v δ e : ℝ} (hv : 0 < v) (hδ : 0 < δ) (he : |e| ≤ δ) :
    v ^ e * |Real.log v| ≤ (1 / δ) * squareWeight δ v := by
  let x := δ * |Real.log v|
  have hpow : v ^ e ≤ Real.exp x := by
    rw [Real.rpow_def_of_pos hv, Real.exp_le_exp]
    calc
      _ ≤ |Real.log v * e| := le_abs_self _
      _ = |Real.log v| * |e| := abs_mul _ _
      _ ≤ |Real.log v| * δ := by gcongr
      _ = _ := mul_comm _ _
  have hlog : x ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hδ]
  calc
    _ = v ^ e * x := by dsimp [x]; ring
    _ ≤ Real.exp x * Real.exp x := mul_le_mul hpow hlog (by dsimp [x]; positivity) (Real.exp_pos _).le
    _ = Real.exp (2 * x) := by rw [← Real.exp_add, two_mul]
    _ ≤ _ := exp_abs_le_weight hv δ


theorem squareLogMoments_integrable {K : ℝ → ℂ} (hK : ContinuousOn K (Ioi 0))
    {δ : ℝ} (hδ : 0 < δ) (hl : MellinConvergent K (1 / 2 - (δ : ℂ)))
    (hr : MellinConvergent K (1 / 2 + (δ : ℂ))) :
    IntegrableOn (fun v : ℝ => K (v ^ 2)) (Ioi 0) ∧
    IntegrableOn (fun v : ℝ => (Real.log v : ℂ) * K (v ^ 2)) (Ioi 0) ∧
    IntegrableOn (fun v : ℝ => Real.log v ^ 2 * ‖K (v ^ 2)‖) (Ioi 0) := by
  have hw := squareWeight_integrable hK hl hr
  have hc := square_continuousOn hK
  refine ⟨hw.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_,
    (hw.const_mul (1 / δ)).mono'
      (((continuous_ofReal.comp_continuousOn log_continuousOn_pos).mul hc).aestronglyMeasurable measurableSet_Ioi) ?_,
    (hw.const_mul (1 / δ ^ 2)).mono'
      (((log_continuousOn_pos.pow 2).mul hc.norm).aestronglyMeasurable measurableSet_Ioi) ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have h1 : 1 ≤ Real.exp (2 * (δ * |Real.log v|)) := Real.one_le_exp (by positivity)
    simpa using mul_le_mul_of_nonneg_right (h1.trans (exp_abs_le_weight hv δ)) (norm_nonneg (K (v ^ 2)))
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have h := cpow_log_le_weight hv hδ (e := 0) (by simpa using hδ.le)
    simpa [norm_mul, mul_assoc] using mul_le_mul_of_nonneg_right h (norm_nonneg (K (v ^ 2)))
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Real.log v ^ 2 * ‖K (v ^ 2)‖)]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right (log_sq_le_weight hv hδ) (norm_nonneg (K (v ^ 2)))

private theorem mellin_square_scaling (K : ℝ → ℂ) (s : ℂ) :
    mellin K s = 2 * mellin (fun v : ℝ => K (v ^ 2)) (2 * s) := by
  have h := mellin_comp_rpow K (2 * s) 2
  simp only [Real.rpow_two, abs_of_pos (by norm_num : 0 < (2 : ℝ)), Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat] at h
  rw [show 2 * s / (2 : ℂ) = s by ring] at h
  rw [h]; ring

private theorem mellin_square_hasDerivAt_one {K : ℝ → ℂ} (hK : ContinuousOn K (Ioi 0))
    {δ : ℝ} (hδ : 0 < δ) (hl : MellinConvergent K (1 / 2 - (δ : ℂ)))
    (hr : MellinConvergent K (1 / 2 + (δ : ℂ))) :
    HasDerivAt (mellin (fun v : ℝ => K (v ^ 2)))
      (∫ v : ℝ in Ioi 0, (Real.log v : ℂ) * K (v ^ 2)) 1 := by
  let g (v : ℝ) := K (v ^ 2)
  let F (s : ℂ) (v : ℝ) := (v : ℂ) ^ (s - 1) * g v
  let D (s : ℂ) (v : ℝ) := (v : ℂ) ^ (s - 1) * (Real.log v : ℂ) * g v
  let bound (v : ℝ) := (1 / δ) * (squareWeight δ v * ‖g v‖)
  have hg := squareLogMoments_integrable hK hδ hl hr
  have hfc (s : ℂ) : ContinuousOn (F s) (Ioi 0) :=
    (continuousOn_of_forall_continuousAt fun v hv =>
      continuousAt_ofReal_cpow_const v (s - 1) (Or.inr (ne_of_gt hv))).mul (square_continuousOn hK)
  have hb : ∀ᵐ v : ℝ ∂volume.restrict (Ioi 0), ∀ s ∈ Metric.ball (1 : ℂ) δ, ‖D s v‖ ≤ bound v := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv s hs
    have he : |(s - 1).re| ≤ δ := (Complex.abs_re_le_norm _).trans (mem_ball_iff_norm.mp hs).le
    simp only [D, bound, norm_mul, norm_cpow_eq_rpow_re_of_pos hv, norm_real, Real.norm_eq_abs]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (cpow_log_le_weight hv hδ he) (norm_nonneg (g v))
  have hd : ∀ᵐ v : ℝ ∂volume.restrict (Ioi 0), ∀ s ∈ Metric.ball (1 : ℂ) δ,
      HasDerivAt (fun z : ℂ => F z v) (D s v) s := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv s _
    have hv' : (v : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hv)
    have hc : HasDerivAt (fun z : ℂ => (v : ℂ) ^ (z - 1))
        ((v : ℂ) ^ (s - 1) * (Real.log v : ℂ)) s := by
      convert ((hasDerivAt_id' s).sub_const 1).const_cpow (Or.inl hv') using 1
      rw [Complex.ofReal_log (le_of_lt hv)]; ring
    exact hc.mul_const (g v)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) (F' := D) (bound := bound)
    (Metric.ball_mem_nhds (1 : ℂ) hδ)
    (.of_forall fun s => (hfc s).aestronglyMeasurable measurableSet_Ioi)
    (by simpa [F, g, IntegrableOn] using! hg.1)
    (by simpa [D, g] using hg.2.1.aestronglyMeasurable)
    hb ((squareWeight_integrable hK hl hr).const_mul (1 / δ)) hd
  change HasDerivAt (fun s : ℂ => ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * K (v ^ 2)) _ 1
  simpa [F, D, g] using! h.2


theorem mellin_hasDerivAt_squareLogMoment {K : ℝ → ℂ} (hK : ContinuousOn K (Ioi 0))
    {δ : ℝ} (hδ : 0 < δ) (hl : MellinConvergent K (1 / 2 - (δ : ℂ)))
    (hr : MellinConvergent K (1 / 2 + (δ : ℂ))) :
    HasDerivAt (mellin K) (4 * ∫ v : ℝ in Ioi 0, (Real.log v : ℂ) * K (v ^ 2)) (1 / 2) := by
  have hg := mellin_square_hasDerivAt_one hK hδ hl hr
  have hg' : HasDerivAt (mellin (fun v : ℝ => K (v ^ 2)))
      (∫ v : ℝ in Ioi 0, (Real.log v : ℂ) * K (v ^ 2)) (2 * (1 / 2 : ℂ)) := by
    norm_num; exact hg
  have hcomp := hg'.comp (1 / 2 : ℂ) ((hasDerivAt_id' (1 / 2 : ℂ)).const_mul 2)
  have h := hcomp.const_mul 2
  rw [show mellin K = fun s => 2 * mellin (fun v : ℝ => K (v ^ 2)) (2 * s) from
    funext (mellin_square_scaling K)]
  convert h using 1 <;> simp
  ring


theorem squareMellinMoments {K : ℝ → ℂ} (hK : ContinuousOn K (Ioi 0))
    {δ : ℝ} (hδ : 0 < δ) (hl : MellinConvergent K (1 / 2 - (δ : ℂ)))
    (hr : MellinConvergent K (1 / 2 + (δ : ℂ))) :
    (∫ v : ℝ in Ioi 0, K (v ^ 2)) = mellin K (1 / 2) / 2 ∧
    (∫ v : ℝ in Ioi 0, (Real.log v : ℂ) * K (v ^ 2)) = deriv (mellin K) (1 / 2) / 4 := by
  constructor
  · rw [mellin_square_scaling K (1 / 2)]
    norm_num [mellin, smul_eq_mul]
  · rw [(mellin_hasDerivAt_squareLogMoment hK hδ hl hr).deriv]; ring


def squareCentralIntegral (K : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ v : ℝ in Icc (Real.exp (-y / 4)) (Real.exp (y / 4)),
    K (v ^ 2) / ((1 + 2 * Real.log v / y : ℝ) : ℂ)

private theorem mem_squareWindow_iff {y v : ℝ} (hy : 0 < y) (hv : 0 < v) :
    v ∈ Icc (Real.exp (-y / 4)) (Real.exp (y / 4)) ↔ |2 * Real.log v / y| ≤ 1 / 2 := by
  rw [mem_Icc, ← Real.le_log_iff_exp_le hv, ← Real.log_le_iff_le_exp hv, abs_le,
    le_div_iff₀ hy, div_le_iff₀ hy]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith



private theorem reciprocal_window_error (u : ℝ) :
    |(if |u| ≤ 1 / 2 then (1 + u)⁻¹ else 0) - (1 - u)| ≤ 6 * u ^ 2 := by
  split_ifs with hu
  · have hl := (abs_le.mp hu).1
    have hp : 0 < 1 + u := by linarith
    have he : (1 + u)⁻¹ - (1 - u) = u ^ 2 / (1 + u) := by field_simp; ring
    rw [he, abs_of_nonneg (div_nonneg (sq_nonneg _) hp.le), div_le_iff₀ hp]
    have hb : 1 ≤ 6 * (1 + u) := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg u)]
  · rw [zero_sub, abs_neg]
    have hl : 1 / 2 ≤ |u| := (lt_of_not_ge hu).le
    calc
      |1 - u| ≤ |1| + |u| := abs_sub _ _
      _ ≤ 6 * |u| ^ 2 := by
        rw [abs_one]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 6 * |u| + 2 by positivity)]
      _ = _ := by rw [sq_abs]



theorem squareCentralIntegral_mellin_error {K : ℝ → ℂ} (hK : ContinuousOn K (Ioi 0))
    {δ : ℝ} (hδ : 0 < δ) (hl : MellinConvergent K (1 / 2 - (δ : ℂ)))
    (hr : MellinConvergent K (1 / 2 + (δ : ℂ))) {y : ℝ} (hy : 0 < y) :
    ‖squareCentralIntegral K y - (mellin K (1 / 2) / 2 - deriv (mellin K) (1 / 2) / (2 * (y : ℂ)))‖ ≤
      (24 / y ^ 2) * ∫ v : ℝ in Ioi 0, Real.log v ^ 2 * ‖K (v ^ 2)‖ := by
  let S := Icc (Real.exp (-y / 4)) (Real.exp (y / 4))
  let g (v : ℝ) := K (v ^ 2)
  let u (v : ℝ) := 2 * Real.log v / y
  let C (v : ℝ) := g v / ((1 + u v : ℝ) : ℂ)
  let P (v : ℝ) := ((1 - u v : ℝ) : ℂ) * g v
  have hs : S ⊆ Ioi 0 := fun _ hv => lt_of_lt_of_le (Real.exp_pos _) hv.1
  have hu (v : ℝ) (hv : 0 < v) : v ∈ S ↔ |u v| ≤ 1 / 2 := mem_squareWindow_iff hy hv
  have hcont : ContinuousOn C S := by
    apply ((square_continuousOn hK).mono hs).div
      (continuous_ofReal.comp_continuousOn (continuousOn_const.add
        ((continuousOn_const.mul (log_continuousOn_pos.mono hs)).div_const y)))
    intro v hv
    apply ofReal_ne_zero.mpr
    have h := (abs_le.mp ((hu v (hs hv)).mp hv)).1
    change 1 + u v ≠ 0
    linarith
  have hC : IntegrableOn (S.indicator C) (Ioi 0) :=
    ((hcont.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc).integrableOn
  have hm := squareMellinMoments hK hδ hl hr
  have hi := squareLogMoments_integrable hK hδ hl hr
  have hP : P = fun v : ℝ => g v - (2 / (y : ℂ)) * ((Real.log v : ℂ) * g v) := by
    funext v
    dsimp [P, u]; push_cast; ring
  have hPi : IntegrableOn P (Ioi 0) := by
    rw [hP]
    exact hi.1.sub (hi.2.1.const_mul (2 / (y : ℂ)))
  have hPI : (∫ v : ℝ in Ioi 0, P v) =
      mellin K (1 / 2) / 2 - deriv (mellin K) (1 / 2) / (2 * (y : ℂ)) := by
    rw [hP, integral_sub hi.1 (hi.2.1.const_mul (2 / (y : ℂ))), integral_const_mul]
    rw [hm.1, hm.2]; ring
  have hCI : (∫ v : ℝ in Ioi 0, S.indicator C v) = squareCentralIntegral K y := by
    rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hs]
    rfl
  have hb : ∀ᵐ v : ℝ ∂volume.restrict (Ioi 0),
      ‖S.indicator C v - P v‖ ≤ (24 / y ^ 2) * (Real.log v ^ 2 * ‖g v‖) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have he : S.indicator C v - P v =
        (((if |u v| ≤ 1 / 2 then (1 + u v)⁻¹ else 0) - (1 - u v) : ℝ) : ℂ) * g v := by
      by_cases h : v ∈ S
      · rw [indicator_of_mem h, if_pos ((hu v hv).mp h)]
        simp [C, P, div_eq_inv_mul, sub_mul]
      · rw [indicator_of_notMem h, if_neg (mt (hu v hv).mpr h)]
        simp [P] <;> ring
    calc
      ‖S.indicator C v - P v‖ = |(if |u v| ≤ 1 / 2 then (1 + u v)⁻¹ else 0) - (1 - u v)| * ‖g v‖ := by
        rw [he, norm_mul, norm_real, Real.norm_eq_abs]
      _ ≤ (6 * u v ^ 2) * ‖g v‖ := mul_le_mul_of_nonneg_right (reciprocal_window_error _) (norm_nonneg _)
      _ = _ := by dsimp only [u]; field_simp; ring
  calc
    _ = ‖∫ v : ℝ in Ioi 0, S.indicator C v - P v‖ := by rw [integral_sub hC hPi, hCI, hPI]
    _ ≤ ∫ v : ℝ in Ioi 0, (24 / y ^ 2) * (Real.log v ^ 2 * ‖g v‖) :=
      norm_integral_le_of_norm_le (hi.2.2.const_mul (24 / y ^ 2)) hb
    _ = _ := integral_const_mul _ _

end Fujii
