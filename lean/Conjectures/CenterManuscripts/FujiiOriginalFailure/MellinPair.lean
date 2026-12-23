import Conjectures.CenterManuscripts.FujiiOriginalFailure.MellinShift
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex Real MeasureTheory Set Filter Asymptotics
open scoped Topology FourierTransform
namespace Fujii



set_option maxHeartbeats 600000 in
private def scaledSymbol (a r σ : ℝ) (t : ℝ) : ℂ := mellinSymbol a r (vertical σ (2 * π * t))

set_option maxHeartbeats 600000 in
private theorem integrable_scaledSymbol {a r σ : ℝ} (ha : 0 < a) (hr : 0 < r) (hσ : 0 < σ) :
    Integrable (scaledSymbol a r σ) :=
  (mellinSymbol_verticalIntegrable ha hr hσ).comp_mul_left' (by positivity : (2*π:ℝ) ≠ 0)

set_option maxHeartbeats 600000 in
private theorem continuous_scaledSymbol {a σ : ℝ} (ha : 0 < a) (r : ℝ) (hσ : 0 < σ) :
    Continuous (scaledSymbol a r σ) :=
  (analyticOnNhd_mellinSymbol ha r).continuousOn.comp_continuous
    (show Continuous (fun t : ℝ => vertical σ (2*π*t)) by unfold vertical; fun_prop)
    (fun t => by simpa [rightHalfPlane])

set_option maxHeartbeats 600000 in
private theorem inverseKernel_fourier {a r σ x : ℝ} (ha : 0 < a) (hr : 0 < r) (hσ : 0 < σ)
    (hx : 0 < x) : inverseKernel a r x = (x ^ (-σ) : ℝ) • 𝓕⁻ (scaledSymbol a r σ) (-Real.log x) := by
  rw [inverseKernel_eq_line ha hr hx hσ, mellinInv_eq_fourierInv _ _ hx]
  have hg : (fun y : ℝ => mellinSymbol a r (σ + 2 * π * y * I)) = scaledSymbol a r σ := by
    funext t
    simp only [scaledSymbol, vertical, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hg, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hx.le]
  rfl

set_option maxHeartbeats 600000 in
private theorem continuous_inverseFourier {a r σ : ℝ} (ha : 0 < a) (hr : 0 < r) (hσ : 0 < σ) :
    Continuous (𝓕⁻ (scaledSymbol a r σ)) := by
  let g := scaledSymbol a r σ
  have hf : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (integrable_scaledSymbol ha hr hσ)
  change Continuous (𝓕⁻ g)
  rw [show 𝓕⁻ g = (𝓕 g) ∘ (fun u : ℝ => -u) from funext (Real.fourierInv_eq_fourier_neg g)]
  exact hf.comp continuous_neg

set_option maxHeartbeats 600000 in
theorem continuousOn_inverseKernel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ContinuousOn (inverseKernel a r) (Ioi 0) := by
  refine (ContinuousOn.congr (f := fun x : ℝ => x ^ (-(1:ℝ)) • 𝓕⁻ (scaledSymbol a r 1) (-Real.log x)) ?_ ?_)
  · have hp : ContinuousOn (fun x : ℝ => x ^ (-(1:ℝ))) (Ioi 0) :=
      continuousOn_of_forall_continuousAt fun x hx => Real.continuousAt_rpow_const x _ (Or.inl (ne_of_gt hx))
    have hl : ContinuousOn (fun x : ℝ => -Real.log x) (Ioi 0) :=
      continuousOn_of_forall_continuousAt fun x hx => (Real.continuousAt_log (ne_of_gt hx)).neg
    exact hp.smul ((continuous_inverseFourier ha hr one_pos).comp_continuousOn hl)
  · intro x hx
    exact inverseKernel_fourier ha hr one_pos hx


set_option maxHeartbeats 600000 in
theorem inverseKernel_isBigO_rpow {a r σ : ℝ} (ha : 0 < a) (hr : 0 < r) (hσ : 0 < σ)
    {l : Filter ℝ} (hl : ∀ᶠ x in l, 0 < x) : inverseKernel a r =O[l] (fun x : ℝ => x ^ (-σ)) := by
  refine IsBigO.of_bound (lineMass a r σ) ?_
  filter_upwards [hl] with x hx
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le (-σ))] using norm_inverseKernel_le ha hr hx hσ

set_option maxHeartbeats 600000 in
theorem inverseKernel_mellinConvergent {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {s : ℂ}
    (hs : 0 < s.re) : MellinConvergent (inverseKernel a r) s :=
  mellinConvergent_of_isBigO_rpow ((continuousOn_inverseKernel ha hr).locallyIntegrableOn measurableSet_Ioi)
    (inverseKernel_isBigO_rpow ha hr (show 0 < s.re+1 by linarith) (eventually_gt_atTop 0))
    (by linarith) (inverseKernel_isBigO_rpow ha hr (half_pos hs) self_mem_nhdsWithin) (half_lt_self hs)

set_option maxHeartbeats 600000 in
private theorem weighted_logKernel {a r σ : ℝ} (ha : 0 < a) (hr : 0 < r) (hσ : 0 < σ) (u : ℝ) :
    rexp (-σ*u) • inverseKernel a r (rexp (-u)) = 𝓕⁻ (scaledSymbol a r σ) u := by
  rw [inverseKernel_fourier ha hr hσ (Real.exp_pos _), Real.log_exp, neg_neg, smul_smul,
    ← Real.exp_mul, ← Real.exp_add]
  rw [show -σ*u + -u * -σ = 0 by ring, Real.exp_zero, one_smul]

set_option maxHeartbeats 600000 in
private theorem integrable_inverseFourier {a r σ : ℝ} (ha : 0 < a) (hr : 0 < r) (hσ : 0 < σ) :
    Integrable (𝓕⁻ (scaledSymbol a r σ)) := by
  have hbound (d : ℝ) (hd : 0 < d) (u : ℝ) : ‖𝓕⁻ (scaledSymbol a r σ) u‖ ≤
      lineMass a r d * rexp ((d-σ)*u) := by
    rw [← weighted_logKernel ha hr hσ, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply (mul_le_mul_of_nonneg_left (norm_inverseKernel_le ha hr (Real.exp_pos (-u)) hd) (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_mul, mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have hc : AEStronglyMeasurable (𝓕⁻ (scaledSymbol a r σ)) volume := (continuous_inverseFourier ha hr hσ).aestronglyMeasurable
  rw [← integrableOn_univ, ← (Iic_union_Ioi : Iic (0:ℝ) ∪ Ioi 0 = univ), integrableOn_union]
  constructor
  · have hd : 0 < σ+1 := by linarith
    exact ((integrableOn_exp_mul_Iic (by linarith : 0 < σ+1-σ) 0).const_mul (lineMass a r (σ+1))).mono'
      hc.restrict (.of_forall fun t => hbound _ hd t)
  · exact ((integrableOn_exp_mul_Ioi (by linarith : σ/2-σ < 0) 0).const_mul (lineMass a r (σ/2))).mono'
      hc.restrict (.of_forall fun t => hbound _ (half_pos hσ) t)


set_option maxHeartbeats 600000 in
theorem inverseKernel_mellin {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {s : ℂ} (hs : 0 < s.re) :
    mellin (inverseKernel a r) s = mellinSymbol a r s := by
  let g := scaledSymbol a r s.re
  have hneg := (integrable_inverseFourier ha hr hs).comp_mul_left' (by norm_num : (-1 : ℝ) ≠ 0)
  have hforward : Integrable (𝓕 g) := by
    change Integrable (𝓕 (scaledSymbol a r s.re))
    simpa only [neg_one_mul, Real.fourierInv_eq_fourier_neg, neg_neg] using hneg
  have he : (fun u : ℝ => rexp (-s.re * u) • inverseKernel a r (rexp (-u))) = 𝓕⁻ g :=
    funext (weighted_logKernel ha hr hs)
  rw [mellin_eq_fourier, he, (continuous_scaledSymbol ha r hs).fourier_fourierInv_eq
    (integrable_scaledSymbol ha hr hs) hforward]
  change mellinSymbol a r (vertical s.re (2 * π * (s.im / (2 * π)))) = _
  rw [show 2 * π * (s.im / (2 * π)) = s.im by field_simp [Real.pi_ne_zero]]
  exact congrArg (mellinSymbol a r) s.re_add_im

end Fujii
