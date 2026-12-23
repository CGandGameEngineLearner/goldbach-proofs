import Conjectures.CenterManuscripts.FujiiOriginalFailure.MellinKernel
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology Interval
namespace Fujii


def inverseIntegrand (a r x : ℝ) (z : ℂ) : ℂ := (x : ℂ) ^ (-z) * mellinSymbol a r z

theorem differentiableAt_inverseIntegrand {a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (r : ℝ) {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (inverseIntegrand a r x) z := by
  unfold inverseIntegrand
  have hne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  simp only [Complex.cpow_def_of_ne_zero hne]
  exact ((differentiableAt_const _).mul differentiableAt_id.neg).cexp.mul
    ((analyticOnNhd_mellinSymbol ha r z hz).differentiableAt)

theorem inverseIntegrand_verticalIntegrable {a r x σ : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hx : 0 < x) (hσ : 0 < σ) : Integrable (fun t => inverseIntegrand a r x (vertical σ t)) := by
  have hc : Continuous (fun t => inverseIntegrand a r x (vertical σ t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (differentiableAt_inverseIntegrand ha hx r (by simpa)).continuousAt.comp
      (show ContinuousAt (vertical σ) t by unfold vertical; fun_prop)
  apply (((mellinSymbol_verticalIntegrable ha hr hσ).norm).const_mul (x ^ (-σ))).mono'
    hc.aestronglyMeasurable
  exact .of_forall fun t => le_of_eq (by simp [inverseIntegrand, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, vertical])

private theorem strip_decay {a r x σ τ : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x)
    (hσ : 0 < σ) (hτ : 0 < τ) : ∃ C : ℝ, ∀ u ∈ uIcc σ τ, ∀ t : ℝ,
      ‖inverseIntegrand a r x (vertical u t)‖ ≤ C * (1+|t|)^(-r) := by
  let g : ℝ → ℝ := fun u => x ^ (-u) * verticalConstant a u r 1
  have hg : ContinuousOn g (uIcc σ τ) := by
    intro u hu
    have hu' : 0 < u := lt_of_lt_of_le (lt_min hσ hτ) hu.1
    have hgam : ContinuousAt Real.Gamma (u/a+(1:ℕ)) :=
      (Real.differentiableAt_Gamma (fun j hj => by
        have hp : (0:ℝ) < u/a+1 := by positivity
        have hn := Nat.cast_nonneg (α := ℝ) j
        simp only [Nat.cast_one] at hj
        linarith)).continuousAt
    have hgamma : ContinuousAt (fun v : ℝ => Real.Gamma (v/a+1)) u :=
      hgam.comp (f := fun v : ℝ => v / a + 1) (by fun_prop)
    apply ContinuousAt.continuousWithinAt
    dsimp [g, verticalConstant]
    fun_prop (disch := first | positivity | exact Or.inr hr.le | assumption)
  obtain ⟨C, hC⟩ := isCompact_uIcc.bddAbove_image hg
  refine ⟨C, fun u hu t => ?_⟩
  have hu' := lt_of_lt_of_le (lt_min hσ hτ) hu.1
  have hdec := mellinSymbol_decay ha hu' hr 1 t
  simp only [Nat.cast_one, one_mul] at hdec
  rw [inverseIntegrand, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re, vertical_re]
  calc _ ≤ x ^ (-u) * (verticalConstant a u r 1 * (1+|t|)^(-r)) :=
          mul_le_mul_of_nonneg_left hdec (Real.rpow_nonneg hx.le _)
       _ = g u * (1+|t|)^(-r) := by dsimp [g]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (hC (mem_image_of_mem _ hu)) (by positivity)

set_option maxHeartbeats 700000 in

theorem mellinInv_symbol_line_independent {a r x σ τ : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hx : 0 < x) (hσ : 0 < σ) (hτ : 0 < τ) :
    mellinInv σ (mellinSymbol a r) x = mellinInv τ (mellinSymbol a r) x := by
  let f := inverseIntegrand a r x
  let H := fun t : ℝ => ∫ u in σ..τ, f (vertical u t)
  let V := fun (u T : ℝ) => ∫ t in (-T)..T, f (vertical u t)
  let L := fun u : ℝ => ∫ t : ℝ, f (vertical u t)
  obtain ⟨C,hC⟩ := strip_decay ha hr hx hσ hτ
  have hH (t : ℝ) : ‖H t‖ ≤ C*(1+|t|)^(-r) * |τ-σ| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => hC u (uIoc_subset_uIcc hu) t
  have hb : Tendsto (fun t : ℝ => C*(1+t)^(-r) * |τ-σ|) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop hr).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    simpa [Function.comp_def] using (hpow.const_mul C).mul_const |τ-σ|
  have htop : Tendsto H atTop (𝓝 0) := squeeze_zero_norm' (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa only [abs_of_nonneg ht] using hH t) hb
  have hbot : Tendsto (fun t : ℝ => H (-t)) atTop (𝓝 0) := squeeze_zero_norm' (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa only [abs_neg, abs_of_nonneg ht] using hH (-t)) hb
  have hv (u : ℝ) (hu : 0 < u) : Tendsto (V u) atTop (𝓝 (L u)) :=
    intervalIntegral_tendsto_integral (inverseIntegrand_verticalIntegrable ha hr hx hu)
      tendsto_neg_atTop_atBot tendsto_id
  have hrect (T : ℝ) : H (-T) - H T + I • V τ T - I • V σ T = 0 := by
    have h := integral_boundary_rect_eq_zero_of_differentiableOn f (vertical σ (-T)) (vertical τ T) (by
      intro z hz
      have hz' : z.re ∈ uIcc σ τ := by simpa only [mem_preimage, vertical_re] using hz.1
      exact (differentiableAt_inverseIntegrand ha hx r ((lt_min hσ hτ).trans_le hz'.1)).differentiableWithinAt)
    simp only [vertical_re, vertical_im] at h
    dsimp only [H, V, vertical]
    exact h
  have ht := ((hbot.sub htop).add ((hv τ hτ).const_smul I)).sub ((hv σ hσ).const_smul I)
  simp only [sub_self, zero_add, hrect] at ht
  have he := tendsto_nhds_unique ht tendsto_const_nhds
  have hL : L σ = L τ := by
    have hi : I * L τ = I * L σ := sub_eq_zero.mp he
    exact (mul_left_cancel₀ I_ne_zero hi).symm
  unfold mellinInv
  exact congrArg ((1 / (2*Real.pi)) • ·) hL


def inverseKernel (a r x : ℝ) : ℂ := mellinInv 1 (mellinSymbol a r) x

theorem inverseKernel_eq_line {a r x σ : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x)
    (hσ : 0 < σ) : inverseKernel a r x = mellinInv σ (mellinSymbol a r) x :=
  mellinInv_symbol_line_independent ha hr hx one_pos hσ

theorem norm_inverseKernel_le {a r x σ : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x)
    (hσ : 0 < σ) : ‖inverseKernel a r x‖ ≤ lineMass a r σ * x ^ (-σ) := by
  rw [inverseKernel_eq_line ha hr hx hσ]
  exact norm_mellinInv_le hx

end Fujii
