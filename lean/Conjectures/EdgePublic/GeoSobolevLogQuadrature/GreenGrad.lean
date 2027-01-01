import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Green

noncomputable section
namespace GSQ
open Set MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace

lemma green_inv_mul {h : ℂ → ℝ} (hh : Continuous h) (hc : HasCompactSupport h) (y : ℂ) :
    Integrable (fun p : ℂ => ‖p-y‖⁻¹ * h p) := by
  have hi : LocallyIntegrable (fun z : ℂ => ‖z‖⁻¹) volume := by
    refine locallyIntegrable_of_norm_le_rpow (α := 1) (C := 1) ?_ ?_ ?_ (by fun_prop)
    · norm_num
    · norm_num
    · exact ae_of_all _ fun z => by simp [Real.rpow_neg_one]
  have ht : HasCompactSupport (fun z : ℂ => h (y + z)) :=
    hc.comp_homeomorph (Homeomorph.addLeft y)
  have hd : Continuous (fun z : ℂ => h (y + z)) :=
    hh.comp (continuous_const.add continuous_id)
  have hu := hi.integrable_smul_right_of_hasCompactSupport hd ht
  refine (measurePreserving_add_left volume y).integrable_comp ?_ |>.mp ?_
  · exact (((continuous_id.sub continuous_const).norm.measurable.inv).mul hh.measurable).aestronglyMeasurable
  · simpa only [Function.comp_def,add_sub_cancel_left,smul_eq_mul] using hu

lemma green_grad_int {ψ : ℂ → ℝ} (hh : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (y : ℂ) :
    Integrable (fun p : ℂ => fderiv ℝ ψ p (p-y) / ‖p-y‖^2) := by
  have hg := hh.continuous_fderiv (by simp)
  have hu := green_inv_mul hg.norm (hc.fderiv ℝ).norm y
  refine hu.mono' ?_ (ae_of_all _ fun p => ?_)
  · exact ((hg.clm_apply (continuous_id.sub continuous_const)).measurable.div
      (((continuous_id.sub continuous_const).norm.pow 2).measurable)).aestronglyMeasurable
  · by_cases hp : p = y
    · simp [hp]
    have hv := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    rw [norm_div,Real.norm_of_nonneg (sq_nonneg _), div_le_iff₀ (by positivity)]
    exact ((fderiv ℝ ψ p).le_opNorm (p-y)).trans_eq (by field_simp)

namespace Green

def radialDerivative (ψ : ℂ → ℝ) (c : ℂ) (z : ℝ × ℝ) :=
  fderiv ℝ ψ (pt c z.1 z.2) (e z.2)

lemma radialDerivative_cont {ψ : ℂ → ℝ} (hh : ContDiff ℝ 1 ψ) (c : ℂ) :
    Continuous (radialDerivative ψ c) := by
  have he : Continuous e := continuous_iff_continuousAt.mpr fun θ => (e_deriv θ).continuousAt
  exact ((hh.continuous_fderiv (by simp)).comp (pt_cont c).continuous).clm_apply (he.comp continuous_snd)

lemma radialDerivative_eq {ψ : ℂ → ℝ} (hh : ContDiff ℝ 1 ψ) (c : ℂ) (z : ℝ × ℝ) :
    fderiv ℝ (fun w : ℝ × ℝ => ψ (pt c w.1 w.2)) z (1,0) +
      fderiv ℝ (fun _ : ℝ × ℝ => (0:ℝ)) z (0,1) = radialDerivative ψ c z := by
  rw [fderiv_const_apply,zero_apply,add_zero]
  have hg := hh.differentiable (by simp)
  have hf := hg.comp (pt_cont c |>.differentiable (by simp))
  have hs := (hf z).hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))
  exact hs.unique ((hg _).hasFDerivAt.comp_hasDerivAt z.1 (pt_rad c z.1 z.2))

lemma radial_integral {ψ : ℂ → ℝ} (hh : ContDiff ℝ 1 ψ) (c : ℂ) (a b : ℝ) :
    (∫ r in a..b, ∫ θ in (-Real.pi)..Real.pi, radialDerivative ψ c (r,θ)) =
      avg ψ c b - avg ψ c a := by
  let P := fun z : ℝ × ℝ => ψ (pt c z.1 z.2)
  let Q := fun _ : ℝ × ℝ => (0:ℝ)
  have hp : Differentiable ℝ P := (hh.differentiable (by simp)).comp
    ((pt_cont c).differentiable (by simp))
  have hq : Differentiable ℝ Q := differentiable_const _
  have hc : Continuous (fun z => fderiv ℝ P z (1,0) + fderiv ℝ Q z (0,1)) := by
    rw [show (fun z => fderiv ℝ P z (1,0) + fderiv ℝ Q z (0,1)) =
      radialDerivative ψ c from funext (radialDerivative_eq hh c)]
    exact radialDerivative_cont hh c
  have heq := MeasureTheory.integral2_divergence_prod_of_hasFDerivAt P Q
    (fderiv ℝ P) (fderiv ℝ Q) a (-Real.pi) b Real.pi hp.continuous.continuousOn
      hq.continuous.continuousOn (fun z _ => (hp z).hasFDerivAt) (fun z _ => (hq z).hasFDerivAt)
      (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  have hfg (z : ℝ × ℝ) : fderiv ℝ P z (1,0) + fderiv ℝ Q z (0,1) =
      radialDerivative ψ c z := radialDerivative_eq hh c z
  simp only [hfg,show ∀ z, Q z = 0 from fun _ => rfl,intervalIntegral.integral_zero,sub_zero,
    zero_add] at heq
  exact heq

lemma radial_annulus {ψ : ℂ → ℝ} (hh : ContDiff ℝ 1 ψ) (c : ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    (∫ p in annulus c a b, fderiv ℝ ψ p (p-c) / ‖p-c‖^2) =
      avg ψ c b - avg ψ c a := by
  have hg := hh.continuous_fderiv (by simp)
  have hc : ∀ z : ℂ, z ≠ c → ContinuousAt (fun p => fderiv ℝ ψ p (p-c) / ‖p-c‖^2) z :=
    fun z hz => (hg.clm_apply (continuous_id.sub continuous_const)).continuousAt.div
      ((continuous_id.sub continuous_const).norm.pow 2).continuousAt (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)))
  rw [polar_annulus ha hab hc,← radial_integral hh c a b]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [Set.uIcc_of_le hab] at hr
  have hr0 := ha.trans_le hr.1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  change r * (fderiv ℝ ψ (pt c r θ) (pt c r θ-c) / ‖pt c r θ-c‖^2) =
    fderiv ℝ ψ (pt c r θ) (e θ)
  rw [← dist_eq_norm,pt_dist c hr0.le, show pt c r θ-c = r • e θ by simp [pt], map_smul,smul_eq_mul]
  field_simp

end Green

open Green

theorem green_grad {ψ : ℂ → ℝ} (hh : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (y : ℂ) :
    (∫ p : ℂ, fderiv ℝ ψ p (p-y) / ‖p-y‖^2) = -(2 * Real.pi) * ψ y := by
  refine (annulus_ae y).integral_eq_of_tendsto _ (green_grad_int hh hc y) ?_
  have hz : Tendsto ψ (cocompact ℂ) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    refine mem_cocompact.mpr ⟨tsupport ψ,hc,?_⟩
    intro z hz
    exact (image_eq_zero_of_notMem_tsupport hz).symm
  have hd : Tendsto (fun r : ℝ => avg ψ y r - avg ψ y r⁻¹) atTop (𝓝 (-(2*Real.pi) * ψ y)) := by
    simpa only [Function.comp_def,avg_zero,zero_sub,neg_mul] using
      (avg_decay hz y).sub ((avg_cont hh.continuous y).continuousAt.tendsto.comp tendsto_inv_atTop_zero)
  refine hd.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  exact (radial_annulus hh y (inv_ann hr).1 (inv_ann hr).2).symm

theorem green_grad_vector {ψ : ℂ → ℝ} (hh : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    {V : ℂ → ℂ} (hV : ∀ p u, fderiv ℝ ψ p u = ⟪u,V p⟫) (y : ℂ) :
    Integrable (fun p => ⟪p-y,V p⟫ / ‖p-y‖^2) ∧
    (∫ p : ℂ, ⟪p-y,V p⟫ / ‖p-y‖^2) = -(2 * Real.pi) * ψ y := by
  simp only [← hV]
  exact ⟨green_grad_int hh hc y,green_grad hh hc y⟩

end GSQ
