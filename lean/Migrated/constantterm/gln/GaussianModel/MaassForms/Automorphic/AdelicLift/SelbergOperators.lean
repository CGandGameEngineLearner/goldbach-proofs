-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Statement

noncomputable section
namespace Maass.Automorphic.Lift
open UpperHalfPlane Filter Topology MeasureTheory Set
open scoped MatrixGroups Laplacian ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℝ → ℝ} {f : ℍ → ℝ}

def IsSmooth (f : ℍ → E) : Prop := ∀ z : ℍ, ContDiffAt ℝ ∞ (f ∘ ofComplex) z

theorem eventually_coe {P : ℂ → Prop} {z : ℍ} (h : ∀ᶠ w : ℍ in 𝓝 z, P w) : ∀ᶠ w in 𝓝 (z : ℂ), P w := by
  rwa [← isOpenEmbedding_coe.map_nhds_eq]

theorem IsSmooth.continuous {f : ℍ → E} (h : IsSmooth f) : Continuous f := continuous_iff_continuousAt.2 fun z => by
  simpa [Function.comp_def] using (h z).continuousAt.comp continuous_coe.continuousAt

def dir (v : ℂ) (F : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ F z v

def Smooth₂ (K : ℂ → ℂ → ℝ) : Prop := ∀ z w : ℍ, ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => K p.1 p.2) (z, w)

namespace Smooth₂
variable {K : ℂ → ℂ → ℝ} {c : Set ℍ}

theorem left (h : Smooth₂ K) (z w : ℍ) : ContDiffAt ℝ ∞ (K · w) z := (h z w).comp (f := fun z => (z, (w : ℂ))) _ (by fun_prop)

theorem continuous (h : Smooth₂ K) (z : ℍ) : Continuous fun w : ℍ => K z w := continuous_iff_continuousAt.2 fun w =>
  (h z w).continuousAt.comp (f := fun w : ℍ => ((z : ℂ), (w : ℂ))) (by fun_prop)

theorem total (h : Smooth₂ K) (z w : ℍ) : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => fderiv ℝ (K · p.2) p.1) (z, w) :=
  ContDiffAt.fderiv (n := ∞) (f := fun (p : ℂ × ℂ) x => K x p.2) ((h z w).comp (f := fun q : (ℂ × ℂ) × ℂ => (q.2, q.1.2)) ((z, w), z) (by fun_prop))
    contDiffAt_fst le_rfl

theorem der (h : Smooth₂ K) (v) : Smooth₂ fun z w => dir v (K · w) z := fun z w => (h.total z w).clm_apply contDiffAt_const

theorem dir_integral (h : Smooth₂ K) (k : IsCompact c) (m : Continuous f) (z : ℍ) : DifferentiableAt ℝ (fun z => ∫ w in c, K z w * f w) z ∧
    ∀ v, dir v (fun z => ∫ w in c, K z w * f w) z = ∫ w in c, dir v (K · w) z * f w := by
  have t : Continuous fun p : ℍ × ℍ => f p.2 • fderiv ℝ (K · p.2) p.1 := (m.comp continuous_snd).smul (continuous_iff_continuousAt.2 fun p =>
    (h.total p.1 p.2).continuousAt.comp (f := fun p : ℍ × ℍ => ((p.1 : ℂ), (p.2 : ℂ))) (by fun_prop))
  obtain ⟨s, a, b⟩ := exists_compact_mem_nhds z
  obtain ⟨C, l⟩ := (a.prod k).exists_bound_of_continuousOn t.continuousOn
  have i : IntegrableOn (fun w : ℍ => f w • fderiv ℝ (K · w) z) c := (t.comp (.prodMk_right z)).continuousOn.integrableOn_compact k
  have d := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict c) (F := fun z (w : ℍ) => K z w * f w)
    (F' := fun z (w : ℍ) => f w • fderiv ℝ (K · w) z) (bound := fun _ => C) (isOpenEmbedding_coe.image_mem_nhds.2 b)
    (eventually_coe (.of_forall fun z => ((h.continuous z).mul m).aestronglyMeasurable))
    (((h.continuous z).mul m).continuousOn.integrableOn_compact k) i.1
    (ae_restrict_of_forall_mem k.measurableSet fun w n => forall_mem_image.2 fun z p => l (z, w) ⟨p, n⟩)
    (continuousOn_const.integrableOn_compact k)
    (.of_forall fun w => forall_mem_image.2 fun z _ => ((h.left z w).differentiableAt (by simp)).hasFDerivAt.mul_const _)
  refine ⟨d.differentiableAt, fun v => ?_⟩
  rw [dir, d.fderiv, ContinuousLinearMap.integral_apply i]
  simp [dir, mul_comm]

theorem integral (h : Smooth₂ K) (k : IsCompact c) (m : Continuous f) (z : ℍ) : ContDiffAt ℝ ∞ (fun z => ∫ w in c, K z w * f w) z := by
  have o := isOpen_upperHalfPlaneSet
  refine (contDiffOn_infty.2 fun n => ?_).contDiffAt (o.mem_nhds z.im_pos)
  have d {K} (h : Smooth₂ K) : DifferentiableOn ℝ (fun z => ∫ w in c, K z w * f w) upperHalfPlaneSet := fun z p =>
    (h.dir_integral k m ⟨z, p⟩).1.differentiableWithinAt
  induction n generalizing K with
  | zero => exact contDiffOn_zero.2 (d h).continuousOn
  | succ n i =>
    refine contDiffOn_succ_of_fderiv_apply (n := n) (d h) (by simp) fun v => (i (h.der v)).congr fun z p => ?_
    rw [fderivWithin_of_isOpen o p]
    exact (h.dir_integral k m ⟨z, p⟩).2 v

end Smooth₂

def apart (z w : ℂ) : ℝ := ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) * z.im⁻¹ * w.im⁻¹

theorem apart_eq (z w : ℍ) : apart z w = 2 * Real.cosh (dist z w) - 2 := by
  simp only [cosh_dist', apart, coe_re, coe_im]
  field_simp; ring

theorem dist_le_apart (z w : ℍ) : dist z w ≤ apart z w + 1 := by
  rw [apart_eq, Real.cosh_eq]
  linarith [Real.add_one_le_exp (dist z w), Real.exp_pos (-dist z w)]

structure Test (k : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ k
  compact : HasCompactSupport k

def smear (k : ℝ → ℝ) (f : ℍ → ℝ) (z : ℍ) : ℝ := ∫ w : ℍ, k (apart z w) * f w

namespace Test

theorem der (h : Test k) : Test (deriv k) := ⟨(contDiff_infty_iff_deriv.1 h.1).2, h.2.deriv⟩

theorem smooth₂ (h : Test k) : Smooth₂ fun z w => k (apart z w) := fun z w => by
  have a : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have b : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  refine h.1.contDiffAt.comp _ ?_
  unfold apart
  fun_prop (disch := exact im_ne_zero _)

theorem radius (h : Test k) : ∃ R, ∀ z w : ℍ, R < dist z w → k (apart z w) = 0 := by
  obtain ⟨R, l⟩ := h.2.isCompact.bddAbove
  exact ⟨R + 1, fun z w d => image_eq_zero_of_notMem_tsupport fun m => by linarith [l m, dist_le_apart z w]⟩

theorem support (h : Test k) (z : ℍ) : HasCompactSupport fun w : ℍ => k (apart z w) :=
  h.radius.elim fun R l => .intro (isCompact_closedBall z R) fun w n => l z w (by simpa [dist_comm] using n)

theorem eventually (h : Test k) (f) (z : ℍ) : ∀ᶠ R in atTop, smear k f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] fun x => ∫ w in Metric.closedBall z R, k (apart x w) * f w := by
  obtain ⟨R, l⟩ := h.radius
  filter_upwards [eventually_ge_atTop (R + 1)] with S p
  refine eventually_coe ?_
  filter_upwards [Metric.ball_mem_nhds z one_pos] with x (m : dist x z < 1)
  rw [Function.comp_apply, ofComplex_apply, setIntegral_eq_integral_of_forall_compl_eq_zero fun w n => ?_, smear]
  rw [l x w (by linarith [dist_triangle_left w z x, not_le.1 (Metric.mem_closedBall.not.1 n)]), zero_mul]

end Test

theorem Test.smear_add (h : Test k) {g} (a : Continuous f) (b : Continuous g) : smear k (f + g) = smear k f + smear k g := by
  ext z
  have i {f : ℍ → ℝ} (a : Continuous f) := ((h.smooth₂.continuous z).mul a).integrable_of_hasCompactSupport (μ := volume) (h.support z).mul_right
  simpa [smear, mul_add] using integral_add (i a) (i b)

end Maass.Automorphic.Lift
