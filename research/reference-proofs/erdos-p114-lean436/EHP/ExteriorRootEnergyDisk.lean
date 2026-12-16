module

public import EHP.SampledDiskError
public import EHP.RootEnergyDisk

@[expose] public section
noncomputable section

open Polynomial Complex Real MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace EHP

private theorem circleAverage_single_pole (a : ℂ) (r : ℝ) (ha : ‖a‖<r) :
    circleAverage (fun z : ℂ => z/(z-a)) 0 r=1 := by
  have hr := (norm_nonneg a).trans_lt ha
  rw [circleAverage_eq_circleIntegral hr.ne']
  have hk : (∮ z in C(0,r), (z-0)⁻¹ • (z/(z-a))) =
      ∮ z in C(0,r), (z-a)⁻¹ := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hzn := mem_sphere_zero_iff_norm.mp hz
    have hz₀ : z≠0 := norm_ne_zero_iff.mp (hzn.trans_ne hr.ne')
    simp [sub_zero,smul_eq_mul,div_eq_mul_inv,hz₀]
  rw [hk,circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.mpr ha)]
  rw [smul_eq_mul]
  exact inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])

/-- Outside all the zeros the radial component of the logarithmic
derivative has circle mean equal to the degree divided by the radius. -/
theorem root_radial_projection_mean (p : ℂ[X]) (hp : p.Monic) (hn : 0<p.natDegree)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (hunit : ∀ j, ‖ξ j‖≤1) (r : ℝ) (hr : 1<r) :
    circleAverage (fun z : ℂ => (z*(p.derivative.eval z/p.eval z)).re/‖z‖) 0 r =
      (p.natDegree:ℝ)/r := by
  have hr₀ : 0<r := by linarith
  let f (z : ℂ) := z*(p.derivative.eval z/p.eval z)
  have hnz (z : ℂ) (hz : z∈sphere 0 r) : p.eval z≠0 :=
    (polynomial_exterior_nonzero p hp hn ξ hξ hunit z
      (by rwa [mem_sphere_zero_iff_norm.mp hz])).1
  have hcont : ContinuousOn f (sphere 0 r) :=
    continuousOn_id.mul (p.derivative.continuous.continuousOn.div p.continuous.continuousOn hnz)
  have hmean : circleAverage f 0 r=(p.natDegree:ℂ) := by
    calc
      _ = circleAverage (fun z : ℂ => ∑ j, z/(z-ξ j)) 0 r := by
        apply circleAverage_congr_sphere
        intro z hz
        rw [abs_of_pos hr₀] at hz
        simpa only [f,mul_div_assoc] using root_enumeration_directional_logarithmic_derivative
          p ξ hξ z z (hnz z hz)
      _ = ∑ j, circleAverage (fun z : ℂ => z/(z-ξ j)) 0 r := by
        apply circleAverage_fun_sum
        intro j _
        apply ContinuousOn.circleIntegrable hr₀.le
        apply continuousOn_id.div (continuousOn_id.sub continuousOn_const)
        intro z hz
        change z - ξ j ≠ 0
        apply sub_ne_zero.mpr
        intro he
        have hnorm := mem_sphere_zero_iff_norm.mp hz
        rw [he] at hnorm
        exact ((hunit j).trans_lt hr).ne hnorm
      _ = _ := by simp only [circleAverage_single_pole _ r ((hunit _).trans_lt hr),
          Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hreal := Complex.reCLM.circleAverage_comp_comm (hcont.circleIntegrable hr₀.le)
  simp only [Function.comp_def,Complex.reCLM_apply,hmean,Complex.natCast_re] at hreal
  calc
    _ = circleAverage (fun z : ℂ => r⁻¹ • (f z).re) 0 r := by
      apply circleAverage_congr_sphere
      intro z hz
      rw [abs_of_pos hr₀] at hz
      change (f z).re / ‖z‖ = r⁻¹ • (f z).re
      rw [mem_sphere_zero_iff_norm.mp hz,div_eq_inv_mul,smul_eq_mul]
    _ = _ := by rw [circleAverage_fun_smul,hreal,smul_eq_mul,div_eq_inv_mul]

private theorem radial_projection_norm_bound (z v : ℂ) : |(z*v).re/‖z‖|≤‖v‖ := by
  by_cases hz : z=0
  · simp [hz]
  · rw [abs_div,abs_of_nonneg (norm_nonneg z)]
    apply (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr
    simpa only [norm_mul,mul_comm] using Complex.abs_re_le_norm (z*v)

/-- The integral of the norm over a root-free annulus is at least the
integral for a power of the same degree. -/
theorem logDerivative_annulus_lower (p : ℂ[X]) (hp : p.Monic) (hn : 0<p.natDegree)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (hunit : ∀ j, ‖ξ j‖≤1) (a b : ℝ) (ha : 1≤a) (hab : a≤b) :
    2*Real.pi*(p.natDegree:ℝ)*(b-a) ≤
      ∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b, ‖p.derivative.eval z/p.eval z‖ := by
  let V (z : ℂ) := p.derivative.eval z/p.eval z
  let f (z : ℂ) := (z*V z).re/‖z‖
  let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b
  have him : Measurable f := by dsimp [f,V]; fun_prop
  have hi : IntegrableOn (fun z => ‖V z‖) S :=
    (integrable_logDerivative_norm_disk p hp.ne_zero 0 b (by linarith)).mono_set
      (fun _ hz => mem_closedBall_zero_iff.mpr hz.2.le)
  have hfi : IntegrableOn f S := hi.mono' him.aestronglyMeasurable
    (Eventually.of_forall (fun z => radial_projection_norm_bound z (V z)))
  have hproj := integral_annulus_circleAverage f him a b (by linarith) hfi
  have he : (∫ r in Ioo a b, 2*Real.pi*r*circleAverage f 0 r) =
      ∫ _r in Ioo a b, 2*Real.pi*(p.natDegree:ℝ) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only [f,V]
    rw [root_radial_projection_mean p hp hn ξ hξ hunit r (ha.trans_lt hr.1)]
    field_simp [(by linarith [hr.1] : r≠0)]
  rw [he,setIntegral_const,Real.volume_real_Ioo_of_le hab,smul_eq_mul,mul_comm (b-a)] at hproj
  exact hproj.ge.trans (integral_mono_ae hfi hi
    (Eventually.of_forall (fun z => (le_abs_self _).trans (radial_projection_norm_bound z (V z)))))

end EHP
