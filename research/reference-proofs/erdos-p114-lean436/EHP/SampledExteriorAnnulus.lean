module

public import EHP.SampledExteriorRadial
public import EHP.SampledInterior
public import EHP.AnnularCircleAverage

@[expose] public section

noncomputable section

open Polynomial Complex Real MeasureTheory Set Metric Filter

namespace EHP

theorem sampled_exterior_annulus_error (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k : ℕ) (hk : 0 < k) (ψ T : ℝ) (hT : 2 ≤ T) :
    |(1/2:ℝ)*(∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo 2 T,
      ‖p.derivative.eval z/p.eval z‖ *
        (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
          (k:ℝ)*(p.derivative.eval z/p.eval z).arg)))| ≤
      8*Real.pi*(p.natDegree:ℝ)*
        (2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
          ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))*
        (95/117:ℝ)^(p.natDegree+k)/(2*((p.natDegree+k:ℕ):ℝ)-1) := by
  let f := fun z : ℂ => ‖p.derivative.eval z/p.eval z‖ *
    (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
      (k:ℝ)*(p.derivative.eval z/p.eval z).arg))
  let E := fun r : ℝ => circleAverage f 0 r
  have hm : Measurable f := by
    dsimp only [f]
    apply Measurable.mul (by fun_prop)
    exact measurable_const.sub ((continuous_sampledSine k).measurable.comp (by fun_prop))
  have hsub : (fun z : ℂ => ‖z‖) ⁻¹' Ioo 2 T ⊆ closedBall 0 T := by
    intro z hz
    exact mem_closedBall_zero_iff.mpr hz.2.le
  have hi : IntegrableOn f ((fun z : ℂ => ‖z‖) ⁻¹' Ioo 2 T) := by
    have h := ((sampled_interior_integrable p hp.ne_zero k hk ψ T (by linarith)).neg).mono_set hsub
    convert h using 1
    funext z
    simp only [f,Pi.neg_apply]
    ring
  have hpint := integral_annulus_circleAverage f hm 2 T (by norm_num) hi
  have heq : (1/2:ℝ)*(∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo 2 T, f z)=
      ∫ r in Ioo 2 T, Real.pi*r*E r := by
    rw [hpint,← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun r => by dsimp [E]; ring)
  have hrad := sampled_exterior_radial_error p hp hn ξ hξ hunit k hk ψ
  change |(1/2:ℝ)*(∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo 2 T, f z)| ≤ _
  rw [heq]
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi (2:ℝ))] (fun r => Real.pi*r*|E r|) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change 2 < r at hr
    have hr0 : 0 ≤ r := by linarith
    positivity
  calc
    _ ≤ ∫ r in Ioo 2 T, ‖Real.pi*r*E r‖ := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm
        (fun r : ℝ => Real.pi*r*E r) (μ := volume.restrict (Ioo 2 T)))
    _ = ∫ r in Ioo 2 T, Real.pi*r*|E r| := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      dsimp only
      have hr0 : 0 ≤ r := by linarith [hr.1]
      simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg Real.pi_pos.le,abs_of_nonneg hr0]
    _ ≤ ∫ r in Ioi (2:ℝ), Real.pi*r*|E r| :=
      setIntegral_mono_set hrad.1 hnon (Eventually.of_forall (fun r hr => hr.1))
    _ ≤ _ := hrad.2

end EHP
