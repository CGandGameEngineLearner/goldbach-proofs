module

public import EHP.SamplingCells
public import EHP.PlaneLineCoordinates

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal

namespace EHP

theorem lintegral_plane_real_coordinates (g : ℂ → ℝ≥0∞)
    (hg : AEMeasurable g volume) :
    (∫⁻ z : ℂ, g z) = ∫⁻ x : ℝ, ∫⁻ y : ℝ, g ((x : ℂ)+(y : ℂ)*Complex.I) := by
  let e := Complex.measurableEquivRealProd.symm
  have hp : MeasurePreserving e (volume : Measure (ℝ × ℝ)) (volume : Measure ℂ) :=
    Complex.volume_preserving_equiv_real_prod.symm _
  have hm : AEMeasurable (fun v : ℝ × ℝ => g (e v)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hg.comp_quasiMeasurePreserving hp.quasiMeasurePreserving
  calc
    _ = ∫⁻ v : ℝ × ℝ, g (e v) :=
      (hp.lintegral_comp_emb e.measurableEmbedding g).symm
    _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, g (e (x,y)) := by
      rw [Measure.volume_eq_prod,lintegral_prod _ hm]
    _ = _ := by
      congr 1
      funext x
      congr 1
      funext y
      congr 1
      apply Complex.ext <;> simp [e]

theorem sampledPointCount_integral (p : ℂ[X]) (hn : 0 < p.natDegree)
    (k : ℕ) (hk : 0 < k) (S : Set ℂ) (hS : MeasurableSet S) :
    (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, sampledPointCount p.eval S k θ h) =
      ∫⁻ z in S, ENNReal.ofReal (‖p.derivative.eval z/p.eval z‖*
        sampledSine k (Real.pi/2-projectiveArgument (p.eval z)+
          (k : ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
  let g : ℂ → ℝ≥0∞ := fun y => ∑ j ∈ Finset.range k,
    planeFiberCount (samplingPlaneMap p.eval k j)
      (S \ {z : ℂ | (p.eval z).re=0}) y
  have hg : AEMeasurable g volume := by
    exact Finset.aemeasurable_fun_sum (Finset.range k)
      (fun j _ => sampling_branch_count_aemeasurable p k j S hS)
  have he : (fun θ : ℝ => ∫⁻ h : ℝ, g ((θ : ℂ)+(h : ℂ)*Complex.I)) =ᵐ[volume]
      (Ioo (0 : ℝ) Real.pi).indicator (fun θ => ∫⁻ h : ℝ, sampledPointCount p.eval S k θ h) := by
    filter_upwards [sampling_count_sum_ae p.eval S k hk] with θ hθ
    by_cases hi : θ ∈ Ioo (0 : ℝ) Real.pi
    · rw [Set.indicator_of_mem hi]
      apply lintegral_congr
      intro h
      simpa only [Set.indicator_of_mem hi] using hθ h
    · rw [Set.indicator_of_notMem hi]
      have hz : (fun h : ℝ => g ((θ : ℂ)+(h : ℂ)*Complex.I)) = fun _ => 0 := by
        funext h
        simpa only [Set.indicator_of_notMem hi] using hθ h
      rw [hz,lintegral_zero]
  rw [← sampling_area_density p hn k S hS]
  change _ = ∫⁻ y : ℂ, g y
  rw [lintegral_plane_real_coordinates g hg,lintegral_congr_ae he,
    lintegral_indicator measurableSet_Ioo]

end EHP
