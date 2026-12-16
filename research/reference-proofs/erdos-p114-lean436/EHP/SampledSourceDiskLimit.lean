module

public import EHP.CenteredCutoffIntegral
public import EHP.SampledDensityBounds
public import EHP.SampledTruncatedLimit

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace EHP

theorem sampled_source_disk_limit (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (hc : IsCentered p) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ : ℝ) :
    Tendsto (fun T : ℝ => 2*(p.natDegree:ℝ)*T-
      (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖*
        sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)))
      atTop (𝓝 (sampledLineDeficit p k ψ).toReal) := by
  let f := fun z : ℂ => ‖p.derivative.eval z/p.eval z‖*
    sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)
  have hD := (sampled_target_truncation_limit p hp (by omega) hc k hk ψ).2
  have hd := sampledSine_denominator_pos k hk
  have he := centered_cutoff_integral_limit p hp hn hc f
    (sampled_density_integrable p hp.ne_zero k hk ψ)
    (2*(p.natDegree:ℝ)/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))) 2
    (by positivity) (by norm_num)
    (sampled_density_unit_root_tail p hp (by omega) ξ hξ hunit k hk ψ)
  have h := hD.add (he.const_mul (1/2:ℝ))
  simp only [mul_zero,add_zero] at h
  convert h using 1
  funext T
  dsimp only [f]
  ring

end EHP
