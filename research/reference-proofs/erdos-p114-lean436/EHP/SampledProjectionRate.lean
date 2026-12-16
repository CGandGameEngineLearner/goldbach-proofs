module

public import EHP.RotatedProjectionRate
public import EHP.TruncatedCountMeasurability
public import EHP.SampledIntersections

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal

namespace EHP

def sampledProjectionDeficit (p : ℂ[X]) (k : ℕ) (ψ θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-polynomialAngularCount p (ψ-(k:ℝ)*θ) θ h

theorem measurable_sampledProjectionDeficit (p : ℂ[X]) (k : ℕ) (ψ : ℝ) :
    Measurable (sampledProjectionDeficit p k ψ) := by
  have hm : Measurable (fun v : ℝ × ℝ =>
      polynomialAngularCount p (ψ-(k:ℝ)*v.1) v.1 v.2) := by
    simpa only [Function.comp_def] using! (measurable_polynomialAngularCount p).comp
      (show Measurable (fun v : ℝ × ℝ => (ψ-(k:ℝ)*v.1,v)) by fun_prop)
  exact (measurable_const.sub hm).lintegral_prod_right

theorem sampled_projection_uniform_rate (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hc : IsCentered p) (k : ℕ) (ψ : ℝ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ᵐ θ : ℝ,
      sampledProjectionDeficit p k ψ θ<⊤ ∧ ∀ T : ℝ, R ≤ T →
        |modelProjectionSlope p.natDegree (θ-(ψ-(k:ℝ)*θ)/(p.natDegree:ℝ))*T-
          projectionLength (targetDiskLineSlice p (ψ-(k:ℝ)*θ) T) θ-
          (sampledProjectionDeficit p k ψ θ).toReal|≤C/T := by
  obtain ⟨C,R,hC,hR,hr⟩ := exists_rotated_projection_uniform_rate p hp hn hc
  refine ⟨C,R,hC,hR,?_⟩
  filter_upwards [ae_sampled_directions p.natDegree k hn ψ] with θ hθ
  have hm : (p.natDegree:ℝ)≠0 := by exact_mod_cast hn.ne'
  have he : (p.natDegree:ℝ)*((ψ-(k:ℝ)*θ)/(p.natDegree:ℝ))=ψ-(k:ℝ)*θ := by field_simp
  have hh (T : ℝ) (hT : R≤T) := hr ((ψ-(k:ℝ)*θ)/(p.natDegree:ℝ)) θ T hT hθ.1 hθ.2
  simp only [he] at hh
  exact ⟨(hh R le_rfl).1,fun T hT => (hh T hT).2⟩

end EHP
