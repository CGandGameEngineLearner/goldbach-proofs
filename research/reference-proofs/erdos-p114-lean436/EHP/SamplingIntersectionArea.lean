module

public import EHP.SamplingMultiplicity
public import EHP.PolynomialAngularCount

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal

namespace EHP

theorem sampledPointCount_eq_curve_ae (p : ℂ[X]) (hp : p ≠ 0)
    (S : Set ℂ) (k : ℕ) (θ : ℝ) :
    ∀ᵐ h : ℝ, sampledPointCount p.eval S k θ h =
      curveIntersectionCount {z : ℂ | z ∈ S ∧
        (Complex.exp (-((Real.pi/2-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*p.eval z).im=0} θ h := by
  filter_upwards [ae_source_lines_miss_roots p hp θ] with h hh
  apply congrArg (fun A : Set ℂ => (A.encard : ℝ≥0∞))
  ext z
  constructor
  · rintro ⟨hz,hn,he,hproj⟩
    exact ⟨⟨hz,he⟩,hproj⟩
  · rintro ⟨⟨hz,he⟩,hproj⟩
    obtain ⟨x,hx⟩ := exists_rotated_line_parameter θ h z hproj
    refine ⟨hz,?_,he,hproj⟩
    simpa only [hx] using hh x

theorem sampling_intersection_area (p : ℂ[X]) (hn : 0 < p.natDegree)
    (k : ℕ) (hk : 0 < k) (S : Set ℂ) (hS : MeasurableSet S) :
    (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount {z : ℂ | z ∈ S ∧
        (Complex.exp (-((Real.pi/2-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*p.eval z).im=0} θ h) =
      ∫⁻ z in S, ENNReal.ofReal (‖p.derivative.eval z/p.eval z‖*
        sampledSine k (Real.pi/2-projectiveArgument (p.eval z)+
          (k : ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
  rw [← sampledPointCount_integral p hn k hk S hS]
  apply lintegral_congr
  intro θ
  apply lintegral_congr_ae
  filter_upwards [sampledPointCount_eq_curve_ae p (ne_zero_of_natDegree_gt hn) S k θ]
    with h hh
  exact hh.symm

theorem sampledSine_projectiveArgument (k : ℕ) (hk : 0 < k)
    (z : ℂ) (hz : z.re ≠ 0) (w : ℝ) :
    sampledSine k (w-projectiveArgument z) = sampledSine k (w-z.arg) := by
  have hn : z≠0 := fun he => hz (by rw [he]; rfl)
  have hzero := (projectiveArgument_fiber z hn (projectiveArgument z)
    (projectiveArgument_mem z)).mp ⟨hz,rfl⟩
  have hs : Real.sin (-projectiveArgument z+z.arg)=0 := by
    have he := imaginary_rotated_product z (-projectiveArgument z)
    have hh : ‖z‖*Real.sin (-projectiveArgument z+z.arg)=0 := by
      rw [← he]
      simpa only [Complex.ofReal_neg] using hzero
    exact (mul_eq_zero.mp hh).resolve_left (norm_ne_zero_iff.mpr hn)
  obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp hs
  rw [show w-projectiveArgument z=(w-z.arg)+(j : ℝ)*Real.pi by linarith]
  exact ((sampledSine_periodic k hk).int_mul j) (w-z.arg)

theorem sampling_intersection_area_arg (p : ℂ[X]) (hn : 0 < p.natDegree)
    (k : ℕ) (hk : 0 < k) (S : Set ℂ) (hS : MeasurableSet S) :
    (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount {z : ℂ | z ∈ S ∧
        (Complex.exp (-((Real.pi/2-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*p.eval z).im=0} θ h) =
      ∫⁻ z in S, ENNReal.ofReal (‖p.derivative.eval z/p.eval z‖*
        sampledSine k (Real.pi/2-(p.eval z).arg+
          (k : ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
  rw [sampling_intersection_area p hn k hk S hS]
  apply lintegral_congr_ae
  have ha : ∀ᵐ z : ℂ, (p.eval z).re≠0 := by
    exact compl_mem_ae_iff.mpr (polynomial_inverse_imaginary_line_volume_zero p hn)
  filter_upwards [ha.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
  congr 2
  convert sampledSine_projectiveArgument k hk (p.eval z) hz
    (Real.pi/2+(k : ℝ)*(p.derivative.eval z/p.eval z).arg) using 1 <;> congr 1 <;> ring

end EHP
