module

public import EHP.Certificates.FiniteInterpolation
public import EHP.Certificates.Generated.Interpolation.Coverage050To255
public import EHP.LargeDegreeComparison

@[expose] public section
open Polynomial Metric

namespace EHP

/-- Sharp length comparison and both directions of equality for arbitrary
monic complex polynomials of every degree at least fifty. -/
theorem fifty_degree_comparison_and_equality (n : ℕ) (hn : 50≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  by_cases hhi : n≤255
  · obtain ⟨w,hw⟩ := finite_interpolation_witness_50_255 n hn hhi
    exact w.comparison n hw p hp hd
  · exact ⟨large_degree_length_comparison n (by omega) p hp hd,
      large_degree_equality_classification n (by omega) p hp hd⟩

/-- The same certificates bound the deficit on every affine target line,
whether or not it contains a critical value. -/
theorem fifty_degree_affine_line_deficit (F : ℂ[X]) (hF : F.Monic) (hn : 50≤F.natDegree)
    (hD : 0<diam (criticalValues F)) (w₀ u : ℂ) (hu : ‖u‖=1) :
    (4/5:ℝ)*(diam (criticalValues F)/2)^(F.natDegree:ℝ)⁻¹ < affineLineDeficit F w₀ u := by
  by_cases hhi : F.natDegree≤255
  · obtain ⟨w,hw⟩ := finite_interpolation_witness_50_255 F.natDegree hn hhi
    exact affine_line_deficit_of_normalized_diameter F hF (by omega) hD (4/5)
      (fun G hG hdG hcG hDG => w.line_deficit F.natDegree hw G hG hdG hcG hDG) w₀ u hu
  · exact large_affine_line_deficit F hF (by omega) hD w₀ u hu

end EHP
