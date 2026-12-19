module

public import EHP.LargeAffineLineDeficit
public import EHP.Deformation.FirstExcessMass

@[expose] public section

noncomputable section

open Polynomial Metric Set
open scoped ENNReal

namespace EHP

/-- The geometric line bound with constant 4/5 contributes directly to the
circle mass. The estimate retains the first coefficient contribution. -/
theorem large_degree_circle_mass (n : ℕ) (hn : 256 ≤ n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1) :
    length p + ENNReal.ofReal (sourceCoefficientExcess p n (fun _ => deformationQuotient p) 1) +
      ENNReal.ofReal ((4/5:ℝ) * (diam (criticalValues p) / 2) ^ (n : ℝ)⁻¹) ≤
        ENNReal.ofReal (mobiusUniversalBound n) := by
  apply length_add_first_excess_diameter_le_of_line_bound n (by omega) (4/5) (by norm_num)
    ?_ p hp hd hc hcv
  rintro F hF hdeg _ ⟨x, hx, y, hy, hxy⟩ w₀ u hu _
  have hdpos : 0 < diam (criticalValues F) :=
    (dist_pos.mpr hxy).trans_le
      (dist_le_diam_of_mem (criticalValues_finite F (by omega)).isCompact.isBounded hx hy)
  simpa only [hdeg] using (large_affine_line_deficit F hF (by omega) hdpos w₀ u hu).le

theorem large_degree_length_add_diameter (n : ℕ) (hn : 256 ≤ n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1) :
    length p + ENNReal.ofReal ((4/5:ℝ) * (diam (criticalValues p) / 2) ^ (n : ℝ)⁻¹) ≤
      ENNReal.ofReal (mobiusUniversalBound n) :=
  (add_le_add (le_add_right (le_refl (length p))) (le_refl _)).trans
    (large_degree_circle_mass n hn p hp hd hc hcv)

end EHP
