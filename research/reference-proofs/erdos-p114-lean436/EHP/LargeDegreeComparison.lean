module

public import EHP.ShortArcDiameterTransfer
public import EHP.CriticalDiameterExtremizer
public import EHP.LargeDegreeDiameter

@[expose] public section
noncomputable section
open Polynomial Complex Metric

namespace EHP

theorem large_degree_positive_diameter_strict (n : ℕ) (hn : 256≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (hunit : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) : length p<length (model n) := by
  by_contra! hL
  have hsmall := (large_degree_competitor_diameter n hn p hp hd hc hunit hL).trans
    (large_degree_exponential_cutoff n hn)
  apply (not_lt_of_ge hL)
  apply short_arc_strict_of_normalized_line_bound n (by omega) _ p hp hd hc hunit hpos hsmall.le
  intro q hq hdq hdiam _
  have hh := large_affine_line_deficit q hq (by omega) (by rw [hdiam]; norm_num) 0 1 (by simp)
  have he : affineLineDeficit q 0 1=lineDeficit q := by
    simp only [affineLineDeficit,lineDeficit,affineLineTruncation,inverseLineTruncation,one_mul,zero_add]
  rw [hdiam,he,show (2:ℝ)/2 = 1 by norm_num,Real.one_rpow,mul_one] at hh
  linarith

/-- The original circle comparison, with no critical-value or centering
assumptions on the polynomial. -/
theorem large_degree_length_comparison (n : ℕ) (hn : 256≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p ≤ length (model n) :=
  (comparison_and_equality_of_positive_diameter n (by omega)
    (large_degree_positive_diameter_strict n hn) p hp hd).1

/-- Classification of every equality case in the same range. -/
theorem large_degree_equality_classification (n : ℕ) (hn : 256≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p = length (model n) ↔ IsExtremalForm n p :=
  (comparison_and_equality_of_positive_diameter n (by omega)
    (large_degree_positive_diameter_strict n hn) p hp hd).2

end EHP
