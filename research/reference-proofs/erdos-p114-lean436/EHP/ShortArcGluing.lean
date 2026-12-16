module

public import EHP.CurvedTailGeometry
public import EHP.LineDeficitDecomposition
public import EHP.Deformation.MovedRealPartition

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Set Filter Metric
open scoped Topology ENNReal

namespace EHP

/-- The bounded and unbounded comparisons combine into a statement
about the complete moved target line, with all geometric lengths retained. -/
theorem short_arc_comparison_from_errors (p q : ℂ[X]) (hp : p.Monic) (hq : q.Monic)
    (hn : 2 ≤ p.natDegree) (hd : q.natDegree = p.natDegree)
    (hpcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (hqcv : ∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖ ≤ 1)
    (τ R ecore etail ecurve : ℝ) (hτ : 0 < τ) (hR : 1 < R)
    (hs : 1 < curvedRayStart τ R)
    (hcore :
      ((μH[1] (q.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Icc (-R) R)))).toReal -
        (μH[1] ((fun z : ℂ => z^p.natDegree) ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Icc (-R) R)))).toReal) -
      ((μH[1] (p.eval ⁻¹' (Complex.ofReal '' Icc (-R) R))).toReal -
        (μH[1] ((fun z : ℂ => z^p.natDegree) ⁻¹' (Complex.ofReal '' Icc (-R) R))).toReal) ≤ ecore)
    (htail : (∫ r in Ioi R, twoRayRelativeDensity q r) -
      (∫ r in Ioi R, twoRayRelativeDensity p r) ≤ etail)
    (hcurve : curvedTailRelativeChange q τ R ≤ ecurve) :
    lineDeficit p-(ecore+etail+ecurve) ≤
      (μH[1] ((fun z : ℂ => z^p.natDegree) ⁻¹'
        (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ))))).toReal -
      (μH[1] (q.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ))))).toReal := by
  have hnq : 2 ≤ q.natDegree := by omega
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hpartq := inverse_moved_real_partition_toReal q hq hnq τ R hτ hR0.le
  have hpart0 := inverse_moved_real_partition_toReal (X^p.natDegree : ℂ[X])
    (monic_X_pow _) (by simpa using hn) τ R hτ hR0.le
  simp only [eval_pow, eval_X] at hpart0
  have harms := curved_relative_arm_lengths q hq hnq hqcv τ R hτ hR0 hs
  have hstraight := straight_relative_arm_sum q hq hnq hqcv R hR
  have hline := lineDeficit_eq_core_sub_tail p hp hn hpcv R hR
  unfold curvedTailRelativeChange at hcurve
  rw [harms.1, harms.2, hd] at hcurve
  rw [hpart0, hpartq]
  linarith only [hcore, htail, hcurve, hstraight, hline]

end EHP
