module

public import EHP.NonicCircleDiameter
public import EHP.SelectedCircleIntervals
public import EHP.Certificates.Generated.FiniteCircle.Interval009

@[expose] public section
noncomputable section

open Polynomial Metric
open scoped ENNReal

namespace EHP
open Certificates

/-- Eight selected exterior modes exclude the entire closed interval,
including its endpoints, for the half-diameter of a maximizing nonic. -/
theorem nonic_not_maximizing_middle (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 9) (hc : IsCentered p)
    (hlo : 1/1700 ≤ diam (criticalValues p)/2) (hhi : diam (criticalValues p)/2 ≤ 1/6) :
    ¬ (∀ q : ℂ[X], q.Monic → q.natDegree = 9 → length q ≤ length p) := by
  refine not_maximizing_of_diameter_cover 9 (by decide) 8
    FiniteCircle.nonicMiddleCells FiniteCircle.nonicMiddleCells_checked
    (61/40) (2443/1000) (41/50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) nonic_universal_energy (by norm_num) ?_
    collinear_line_bound_nine (by norm_num) ?_ p hp hd hc (by linarith) ?_ ?_
  · rw [circleCoefficient_cast]
    norm_num [selectedCircleWeight, Finset.sum_range_succ, selectedSourceCoefficient,
      pochhammerCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ]
  · convert nonic_universal_gap using 1; norm_num
  · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hlo
  · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hhi

/-- Every centered maximizing nonic with distinct critical values
has half-diameter in one of the two remaining open intervals. -/
theorem nonic_maximizer_diameter_alternatives (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 9) (hc : IsCentered p)
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree = 9 → length q ≤ length p)
    (hpos : 0 < diam (criticalValues p)) :
    (1/3601 < diam (criticalValues p)/2 ∧ diam (criticalValues p)/2 < 1/1700) ∨
    (1/6 < diam (criticalValues p)/2 ∧ diam (criticalValues p)/2 < (89/100:ℝ)^9) := by
  have hu := critical_values_on_unit_circle_of_maximal 9 (by decide) p hp hd hm
  have hv (ζ : ℂ) (hζ : IsCriticalPoint p ζ) := hu _ ⟨ζ,hζ,rfl⟩
  have hmod := hm (model 9) (monic_X_pow_sub_C 1 (by decide : 9 ≠ 0)) (natDegree_X_pow_sub_C (1 : ℂ))
  have hlow : 1/3601 < diam (criticalValues p)/2 := by
    by_contra! h
    exact (not_lt_of_ge hmod) (nonic_short_arc_strict p hp hd hc hv hpos h)
  have hhigh : diam (criticalValues p)/2 < (89/100:ℝ)^9 := by
    by_contra! h
    exact (not_lt_of_ge hmod) (nonic_large_diameter_strict p hp hd hc hv h)
  by_cases hs : diam (criticalValues p)/2 < 1/1700
  · exact Or.inl ⟨hlow,hs⟩
  · refine Or.inr ⟨?_,hhigh⟩
    by_contra! h
    exact nonic_not_maximizing_middle p hp hd hc (le_of_not_gt hs) h hm

end EHP
