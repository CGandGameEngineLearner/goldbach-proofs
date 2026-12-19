module

public import EHP.NonicChordCoefficient
public import EHP.NonicShortArcEstimate
public import EHP.Certificates.Generated.FiniteCircle.Shifted009
public import EHP.TenDegreeComparison

@[expose] public section
noncomputable section
open Polynomial Metric
open scoped ENNReal

namespace EHP
open Certificates

private theorem nonic_chord_lower : ChordExteriorCoefficientBound 9 (28/25) := by
  intro p hp hd hc hu c δ hδ hsmall hsq hball g H hg0 hga hg hH0 hHa hH
  convert nonic_chord_exterior_coefficient p hp hd hc hu c δ hδ hsmall hsq hball
    g H hg0 hga hg hH0 hHa hH using 1; norm_num

/-- The sharper signed coefficient estimate excludes the remaining interval. -/
theorem nonic_not_maximizing_shifted (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=9)
    (hc : IsCentered p) (hlo : 1/6≤diam (criticalValues p)/2)
    (hhi : diam (criticalValues p)/2≤9/25) :
    ¬ (∀ q : ℂ[X], q.Monic → q.natDegree=9 → length q≤length p) := by
  refine not_maximizing_of_diameter_cover_of_chord 9 (by decide) 8
    FiniteCircle.nonicShiftedCells FiniteCircle.nonicShiftedCells_checked
    (61/40) (2443/1000) (41/50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) nonic_universal_energy ?_ ?_
    collinear_line_bound_nine (by norm_num) ?_ p hp hd hc (by linarith) ?_ ?_
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using nonic_chord_lower
  · rw [circleCoefficient_cast]
    norm_num [selectedCircleWeight,Finset.sum_range_succ,selectedSourceCoefficient,
      pochhammerCoefficient,ascPochhammer_succ_eval,Nat.factorial_succ]
  · convert nonic_universal_gap using 1; norm_num
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hlo
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using hhi

/-- Sharp comparison and every equality case for arbitrary monic nonics. -/
theorem degree_nine_comparison_and_equality (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=9) :
    length p ≤ length (model 9) ∧ (length p=length (model 9) ↔ IsExtremalForm 9 p) := by
  apply comparison_and_equality_of_maximizer_positive_diameter 9 (by decide) _ p hp hd
  intro q hq hdq hc _ hpos hm
  obtain ⟨hlo,hhi⟩ := nonic_maximizer_diameter_interval q hq hdq hc hm hpos
  exact False.elim (nonic_not_maximizing_shifted q hq hdq hc hlo.le
    (hhi.le.trans (by norm_num)) hm)

theorem comparison_and_equality_of_degree_ge_9 (n : ℕ) (hn : 9≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p ≤ length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  by_cases h : n=9
  · rw [h]
    exact degree_nine_comparison_and_equality p hp (hd.trans h)
  · exact comparison_and_equality_of_degree_ge_10 n (by omega) p hp hd

end EHP
