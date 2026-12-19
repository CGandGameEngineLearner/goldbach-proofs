module

public import EHP.OcticChordDiameter
public import EHP.OcticShortArcToMiddle
public import EHP.SelectedCircleIntervals
public import EHP.Certificates.Generated.FiniteCircle.Interval008

@[expose] public section
noncomputable section
open Polynomial Metric
open scoped ENNReal

namespace EHP
open Certificates

/-- The first eight selected source coefficients, stationarity, and the
diameter chord exclude a maximizer on this closed interval. -/
theorem octic_not_maximizing_middle (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=8)
    (hc : IsCentered p) (hlo : 1/400≤diam (criticalValues p)/2)
    (hhi : diam (criticalValues p)/2≤3/25) :
    ¬ (∀ q : ℂ[X], q.Monic → q.natDegree=8 → length q≤length p) := by
  refine not_maximizing_of_diameter_cover_with_chord_mean 8 (by decide) 8
    FiniteCircle.octicMiddleCells FiniteCircle.octicMiddleCells_checked
    (1589/1000) (21263/10000) (77/100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) octic_universal_energy ?_ ?_ collinear_line_bound_eight
    ?_ ?_ p hp hd hc (by linarith only [hlo]) ?_ ?_
  · apply chordExteriorCoefficientBound_of_energy 8 (by decide) _ (by norm_num)
    exact octic_universal_energy.trans (by norm_num)
  · rw [circleCoefficient_cast]
    norm_num [selectedCircleWeight,Finset.sum_range_succ,selectedSourceCoefficient,
      pochhammerCoefficient,ascPochhammer_succ_eval,Nat.factorial_succ]
  · intro δ _ hδ hδ₀ _
    have hδ' : δ≤3/25 := by simpa only [Rat.cast_div,Rat.cast_ofNat] using hδ
    have hs := pow_le_pow_left₀ hδ₀ hδ' 2
    norm_num [chordMeanFactor] at hs ⊢
    linarith only [hs]
  · convert octic_universal_gap using 1; norm_num
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hlo
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hhi

theorem octic_maximizer_diameter_alternatives (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=8)
    (hc : IsCentered p)
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=8 → length q≤length p)
    (hpos : 0<diam (criticalValues p)) :
    let δ := diam (criticalValues p)/2
    (1/1445<δ ∧ δ<1/400) ∨ (3/25<δ ∧ δ<7/12) := by
  let δ := diam (criticalValues p)/2
  have hcrit := critical_values_on_unit_circle_of_maximal 8 (by decide) p hp hd hm
  have hu (ζ : ℂ) (hz : IsCriticalPoint p ζ) := hcrit _ ⟨ζ,hz,rfl⟩
  have hmod := hm (model 8) (monic_X_pow_sub_C 1 (by decide : 8≠0)) (natDegree_X_pow_sub_C (1 : ℂ))
  have hs : 1/1445 < δ := by
    by_contra! h
    exact (octic_short_arc_strict_to_1445 p hp hd hc hu hpos h).not_ge hmod
  have hl : δ < 7/12 := by
    by_contra! h
    exact (octic_large_diameter_strict_from_seven_twelfths p hp hd hc hu h).not_ge hmod
  by_cases h : δ < 1/400
  · exact Or.inl ⟨hs,h⟩
  · refine Or.inr ⟨?_,hl⟩
    by_contra! hhi
    exact octic_not_maximizing_middle p hp hd hc (le_of_not_gt h) hhi hm

/-- The only positive critical half-diameters still possible for an octic maximizer. -/
theorem octic_maximizer_diameter_interval (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=8)
    (hc : IsCentered p)
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=8 → length q≤length p)
    (hpos : 0<diam (criticalValues p)) :
    3/25 < diam (criticalValues p)/2 ∧ diam (criticalValues p)/2 < 7/12 := by
  rcases octic_maximizer_diameter_alternatives p hp hd hc hm hpos with h | h
  · have hv := critical_values_on_unit_circle_of_maximal 8 (by decide) p hp hd hm
    have hshort := octic_short_arc_strict_to_middle p hp hd hc
      (fun ζ hζ => hv _ ⟨ζ,hζ,rfl⟩) hpos h.2.le
    exact False.elim (hshort.not_ge
      (hm (model 8) (monic_X_pow_sub_C 1 (by decide : 8≠0)) (natDegree_X_pow_sub_C (1 : ℂ))))
  · exact h

end EHP
