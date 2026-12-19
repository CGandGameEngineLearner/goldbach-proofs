module

public import EHP.AntipodalCircleMass
public import EHP.CriticalDiameterExtremizer
public import EHP.SixSevenCircleDiameter
public import EHP.SixSevenShortArc

@[expose] public section
noncomputable section
open Polynomial Metric
open scoped ENNReal
namespace EHP

private theorem strict_of_antipodal_mass (n J : ℕ) (hn : 2≤n) (L gap r : ℝ)
    (hL : 0≤L) (hr : 0≤r)
    (hcost : gap ≤ L*r*antipodalPartialMean n J)
    (hgap : mobiusUniversalBound n < (length (model n)).toReal+gap)
    (hline : CollinearLineBound n L)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hroot : r^n≤diam (criticalValues p)/2) :
    length p < length (model n) := by
  have h := Real.rpow_le_rpow (pow_nonneg hr n) hroot
    (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) n))
  rw [Real.pow_rpow_inv_natCast hr (by omega : n≠0)] at h
  have hlow := hcost.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hL)
    (antipodalPartialMean_nonneg n J))
  have hm := length_add_antipodal_mean_le n hn J L hL hline p hp hd hc hu hpos
  by_contra! bad
  linarith only [hlow,hm,hgap,ENNReal.toReal_mono (length_lt_top p (by omega)).ne bad]

set_option maxHeartbeats 1500000 in
theorem sextic_strict_of_antipodal_mean (hline : CollinearLineBound 6 (73/100))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hdiam : 17/20≤diam (criticalValues p)/2) : length p < length (model 6) := by
  have hsum : 10119/10000≤antipodalPartialMean 6 13 := by
    norm_num [antipodalPartialMean,Finset.sum_range_succ,pochhammerCoefficient,
      ascPochhammer_succ_eval,Nat.factorial_succ]
  apply strict_of_antipodal_mass 6 13 (by decide) (73/100) (7188/10000) (97327/100000)
    (by norm_num) (by norm_num) _ sextic_universal_bounds.2 hline p hp hd hc hu
    (by linarith only [hdiam]) ((show (97327/100000:ℝ)^6≤17/20 by norm_num).trans hdiam)
  linarith only [hsum]

/-- Under the normalized line bound, a centered maximizer with two distinct
critical values has half-diameter in one of these two open intervals. -/
theorem sextic_maximizer_diameter_intervals (hline : CollinearLineBound 6 (73/100))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1) (hpos : 0<diam (criticalValues p))
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=6 → length q≤length p) :
    diam (criticalValues p)/2 ∈ Set.Ioo (1/601) (1/45) ∪ Set.Ioo (7/10) (17/20) := by
  have hmax := hm (model 6) (monic_X_pow_sub_C 1 (by decide : (6:ℕ)≠0)) (natDegree_X_pow_sub_C (1:ℂ))
  have hsmall : 1/601<diam (criticalValues p)/2 := by
    by_contra! hs
    exact (not_lt_of_ge hmax) (six_seven_short_arc_from_line 6 (by decide) (by decide)
      (73/100) (by norm_num) hline p hp hd hc hu hpos hs)
  have hlarge : diam (criticalValues p)/2<17/20 := by
    by_contra! hs
    exact (not_lt_of_ge hmax) (sextic_strict_of_antipodal_mean hline p hp hd hc hu hs)
  by_cases h : diam (criticalValues p)/2<1/45
  · exact Or.inl ⟨hsmall,h⟩
  · refine Or.inr ⟨?_,hlarge⟩
    by_contra! hs
    exact sextic_middle_diameter_from_line hline p hp hd hc (le_of_not_gt h) hs hm

/-- It suffices to prove strictness on the two remaining open intervals,
together with the stated normalized line bound. -/
theorem sextic_comparison_and_equality_on_remaining_intervals
    (hline : CollinearLineBound 6 (73/100))
    (hrest : ∀ q : ℂ[X], q.Monic → q.natDegree=6 → IsCentered q →
      (∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖=1) →
      diam (criticalValues q)/2 ∈ Set.Ioo (1/601) (1/45) ∪ Set.Ioo (7/10) (17/20) →
      (∀ r : ℂ[X], r.Monic → r.natDegree=6 → length r≤length q) →
      length q < length (model 6))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) :
    length p ≤ length (model 6) ∧ (length p=length (model 6) ↔ IsExtremalForm 6 p) := by
  apply comparison_and_equality_of_maximizer_positive_diameter 6 (by decide) _ p hp hd
  intro q hq hdq hc hu hpos hm
  exact hrest q hq hdq hc hu
    (sextic_maximizer_diameter_intervals hline q hq hdq hc hu hpos hm) hm

set_option maxHeartbeats 1500000 in
theorem septic_strict_of_antipodal_mean (hline : CollinearLineBound 7 (367/500))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hdiam : 6/7≤diam (criticalValues p)/2) : length p < length (model 7) := by
  have hsum : 10086/10000≤antipodalPartialMean 7 13 := by
    norm_num [antipodalPartialMean,Finset.sum_range_succ,pochhammerCoefficient,
      ascPochhammer_succ_eval,Nat.factorial_succ]
  apply strict_of_antipodal_mass 7 13 (by decide) (367/500) (724/1000) (97821/100000)
    (by norm_num) (by norm_num) _ septic_universal_bounds.2 hline p hp hd hc hu
    (by linarith only [hdiam]) ((show (97821/100000:ℝ)^7≤6/7 by norm_num).trans hdiam)
  linarith only [hsum]

/-- Under the normalized line bound, a centered maximizer with two distinct
critical values has half-diameter in one of these two open intervals. -/
theorem septic_maximizer_diameter_intervals (hline : CollinearLineBound 7 (367/500))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1) (hpos : 0<diam (criticalValues p))
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=7 → length q≤length p) :
    diam (criticalValues p)/2 ∈ Set.Ioo (1/601) (1/98) ∪ Set.Ioo (7/12) (6/7) := by
  have hmax := hm (model 7) (monic_X_pow_sub_C 1 (by decide : (7:ℕ)≠0)) (natDegree_X_pow_sub_C (1:ℂ))
  have hsmall : 1/601<diam (criticalValues p)/2 := by
    by_contra! hs
    exact (not_lt_of_ge hmax) (six_seven_short_arc_from_line 7 (by decide) (by decide)
      (367/500) (by norm_num) hline p hp hd hc hu hpos hs)
  have hlarge : diam (criticalValues p)/2<6/7 := by
    by_contra! hs
    exact (not_lt_of_ge hmax) (septic_strict_of_antipodal_mean hline p hp hd hc hu hs)
  by_cases h : diam (criticalValues p)/2<1/98
  · exact Or.inl ⟨hsmall,h⟩
  · refine Or.inr ⟨?_,hlarge⟩
    by_contra! hs
    exact septic_middle_diameter_from_line hline p hp hd hc (le_of_not_gt h) hs hm

/-- It suffices to prove strictness on the two remaining open intervals,
together with the stated normalized line bound. -/
theorem septic_comparison_and_equality_on_remaining_intervals
    (hline : CollinearLineBound 7 (367/500))
    (hrest : ∀ q : ℂ[X], q.Monic → q.natDegree=7 → IsCentered q →
      (∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖=1) →
      diam (criticalValues q)/2 ∈ Set.Ioo (1/601) (1/98) ∪ Set.Ioo (7/12) (6/7) →
      (∀ r : ℂ[X], r.Monic → r.natDegree=7 → length r≤length q) →
      length q < length (model 7))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) :
    length p ≤ length (model 7) ∧ (length p=length (model 7) ↔ IsExtremalForm 7 p) := by
  apply comparison_and_equality_of_maximizer_positive_diameter 7 (by decide) _ p hp hd
  intro q hq hdq hc hu hpos hm
  exact hrest q hq hdq hc hu
    (septic_maximizer_diameter_intervals hline q hq hdq hc hu hpos hm) hm

end EHP
