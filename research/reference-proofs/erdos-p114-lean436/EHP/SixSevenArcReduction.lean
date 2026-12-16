module

public import EHP.CircularArcDiameter
public import EHP.SixSevenCircleReduction
public import EHP.Certificates.Generated.FiniteCircle.Arc006
public import EHP.Certificates.Generated.FiniteCircle.Arc007

@[expose] public section
noncomputable section

open Polynomial Metric Set
namespace EHP
open Certificates

theorem sextic_arc_excludes_maximizer (hline : CollinearLineBound 6 (73/100))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (hlo : 1/54≤diam (criticalValues p)/2) (hhi : diam (criticalValues p)/2≤17/20) :
    ¬ (∀ q : ℂ[X], q.Monic → q.natDegree=6 → length q≤length p) := by
  refine not_maximizing_of_circular_arc_cover 6 6 (by decide) (Or.inl ⟨rfl,by norm_num⟩)
    FiniteCircle.sexticArcCells FiniteCircle.sexticArcCells_checked (14963/10000)
    (by norm_num) (by norm_num) (by norm_num) sextic_universal_bounds.1 ?_ ?_ ?_ p hp hd hc ?_ ?_
  · rw [circleCoefficient_cast]
    norm_num [selectedCircleWeight,Finset.sum_range_succ,selectedSourceCoefficient,
      pochhammerCoefficient,ascPochhammer_succ_eval,Nat.factorial_succ]
  · convert sextic_universal_bounds.2 using 1; norm_num
  · simpa using hline
  · simpa using hlo
  · simpa using hhi

theorem septic_arc_excludes_maximizer (hline : CollinearLineBound 7 (367/500))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) (hc : IsCentered p)
    (hlo : 1/130≤diam (criticalValues p)/2) (hhi : diam (criticalValues p)/2≤7/9) :
    ¬ (∀ q : ℂ[X], q.Monic → q.natDegree=7 → length q≤length p) := by
  refine not_maximizing_of_circular_arc_cover 7 6 (by decide) (Or.inr ⟨rfl,by norm_num⟩)
    FiniteCircle.septicArcCells FiniteCircle.septicArcCells_checked (18109/10000)
    (by norm_num) (by norm_num) (by norm_num) septic_universal_bounds.1 ?_ ?_ ?_ p hp hd hc ?_ ?_
  · rw [circleCoefficient_cast]
    norm_num [selectedCircleWeight,Finset.sum_range_succ,selectedSourceCoefficient,
      pochhammerCoefficient,ascPochhammer_succ_eval,Nat.factorial_succ]
  · convert septic_universal_bounds.2 using 1; norm_num
  · simpa using hline
  · simpa using hlo
  · simpa using hhi

/-- Only one open range of positive half-diameters remains in degree six
under the stated line bound. -/
theorem sextic_maximizer_remaining_arc (hline : CollinearLineBound 6 (73/100))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1) (hpos : 0<diam (criticalValues p))
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=6 → length q≤length p) :
    diam (criticalValues p)/2 ∈ Ioo (1/601) (1/54) := by
  have h := sextic_maximizer_diameter_intervals hline p hp hd hc hu hpos hm
  change (_ < _ ∧ _ < _) ∨ (_ < _ ∧ _ < _) at h
  have low : 1/601<diam (criticalValues p)/2 := by rcases h with h | h <;> linarith only [h.1]
  have high : diam (criticalValues p)/2<17/20 := by rcases h with h | h <;> linarith only [h.2]
  refine ⟨low,?_⟩
  by_contra! hbad
  exact sextic_arc_excludes_maximizer hline p hp hd hc hbad high.le hm

/-- In degree seven the same argument leaves two open intervals. -/
theorem septic_maximizer_remaining_arcs (hline : CollinearLineBound 7 (367/500))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1) (hpos : 0<diam (criticalValues p))
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=7 → length q≤length p) :
    diam (criticalValues p)/2 ∈ Ioo (1/601) (1/130) ∪ Ioo (7/9) (6/7) := by
  have h := septic_maximizer_diameter_intervals hline p hp hd hc hu hpos hm
  change (_ < _ ∧ _ < _) ∨ (_ < _ ∧ _ < _) at h
  have low : 1/601<diam (criticalValues p)/2 := by rcases h with h | h <;> linarith only [h.1]
  have high : diam (criticalValues p)/2<6/7 := by rcases h with h | h <;> linarith only [h.2]
  by_cases hsmall : diam (criticalValues p)/2<1/130
  · exact Or.inl ⟨low,hsmall⟩
  · refine Or.inr ⟨?_,high⟩
    by_contra! hbad
    exact septic_arc_excludes_maximizer hline p hp hd hc (le_of_not_gt hsmall) hbad hm

theorem sextic_comparison_and_equality_of_remaining_arc (hline : CollinearLineBound 6 (73/100))
    (hrest : ∀ q : ℂ[X], q.Monic → q.natDegree=6 → IsCentered q →
      (∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖=1) →
      diam (criticalValues q)/2 ∈ Ioo (1/601) (1/54) →
      (∀ r : ℂ[X], r.Monic → r.natDegree=6 → length r≤length q) →
      length q < length (model 6))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) :
    length p ≤ length (model 6) ∧ (length p=length (model 6) ↔ IsExtremalForm 6 p) := by
  apply comparison_and_equality_of_maximizer_positive_diameter 6 (by decide) _ p hp hd
  intro q hq hdeg hc hu hpos hm
  exact hrest q hq hdeg hc hu (sextic_maximizer_remaining_arc hline q hq hdeg hc hu hpos hm) hm

theorem septic_comparison_and_equality_of_remaining_arcs (hline : CollinearLineBound 7 (367/500))
    (hrest : ∀ q : ℂ[X], q.Monic → q.natDegree=7 → IsCentered q →
      (∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖=1) →
      diam (criticalValues q)/2 ∈ Ioo (1/601) (1/130) ∪ Ioo (7/9) (6/7) →
      (∀ r : ℂ[X], r.Monic → r.natDegree=7 → length r≤length q) →
      length q < length (model 7))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) :
    length p ≤ length (model 7) ∧ (length p=length (model 7) ↔ IsExtremalForm 7 p) := by
  apply comparison_and_equality_of_maximizer_positive_diameter 7 (by decide) _ p hp hd
  intro q hq hdeg hc hu hpos hm
  exact hrest q hq hdeg hc hu (septic_maximizer_remaining_arcs hline q hq hdeg hc hu hpos hm) hm

end EHP
