module

public import EHP.SixSevenArcReduction
public import EHP.SepticChordBound
public import EHP.Certificates.Generated.FiniteCircle.UpperArc007

@[expose] public section
noncomputable section
open Polynomial Metric Set
namespace EHP
open Certificates

/-- The Taylor sum for the diameter pair and the exterior coefficient on
the same critical arc exclude every maximizer in this closed band. -/
theorem septic_upper_arc_excludes_maximizer (hline : CollinearLineBound 7 (367/500))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) (hc : IsCentered p)
    (hlo : 7/9≤diam (criticalValues p)/2) (hhi : diam (criticalValues p)/2≤6/7) :
    ¬ (∀ q : ℂ[X], q.Monic → q.natDegree=7 → length q≤length p) := by
  let m : ℝ := 5057/5000
  have hpair : PairMeanLowerAt 7 (diam (criticalValues p)) m := by
    intro a b ha hb hab
    have h₀ : 7/9≤‖a-b‖/2 := hab ▸ hlo
    have h₁ : ‖a-b‖/2≤6/7 := hab ▸ hhi
    simpa only [m,Nat.cast_ofNat,one_div] using septic_chord_mean_lower a b ha hb h₀ h₁
  refine not_maximizing_of_circular_arc_cost 7 6 (by decide) (A:=167/100)
    (L:=367/500) (K:=9/25) (gap:=181/250) (Or.inr ⟨rfl,by norm_num⟩)
    (18109/10000) (by norm_num) (by norm_num) (by norm_num) septic_universal_bounds.1
    ?_ ?_ (by simpa using hline) p hp hd hc m (by norm_num [m]) hpair ?_
  · rw [circleCoefficient_cast]
    norm_num [selectedCircleWeight,Finset.sum_range_succ,selectedSourceCoefficient,
      pochhammerCoefficient,ascPochhammer_succ_eval,Nat.factorial_succ]
  · convert septic_universal_bounds.2 using 1; norm_num
  · apply CircularArcCell.lower_of_cover_with (fun _ => 5057/5000) 7 (by decide)
      FiniteCircle.septicUpperArcCells FiniteCircle.septicUpperArcCells_checked (by norm_num)
      (by simpa using hlo) (by simpa using hhi)
    intro C hC hgeo
    norm_num [m]

/-- Under the normalized line estimate, a positive critical-value diameter
at a septic maximizer must lie in the one remaining open band. -/
theorem septic_maximizer_remaining_short_arc (hline : CollinearLineBound 7 (367/500))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1) (hpos : 0<diam (criticalValues p))
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=7 → length q≤length p) :
    diam (criticalValues p)/2 ∈ Ioo (1/601) (1/130) := by
  rcases septic_maximizer_remaining_arcs hline p hp hd hc hu hpos hm with h | h
  · exact h
  · exact False.elim (septic_upper_arc_excludes_maximizer hline p hp hd hc h.1.le h.2.le hm)

theorem septic_comparison_and_equality_of_short_arc (hline : CollinearLineBound 7 (367/500))
    (hrest : ∀ q : ℂ[X], q.Monic → q.natDegree=7 → IsCentered q →
      (∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖=1) →
      diam (criticalValues q)/2 ∈ Ioo (1/601) (1/130) →
      (∀ r : ℂ[X], r.Monic → r.natDegree=7 → length r≤length q) →
      length q < length (model 7))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) :
    length p ≤ length (model 7) ∧ (length p=length (model 7) ↔ IsExtremalForm 7 p) := by
  apply comparison_and_equality_of_maximizer_positive_diameter 7 (by decide) _ p hp hd
  intro q hq hdeg hc hu hpos hm
  exact hrest q hq hdeg hc hu (septic_maximizer_remaining_short_arc hline q hq hdeg hc hu hpos hm) hm

end EHP
