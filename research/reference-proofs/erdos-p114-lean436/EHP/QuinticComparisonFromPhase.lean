module

public import EHP.QuinticShapeComparison
public import EHP.QuinticLineFromPhase
public import EHP.QuinticCircleFromLine

@[expose] public section
noncomputable section
open Polynomial Set
open scoped ENNReal

namespace EHP

/-- These two positive-area lower bounds suffice for the fifth-degree
length inequality and its full equality classification. -/
theorem quintic_comparison_and_equality_of_phase_areas
    (hA : ∀ α β q : ℝ, q∈Icc (0:ℝ) (11/32) → ENNReal.ofReal (7/4)<quinticPhaseArea α β 1 q)
    (hB : ∀ α β q : ℝ, q∈Icc (0:ℝ) (33/16) → ENNReal.ofReal (5/2)<quinticPhaseArea α β q 1)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=5) :
    length p≤length (model 5) ∧ (length p=length (model 5) ↔ IsExtremalForm 5 p) :=
  quintic_comparison_and_equality_of_line
    (quintic_line_of_shape_and_phase quintic_shape_bound hA hB) p hp hd

end EHP
