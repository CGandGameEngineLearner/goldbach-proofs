
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.IntegralSL3
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Ring


/-! # Integral A2 commutator table

The group commutator is `g * k * g⁻¹ * k⁻¹`. In the two-factor cases the sum
root comes first. All coefficients belong to the base ring, including in
characteristics two and three.
-/

namespace LFInfra.RootTits.A2

open Matrix
open scoped commutatorElement

variable {R : Type*} [CommRing R]

/-- Root labels and parameters in the Chevalley formula for non-opposite roots.
An empty list on that domain means that the two root subgroups commute. -/
def factors (a b : A2) (t u : R) : List (A2 × R) :=
  match a, b with
  | .r12, .r31 => [(.r32, -t * u)]
  | .r12, .r23 => [(.r13, t * u)]
  | .r21, .r13 => [(.r23, t * u)]
  | .r21, .r32 => [(.r31, -t * u)]
  | .r13, .r21 => [(.r23, -t * u)]
  | .r13, .r32 => [(.r12, t * u)]
  | .r31, .r12 => [(.r32, t * u)]
  | .r31, .r23 => [(.r21, -t * u)]
  | .r23, .r12 => [(.r13, -t * u)]
  | .r23, .r31 => [(.r21, t * u)]
  | .r32, .r21 => [(.r31, t * u)]
  | .r32, .r13 => [(.r12, -t * u)]
  | _, _ => []

def product (l : List (A2 × R)) : SpecialLinearGroup (Fin 3) R :=
  (l.map fun p ↦ x p.1 p.2).prod

set_option maxHeartbeats 3000000 in
/-- Chevalley commutator formula for every non-opposite ordered pair. -/
theorem commutator (a b : A2) (h : b ≠ a.opp) (t u : R) :
    ⁅x a t, x b u⁆ = product (factors a b t u) := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  cases a <;> cases b <;> try exact (h rfl).elim
  all_goals
    simp only [factors, product, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      val_mul, x_val, mat, mul_fin_three, one_mul, mul_one,
      mul_zero, add_zero, zero_add, mul_neg, add_comm, mul_comm, add_neg_cancel]


end LFInfra.RootTits.A2
