
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.IntegralSp4
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Ring


/-! # Integral C2 commutator table

The group commutator is `g * k * g⁻¹ * k⁻¹`. In the two-factor cases the sum
root comes first. All coefficients belong to the base ring, including in
characteristics two and three.
-/

namespace LFInfra.RootTits.C2

open Matrix
open scoped commutatorElement

variable {R : Type*} [CommRing R]

/-- Root labels and parameters in the Chevalley formula for non-opposite roots.
An empty list on that domain means that the two root subgroups commute. -/
def factors (a b : C2) (t u : R) : List (C2 × R) :=
  match a, b with
  | .sub, .add => [(.longOne, 2 * t * u)]
  | .sub, .negAdd => [(.negLongTwo, -2 * t * u)]
  | .sub, .negLongOne => [(.negAdd, -t * u), (.negLongTwo, t ^ 2 * u)]
  | .sub, .longTwo => [(.add, t * u), (.longOne, t ^ 2 * u)]
  | .negSub, .add => [(.longTwo, 2 * t * u)]
  | .negSub, .negAdd => [(.negLongOne, -2 * t * u)]
  | .negSub, .longOne => [(.add, t * u), (.longTwo, t ^ 2 * u)]
  | .negSub, .negLongTwo => [(.negAdd, -t * u), (.negLongOne, t ^ 2 * u)]
  | .add, .sub => [(.longOne, -2 * t * u)]
  | .add, .negSub => [(.longTwo, -2 * t * u)]
  | .add, .negLongOne => [(.negSub, t * u), (.longTwo, -t ^ 2 * u)]
  | .add, .negLongTwo => [(.sub, t * u), (.longOne, -t ^ 2 * u)]
  | .negAdd, .sub => [(.negLongTwo, 2 * t * u)]
  | .negAdd, .negSub => [(.negLongOne, 2 * t * u)]
  | .negAdd, .longOne => [(.sub, -t * u), (.negLongTwo, -t ^ 2 * u)]
  | .negAdd, .longTwo => [(.negSub, -t * u), (.negLongOne, -t ^ 2 * u)]
  | .longOne, .negSub => [(.add, -t * u), (.longTwo, -t * u ^ 2)]
  | .longOne, .negAdd => [(.sub, t * u), (.negLongTwo, t * u ^ 2)]
  | .negLongOne, .sub => [(.negAdd, t * u), (.negLongTwo, -t * u ^ 2)]
  | .negLongOne, .add => [(.negSub, -t * u), (.longTwo, t * u ^ 2)]
  | .longTwo, .sub => [(.add, -t * u), (.longOne, -t * u ^ 2)]
  | .longTwo, .negAdd => [(.negSub, t * u), (.negLongOne, t * u ^ 2)]
  | .negLongTwo, .negSub => [(.negAdd, t * u), (.negLongOne, -t * u ^ 2)]
  | .negLongTwo, .add => [(.sub, -t * u), (.longOne, t * u ^ 2)]
  | _, _ => []

def product (l : List (C2 × R)) : symplecticGroup (Fin 2) R :=
  (l.map fun p ↦ x p.1 p.2).prod

set_option maxHeartbeats 3000000 in
/-- Chevalley commutator formula for every non-opposite ordered pair. -/
theorem commutator (a b : C2) (h : b ≠ a.opp) (t u : R) :
    ⁅x a t, x b u⁆ = product (factors a b t u) := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  cases a <;> cases b <;> try exact (h rfl).elim
  all_goals
    simp only [factors, product, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      val_mul, x_val, mat, four_mul, one_mul, mul_one, zero_mul,
      mul_zero, add_zero, zero_add, neg_mul, mul_neg, neg_neg, neg_zero, mul_comm, neg_add_cancel, add_neg_cancel]
  all_goals congr 1 <;> ring

end LFInfra.RootTits.C2
