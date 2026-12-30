import Maximum180
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Polynomial
noncomputable section
variable {K k : Type} [NormedField K] [Field k] [Finite k]

open BoundedContinuousFunction
structure Param (Y K : Type) [TopologicalSpace Y] [NormedField K] where
  a : ℝ
  b : ℝ
  positive : 0 < a
  ordered : a ≤ b
  left : ∃ t : K, ‖t‖ = a
  right : ∃ t : K, ‖t‖ = b
  t : Y → K
  cont : Continuous t
  range : Set.range t = region K a b

namespace Param
variable {Y : Type} [TopologicalSpace Y] (P : Param Y K)

theorem bounds (y : Y) : ‖P.t y‖ ∈ Set.Icc P.a P.b := by
  change P.t y ∈ region K P.a P.b
  rw [← P.range]
  exact Set.mem_range_self y

theorem ne (y : Y) : P.t y ≠ 0 := norm_pos_iff.mp (P.positive.trans_le (P.bounds y).1)

def variableUnit : (BoundedContinuousFunction Y K)ˣ where
  val := ofNormedAddCommGroup P.t P.cont P.b (fun y => (P.bounds y).2)
  inv := ofNormedAddCommGroup (fun y => (P.t y)⁻¹) (P.cont.inv₀ P.ne) P.a⁻¹ (by
    intro y
    rw [norm_inv]
    exact one_div_le_one_div_of_le P.positive (P.bounds y).1 |> fun h => by simpa using h)
  val_inv := by
    ext y
    exact mul_inv_cancel₀ (P.ne y)
  inv_val := by
    ext y
    exact inv_mul_cancel₀ (P.ne y)

def polynomial : K[X] →+* BoundedContinuousFunction Y K :=
  (aeval P.variableUnit.val).toRingHom

theorem apply_polynomial (p : K[X]) (y : Y) : P.polynomial p y = p.eval (P.t y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,add_apply,hp,hq,eval_add]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,eval_mul,eval_C,eval_pow,eval_X]
    change aeval P.variableUnit.val _ y = _
    rw [map_mul,map_pow,aeval_X,aeval_C,mul_apply,pow_apply,BoundedContinuousFunction.algebraMap_apply,smul_eq_mul,mul_one]
    rfl
#print axioms apply_polynomial
