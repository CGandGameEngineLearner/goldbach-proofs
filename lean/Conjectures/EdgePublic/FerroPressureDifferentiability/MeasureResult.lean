import Conjectures.EdgePublic.FerroPressureDifferentiability.MeasureLaw

noncomputable section
namespace FTOD.Press
open Matrix NormedSpace Finset Equiv
open scoped Classical Matrix.Norms.L2Operator

namespace Basis

variable {l : ℕ} {J : Type} [Fintype J]

def ket (e : Pairs l J) (r : J → Pair) : Pack.Vec (Col l) :=
  (EuclideanSpace.equiv (Col l) ℝ).symm (vec e r)

theorem op_vec (e : Pairs l J) (r : J → Pair) (i : J) :
    Pack.op (FSM.T (pairSwap e i)) (ket e r) = sgn (r i) • ket e r := by
  ext x
  change (∑ y, FSM.T (pairSwap e i) x y * vec e r y) = sgn (r i) * vec e r x
  simp only [FSM.T,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,vec_swap]

theorem op_kernel (e : Pairs l J) (v : ℝ) (r : J → Pair) (x y : Col l) :
    ∑ z, exp (v • matchingSum e) x z * W e r y z =
      W e r y x * Real.exp (v * ∑ j, sgn (r j)) := by
  have h := Pack.op_exp_sum (Q:=fun i => FSM.T (pairSwap e i))
    (χ:=fun i => sgn (r i)) (x:=ket e r) (op_vec e r) univ v
  have hx := congrArg (fun z : Pack.Vec (Col l) => z x) h
  change ∑ z, exp (v • matchingSum e) x z * vec e r z =
      Real.exp (v * ∑ j, sgn (r j)) * vec e r x at hx
  simp only [W_eq]
  calc
    _ = factor r * vec e r y * (∑ z, exp (v • matchingSum e) x z * vec e r z) := by
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      ring
    _ = _ := by rw [hx]; ring

theorem exp_kernel (e : Pairs l J) (v : ℝ) (x y : Col l) :
    exp (v • matchingSum e) x y =
      ∑ r, W e r y x * Real.exp (v * ∑ j, sgn (r j)) := by
  simp_rw [← op_kernel e v _ x y]
  rw [sum_comm]
  simp only [← mul_sum,W_id,mul_ite,mul_one,mul_zero]
  simp

theorem law_sign (e : Pairs l J) (β t v : ℝ) :
    signPart (law e β t) (fun r j => sgn (r j)) v =
      trace (exp (v • matchingSum e) * Axis.tilted l β t) / part l β t := by
  rw [trace_mul_comm,trace]
  simp only [diag_apply,Matrix.mul_apply,signPart,law,raw,sum_div,sum_mul]
  rw [sum_switch]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [exp_kernel,mul_sum,sum_div]
  exact sum_congr rfl fun r _ => by ring

end Basis

theorem measurement {l : ℕ} {J : Type} [Fintype J] (e : Pairs l J)
    {β t : ℝ} (hb : 0 < β) (_ht : 0 < t) (m : ℝ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (y : Ω → Col l) (χ : Ω → J → ℝ),
      (∀ u, 0 ≤ w u) ∧ (∑ u, w u) = 1 ∧ (∀ u j, |χ u j| ≤ 1) ∧
      (∀ f : (J → ℝ) → ℝ, ∑ u, w u * f (edgeSum e m (y u)) =
        ∑ u, diagLaw l β t u * f (edgeSum e m u)) ∧
      (∀ (α : ℝ) (ι : J → Option Bool) (z : ℂ),
        row w (fun u => face e m false (y u)) (fun u => face e m true (y u)) χ t α ι z =
          reading e β t α m ι z) ∧
      ∀ v : ℝ, signPart w χ v =
        trace (exp (v • matchingSum e) * Axis.tilted l β t) / part l β t := by
  refine ⟨J → Basis.Pair,inferInstance,Basis.law e β t,(Basis.encode e).symm,
    fun r j => Basis.sgn (r j),Basis.law_nn e hb t,Basis.law_sum e hb t,
    fun r j => Basis.abs_sgn (r j), Basis.law_pattern e β t m,?_,Basis.law_sign e β t⟩
  exact fun α ι z => Basis.law_read e β t m α ι z

end FTOD.Press
end
