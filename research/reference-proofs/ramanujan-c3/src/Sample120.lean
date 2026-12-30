import LevelLimit120
namespace ResearchSupport.Defs.Ramanujan.C3.Reduction
noncomputable section
open GroupModel Filter Topology
variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n)

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

open Polynomial
theorem sample_eval {E : Type} [Field E] (f : F →+* E) (x : E)
    (a : ℕ ↪ F) (S : Finset ℕ) (p : Polynomial F) (hp : p.natDegree < S.card) :
    p.eval₂ f x = ∑ i ∈ S, (Lagrange.basis S a i).eval₂ f x * p.eval₂ f (f (a i)) := by
  have h := Lagrange.eq_interpolate (s := S) (v := ⇑a) a.injective.injOn
    (degree_le_natDegree (p := p) |>.trans_lt (WithBot.coe_lt_coe.mpr hp))
  calc
    _ = (Lagrange.interpolate S a fun i => p.eval (a i)).eval₂ f x := congrArg (eval₂ f x) h
    _ = _ := by
      rw [Lagrange.interpolate_apply,eval₂_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by rw [eval₂_mul,eval₂_C,eval₂_at_apply,mul_comm]

def weight (a : ℕ ↪ F) (S : Finset ℕ) (t : Adeles F) (i : ℕ) : Adeles F :=
  (Lagrange.basis S a i).eval₂ (globalDiagonal k) t

theorem weight_sum (a : ℕ ↪ F) (S : Finset ℕ) (hs : S.Nonempty) (t : Adeles F) :
    ∑ i ∈ S, weight k a S t i = 1 := by
  unfold weight
  rw [← eval₂_finsetSum,Lagrange.sum_basis a.injective.injOn hs,eval₂_one]

theorem eval_place (p : Polynomial F) (x : Adeles F) (v : Ramanujan.Place F) :
    (p.eval₂ (globalDiagonal k) x) v = p.eval₂ (embedLocal v) (x v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add,eval₂_add,← hp,← hq]
    rfl
  | monomial m b =>
    rw [eval₂_monomial,eval₂_monomial]
    rfl
#print axioms sample_eval
