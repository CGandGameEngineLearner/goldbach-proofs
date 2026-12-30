import Realize180
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology
noncomputable section
variable {R : Type} [NormedCommRing R]

open Polynomial
variable {K : Type} [Field K]
namespace Chart
variable (D : Chart K R)

theorem shift (p : K[X]) (n m : ℕ) : D.eval (p * X^m) (n+m) = D.eval p n := by
  unfold eval
  rw [map_mul,map_pow,D.coord,pow_add,mul_mul_mul_comm,← mul_pow,Units.mul_inv,one_pow,mul_one]

def finiteSums : Subring R where
  carrier := {x | ∃ p n, D.eval p n = x}
  zero_mem' := ⟨0,0,by simp [eval]⟩
  one_mem' := ⟨1,0,by simp [eval]⟩
  neg_mem' := by
    rintro x ⟨p,n,rfl⟩
    exact ⟨-p,n,by simp [eval]⟩
  add_mem' := by
    rintro x y ⟨p,n,rfl⟩ ⟨q,m,rfl⟩
    refine ⟨p * X^m + q * X^n,n+m,?_⟩
    have h : D.eval (q * X^n) (n+m) = D.eval q m := by rw [add_comm,D.shift]
    rw [← D.shift p n m,← h]
    simp only [eval,map_add,add_mul]
  mul_mem' := by
    rintro x y ⟨p,n,rfl⟩ ⟨q,m,rfl⟩
    exact ⟨p*q,n+m,by rw [eval,eval,eval,map_mul,pow_add,mul_mul_mul_comm]⟩

def analytic := D.finiteSums.topologicalClosure

theorem mem_analytic (p : K[X]) (n : ℕ) : D.eval p n ∈ D.analytic :=
  subset_closure (show D.eval p n ∈ D.finiteSums from ⟨p,n,rfl⟩)

theorem closed : IsClosed (D.analytic : Set R) := isClosed_closure
#print axioms mem_analytic
