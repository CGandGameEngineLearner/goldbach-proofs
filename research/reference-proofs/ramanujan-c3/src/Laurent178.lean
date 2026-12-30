import Cross178
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology
noncomputable section
variable {R : Type} [NormedCommRing R]

open Polynomial
variable {K : Type} [Field K] (v : AbsoluteValue K ℝ)

structure Chart (K R : Type) [Field K] [NormedCommRing R] where
  value : AbsoluteValue K ℝ
  ultrametric : IsNonarchimedean value
  a : ℝ
  b : ℝ
  pos : 0 < a
  ordered : a ≤ b
  j : K[X] →+* R
  u : Rˣ
  coord : j X = u.val
  norm : ∀ (p : K[X]) (n : ℕ),
    ‖j p * (u⁻¹).val ^ n‖ = boundary value a b p n

namespace Chart
variable (C : Chart K R)
def eval (p : K[X]) (n : ℕ) : R := C.j p * (C.u⁻¹).val ^ n

theorem complement (p : K[X]) (n : ℕ) :
    C.eval (X^n - p) n = 1 - C.eval p n := by
  unfold eval
  rw [map_sub,map_pow,C.coord,sub_mul,← mul_pow,Units.mul_inv,one_pow]

theorem product (p q : K[X]) (n : ℕ) :
    C.eval (p*q) (n+n) = C.eval p n * C.eval q n := by
  unfold eval
  rw [map_mul,pow_add,mul_mul_mul_comm]

theorem gap (p : K[X]) (n : ℕ)
    (hx : 1/2 < ‖C.eval p n‖) (hy : 1/2 < ‖1 - C.eval p n‖) :
    1/4 ≤ ‖C.eval p n * (1 - C.eval p n)‖ := by
  rw [← C.complement,← C.product]
  rw [← C.complement] at hy
  simp only [eval,C.norm] at hx hy ⊢
  exact defect C.value C.ultrametric p n C.pos C.ordered hx hy
#print axioms gap
