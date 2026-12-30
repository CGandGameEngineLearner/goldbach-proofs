import SphericalConsequence157
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

structure Weights (r : ℕ) (I : Type) where
  simple : Matrix (Fin r) (Fin r) ℤ
  full : simple.det ≠ 0
  coeff : I → Fin r → ℕ
  pos : ∀ i, ∃ j, 0 < coeff i j

namespace Weights
variable (W : Weights r I)

def dominant : Lattice r := W.simple.adjugate.mulVec (fun _ => W.simple.det)
def weight (i : I) (a : Lattice r) : ℤ :=
  ∑ j, (W.coeff i j : ℤ) * W.simple.mulVec a j

theorem simple_pos (j : Fin r) : 0 < W.simple.mulVec W.dominant j := by
  rw [dominant,Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec,
    Pi.smul_apply,smul_eq_mul,← sq]
  exact sq_pos_of_ne_zero W.full

theorem strict (i : I) : 0 < W.weight i W.dominant := by
  obtain ⟨j,hj⟩ := W.pos i
  exact Finset.sum_pos' (fun k _ => mul_nonneg (Int.natCast_nonneg _) (W.simple_pos k).le)
    ⟨j,Finset.mem_univ _,mul_pos (by exact_mod_cast hj) (W.simple_pos j)⟩

theorem add (i : I) (a b : Lattice r) : W.weight i (a+b) = W.weight i a + W.weight i b := by
  simp [weight,Matrix.mulVec_add,mul_add,Finset.sum_add_distrib]

#print axioms strict
#print axioms add
