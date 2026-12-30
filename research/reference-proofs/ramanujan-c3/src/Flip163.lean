import Target163
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

variable {G : Type} [Group G] {F : Horosphere r N}

namespace Iw
variable (A : Iw F G)

abbrev Edges := F.Index × (G ⧸ A.K)
def flipEdge (p : A.Edges) : A.Edges :=
  let h := A.covers_edge p.1 p.2
  (h.choose,↑(A.edge h.choose p.1 h.choose_spec.choose⁻¹))

theorem flip_read (i j : F.Index) (z : A.Z) :
    A.flipEdge (i,↑(A.edge i j z)) = (j,↑(A.edge j i z⁻¹)) := by
  let h := A.covers_edge i (↑(A.edge i j z))
  exact A.reverse_unique i h.choose j h.choose_spec.choose z h.choose_spec.choose_spec.symm

theorem twice : Function.Involutive A.flipEdge := by
  rintro ⟨i,q⟩
  obtain ⟨j,z,rfl⟩ := A.covers_edge i q
  rw [A.flip_read,A.flip_read,inv_inv]

def reversePerm : Equiv.Perm A.Edges :=
  ⟨A.flipEdge,A.flipEdge,A.twice,A.twice⟩

theorem edge_eval (v : CountingSpace F.Index) (i j : F.Index) (z : A.Z) :
    A.eval v (A.base i * (↑(A.edge i j z) : G ⧸ A.K).out) =
      (A.χ z : ℂ) * v.val j := by
  obtain ⟨k,hk⟩ := QuotientGroup.mk_out_eq_mul A.K (A.edge i j z)
  rw [hk,← mul_assoc,edge,mul_inv_cancel_left,A.cov,A.at_base]

#print axioms twice
#print axioms edge_eval
