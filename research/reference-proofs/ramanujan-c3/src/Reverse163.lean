import Inverse163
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

def edge (i j : F.Index) (z : A.Z) := (A.base i)⁻¹ * (A.base j * z.val)

theorem invert_edge (i j : F.Index) (z : A.Z) :
    (A.edge i j z)⁻¹ = A.edge j i z⁻¹ := by
  rw [edge,edge,mul_inv_rev,mul_inv_rev,inv_inv,Subgroup.coe_inv,
    mul_assoc,← show ((A.base j)⁻¹*A.base i) * z.val⁻¹ = z.val⁻¹ * ((A.base j)⁻¹*A.base i)
      from A.comm z⁻¹ _,mul_assoc]

theorem edge_index (i j : F.Index) (z : A.Z) (k : A.K) :
    A.idx (A.base i * (A.edge i j z * k.val)) = j := by
  rw [← mul_assoc,edge,mul_inv_cancel_left,A.idx_right,A.base_idx]

theorem covers_edge (i : F.Index) (q : G ⧸ A.K) :
    ∃ (j : F.Index) (z : A.Z), q = ↑(A.edge i j z) := by
  obtain ⟨k,hk⟩ := A.normal (A.base i*q.out)
  refine ⟨A.idx (A.base i*q.out),(A.parts (A.base i*q.out)).z,?_⟩
  have e := (eq_inv_mul_iff_mul_eq.mpr hk)
  rw [← mul_assoc (A.base i)⁻¹] at e
  exact (show (↑q.out : G ⧸ A.K) = q from Quotient.out_eq q).symm.trans
    ((congrArg (fun g : G => (↑g : G ⧸ A.K)) e).trans (QuotientGroup.mk_mul_of_mem _ k.property))

#print axioms invert_edge
#print axioms covers_edge
