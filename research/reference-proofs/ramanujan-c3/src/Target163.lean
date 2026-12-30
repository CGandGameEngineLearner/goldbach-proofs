import Adj163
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

theorem edge_diff (i j : F.Index) (z w : A.Z) :
    (↑(A.edge i j z) : G ⧸ A.K) = ↑(A.edge i j w) ↔ z.val⁻¹*w.val ∈ A.K := by
  rw [QuotientGroup.eq]
  have e : (A.edge i j z)⁻¹ * A.edge i j w = z.val⁻¹*w.val := by unfold edge;group
  rw [e]

theorem edge_target (i j : F.Index) (z : A.Z) :
    A.idx (A.base i * (↑(A.edge i j z) : G ⧸ A.K).out) = j := by
  obtain ⟨k,hk⟩ := QuotientGroup.mk_out_eq_mul A.K (A.edge i j z)
  rw [hk,A.edge_index]

theorem reverse_unique (i j l : F.Index) (z w : A.Z)
    (h : (↑(A.edge i j z) : G ⧸ A.K) = ↑(A.edge i l w)) :
    (j,(↑(A.edge j i z⁻¹) : G ⧸ A.K)) = (l,↑(A.edge l i w⁻¹)) := by
  have e : j = l := by
    have he := A.edge_target i j z
    rw [h,A.edge_target] at he
    exact he.symm
  subst l
  apply congrArg (Prod.mk j)
  apply (A.edge_diff j i z⁻¹ w⁻¹).mpr
  have hv := A.K.inv_mem ((A.edge_diff i j z w).mp h)
  rw [mul_inv_rev,inv_inv,A.comm z] at hv
  simpa only [Subgroup.coe_inv,inv_inv] using hv

#print axioms reverse_unique
