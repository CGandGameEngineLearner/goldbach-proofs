import Sum163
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

theorem chi_inv (z : A.Z) : (A.χ z⁻¹ : ℂ) = star (A.χ z : ℂ) := by
  rw [map_inv,Units.val_inv_eq_inv_val]
  apply inv_eq_of_mul_eq_one_right
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,A.unit]
  norm_num

variable [TopologicalSpace G] [IsTopologicalGroup G]
  (ho : IsOpen (A.K : Set G)) (hc : IsCompact (A.K : Set G))

theorem flip_pair (b : A.bi) (v w : CountingSpace F.Index) (p : A.Edges) :
    A.summand b v w p = star (A.summand (A.adj ho hc b) w v (A.reversePerm p)) := by
  obtain ⟨i,q⟩ := p
  obtain ⟨j,z,rfl⟩ := A.covers_edge i q
  change _ = star (A.summand _ _ _ (A.flipEdge _))
  rw [A.flip_read]
  simp only [summand,A.edge_eval,A.adj_read,A.invert_edge,inv_inv,A.chi_inv,RCLike.inner_apply,
    starRingEnd_apply,star_mul,star_star]
  ring

#print axioms flip_pair
