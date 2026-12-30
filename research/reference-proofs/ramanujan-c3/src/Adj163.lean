import Reverse163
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

variable [TopologicalSpace G] [IsTopologicalGroup G]
  (ho : IsOpen (A.K : Set G)) (hc : IsCompact (A.K : Set G))

def adj (b : A.bi) : A.bi := by
  refine ⟨Finsupp.ofSupportFinite _ (A.inv_finite ho hc b),?_⟩
  intro k hk q
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  change A.inverseValue b ↑(k*g) = A.inverseValue b ↑g
  rw [A.inv_mk,A.inv_mk,mul_inv_rev,QuotientGroup.mk_mul_of_mem _ (A.K.inv_mem hk)]

theorem adj_read (b : A.bi) (g : G) :
    (A.adj ho hc b).val (↑g) = star (b.val (↑(g⁻¹))) := A.inv_mk b g

theorem adj_twice (b : A.bi) : A.adj ho hc (A.adj ho hc b) = b := by
  apply Subtype.ext
  ext q
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  rw [A.adj_read,A.adj_read,inv_inv,star_star]

#print axioms adj_twice
