import Star169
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

variable (ρ : G →* End ℂ E)
def globalMap (b : A.bi) : End ℂ E :=
  ∑ q ∈ b.val.support, b.val q • ρ q.out

theorem global_read (b : A.bi) (v : E) : A.globalMap ρ b v = A.applyK ρ v b := by
  rw [globalMap,LinearMap.sum_apply]
  rfl

theorem global_fixed (b : A.bi) (v : E) (hv : ∀ k ∈ A.K, ρ k v = v)
    (k : G) (hk : k ∈ A.K) : ρ k (A.globalMap ρ b v) = A.globalMap ρ b v := by
  let D := A.singleBatch b
  have he : A.globalMap ρ b v = ∑ j ∈ D.t, D.c () j • ρ (D.g () j) v := by
    unfold D
    rw [A.single_support,A.global_read]
    rfl
  obtain ⟨σ,hs,ht⟩ := D.left () k hk
  rw [he,map_sum]
  conv => rhs; rw [← hs,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨e,l,hl⟩ := ht j hj
  simp only [Equiv.coe_toEmbedding,e,map_smul]
  rw [← mul_apply_eq_comp,← map_mul,hl,map_mul,mul_apply_eq_comp,hv l l.property]

theorem global_commute (b : A.bi) (R : End ℂ E) (h : ∀ g, Commute R (ρ g)) :
    Commute R (A.globalMap ρ b) := by
  unfold globalMap
  exact Commute.sum_right _ _ _ (fun q _ => (h _).smul_right _)
#print axioms global_fixed
#print axioms global_commute
