import Triangular161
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
def bi : Submodule ℂ (G ⧸ A.K →₀ ℂ) where
  carrier := {f | ∀ k ∈ A.K, ∀ q : G ⧸ A.K, f (k • q) = f q}
  zero_mem' := by intro _ _ _; rfl
  add_mem' := by
    intro f g hf hg k hk q
    rw [Finsupp.add_apply,Finsupp.add_apply,hf k hk q,hg k hk q]
  smul_mem' := by
    intro c f hf k hk q
    rw [Finsupp.smul_apply,Finsupp.smul_apply,hf k hk q]

variable [Fintype I] (b : I → A.bi)

def supportBatch := Finset.univ.biUnion fun i => (b i).val.support

theorem support_sub (i : I) : (b i).val.support ⊆ A.supportBatch b :=
  fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩

theorem support_map (k : G) (hk : k ∈ A.K) :
    (A.supportBatch b).map (MulAction.toPerm k).toEmbedding = A.supportBatch b := by
  apply Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_map])
  intro q hq
  obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hq
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
  apply A.support_sub b i
  change k • p ∈ (b i).val.support
  rw [Finsupp.mem_support_iff,(b i).property k hk p]
  exact Finsupp.mem_support_iff.mp hi

def fromBatch : A.Kernel I (G ⧸ A.K) where
  t := A.supportBatch b
  g := fun _ q => q.out
  c := fun i => (b i).val
  left := by
    intro i k hk
    refine ⟨MulAction.toPerm k,A.support_map b k hk,?_⟩
    intro q _
    refine ⟨(b i).property k hk q,?_⟩
    have h : (↑(k*q.out) : G ⧸ A.K) = k • q := by
      change k • (↑q.out : G ⧸ A.K) = _
      rw [show (↑q.out : G ⧸ A.K) = q from Quotient.out_eq q]
    obtain ⟨z,hz⟩ := QuotientGroup.mk_out_eq_mul A.K (k*q.out)
    rw [h] at hz
    refine ⟨z⁻¹,?_⟩
    change k*q.out = (k • q).out * z.val⁻¹
    rw [hz,mul_inv_cancel_right]

#print axioms fromBatch
