import FiniteConsequence167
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

def translateCoeff (c : A.bi) (g : G) : G ⧸ A.K →₀ ℂ :=
  Finsupp.equivMapDomain (MulAction.toPerm g) c.val

theorem translate_read (c : A.bi) (g : G) (q : G ⧸ A.K) :
    A.translateCoeff c g q = c.val (g⁻¹ • q) := rfl

def productKernel (D : A.Kernel I J) (i : I) (c : A.bi) : A.bi := by
  refine ⟨∑ j ∈ D.t, D.c i j • A.translateCoeff c (D.g i j),?_⟩
  intro k hk q
  obtain ⟨σ,hs,ht⟩ := D.left i k hk
  rw [Finsupp.finsetSum_apply,Finsupp.finsetSum_apply]
  conv => lhs; rw [← hs,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨e,l,hl⟩ := ht j hj
  simp only [Equiv.coe_toEmbedding,Finsupp.smul_apply,e,translate_read]
  have he : (D.g i (σ j))⁻¹ * k = l.val * (D.g i j)⁻¹ := by
    rw [← mul_inv_eq_iff_eq_mul.mpr hl]
    group
  rw [← mul_smul,he,mul_smul,c.property l l.property]
#print axioms productKernel
