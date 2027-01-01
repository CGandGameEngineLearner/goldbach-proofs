import Independent168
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

def centralTranslate (z : A.Z) (b : A.bi) : A.bi := by
  refine ⟨A.translateCoeff b z.val,?_⟩
  intro k hk q
  rw [A.translate_read,A.translate_read,← mul_smul,← show k*z.val⁻¹ = z.val⁻¹*k from
    A.comm z⁻¹ k,mul_smul,b.property k hk]

theorem central_product (z : A.Z) (b : A.bi) :
    A.convolution (A.centralTranslate z A.identityKernel) b = A.centralTranslate z b := by
  have e : (A.centralTranslate z A.identityKernel).val =
      Finsupp.single (↑z.val : G ⧸ A.K) 1 := by
    change Finsupp.equivMapDomain (MulAction.toPerm z.val : Equiv.Perm (G ⧸ A.K))
      (Finsupp.single (↑(1:G) : G ⧸ A.K) (1:ℂ)) = _
    rw [Finsupp.equivMapDomain_single]
    change Finsupp.single (↑(z.val*1) : G ⧸ A.K) (1:ℂ) = _
    rw [mul_one]
  apply Subtype.ext
  change (∑ q ∈ (A.singleBatch (A.centralTranslate z A.identityKernel)).t,
    (A.centralTranslate z A.identityKernel).val q • A.translateCoeff b q.out) = _
  rw [A.single_support,e,Finsupp.support_single _ one_ne_zero,Finset.sum_singleton,
    Finsupp.single_eq_same,one_smul]
  obtain ⟨k,hk⟩ := QuotientGroup.mk_out_eq_mul A.K z.val
  rw [hk]
  apply Finsupp.ext
  intro q
  rw [A.translate_read,mul_inv_rev,mul_smul,b.property _ (A.K.inv_mem k.property)]
  rfl
#print axioms central_product
