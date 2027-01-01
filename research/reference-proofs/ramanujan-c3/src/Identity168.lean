import Pairing168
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

def identityKernel : A.bi := by
  refine ⟨Finsupp.single (↑(1:G)) 1,?_⟩
  intro k hk q
  have h : k • (↑(1:G) : G ⧸ A.K) = (↑(1:G) : G ⧸ A.K) := by
    change (↑(k*1) : G ⧸ A.K) = _
    rw [mul_one,← QuotientGroup.mk_mul_of_mem (1:G) hk,one_mul]
  have he : (↑(1:G) : G ⧸ A.K) = k • q ↔ (↑(1:G) : G ⧸ A.K) = q :=
    ⟨fun e => MulAction.injective k (h.trans e),fun e => e ▸ h.symm⟩
  simp only [Finsupp.single_apply,he]

variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem identity_read (f : G → V) (hf : ∀ g (k : A.K), f (g*k.val) = f g) :
    A.sumOn f A.identityKernel.val = f 1 := by
  obtain ⟨k,hk⟩ := QuotientGroup.mk_out_eq_mul A.K (1:G)
  change Finsupp.linearCombination ℂ (fun q : G ⧸ A.K => f q.out) (Finsupp.single (↑(1:G)) 1) = _
  rw [Finsupp.linearCombination_single,one_smul,hk,hf]
#print axioms identity_read
