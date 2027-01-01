import Global169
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

theorem central_read (v : E) (hv : ∀ k ∈ A.K, ρ k v = v) (z : A.Z) :
    A.globalMap ρ (A.centralTranslate z A.identityKernel) v = ρ z.val v := by
  rw [A.global_read,A.apply_sum]
  change A.sumOn (fun g => ρ g v) (A.translateCoeff A.identityKernel z.val) = _
  rw [A.translated_sum _ (A.right_π ρ v hv)]
  have e := A.apply_one ρ v hv
  rw [A.apply_sum,A.sum_read] at e
  conv => rhs; rw [← e,map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_smul,map_mul,mul_apply_eq_comp]
#print axioms central_read
