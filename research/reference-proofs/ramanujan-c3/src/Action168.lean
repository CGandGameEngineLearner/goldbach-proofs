import Satake168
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

variable (π : G →* End ℂ E) (x : E) (hx : ∀ k ∈ A.K, π k x = x)

theorem apply_sum (b : A.bi) :
    A.applyK π x b = A.sumOn (fun g => π g x) b.val := (A.sum_read (fun g => π g x) b).symm

include hx in
theorem right_π (g : G) (k : A.K) : π (g*k.val) x = π g x := by
  rw [map_mul,mul_apply_eq_comp,hx k k.property]

include hx in
theorem apply_mul (b c : A.bi) :
    A.applyK π x (A.convolution b c) = A.applyK π (A.applyK π x c) b := by
  rw [A.apply_sum,A.convolution_read _ (A.right_π π x hx)]
  simp only [applyK,kernelValue,map_sum,map_smul,map_mul,mul_apply_eq_comp]

include hx in
theorem apply_one : A.applyK π x A.identityKernel = x := by
  rw [apply_sum,A.identity_read _ (A.right_π π x hx),map_one]
  rfl
#print axioms apply_mul
#print axioms apply_one
