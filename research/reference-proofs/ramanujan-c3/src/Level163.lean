import Coset163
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

def kernelValue (b : A.bi) (q : G ⧸ A.K) : E := b.val q • π q.out x

def applyK (b : A.bi) : E := ∑ q ∈ b.val.support, A.kernelValue π x b q

include hx in
theorem kernel_read (b : A.bi) (g : G) :
    A.kernelValue π x b ↑g = b.val ↑g • π g x := by
  obtain ⟨k,hk⟩ := QuotientGroup.mk_out_eq_mul A.K g
  rw [kernelValue,hk,map_mul,mul_apply_eq_comp,hx k k.property]

theorem kernel_off (b : A.bi) (q : G ⧸ A.K) (hq : q ∉ b.val.support) :
    A.kernelValue π x b q = 0 := by
  rw [kernelValue,Finsupp.notMem_support_iff.mp hq,zero_smul]


variable [TopologicalSpace G] [IsTopologicalGroup G]
  (ho : IsOpen (A.K : Set G)) (hc : IsCompact (A.K : Set G))

include hx in
theorem kernel_pair (hu : IsUnitaryAction π) (b : A.bi) (g : G) :
    ⟪A.kernelValue π x b ↑(g⁻¹),x⟫_ℂ =
    ⟪x,A.kernelValue π x (A.adj ho hc b) ↑g⟫_ℂ := by
  have h := hu g (π g⁻¹ x) x
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one] at h
  rw [A.kernel_read π x hx,A.kernel_read π x hx,A.adj_read,inner_smul_left,
    inner_smul_right,← h]
  rfl
#print axioms kernel_pair
