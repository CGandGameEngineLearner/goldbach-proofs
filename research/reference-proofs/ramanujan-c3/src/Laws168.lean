import Action168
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

variable [TopologicalSpace G]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {R : A.bi → End ℂ H}

structure KernelLaws (R : A.bi → End ℂ H) : Prop where
  add : ∀ b c, R (b+c) = R b + R c
  scale : ∀ (a : ℂ) b, R (a • b) = a • R b
  mul : ∀ b c, R (A.convolution b c) = R b * R c
  one : R A.identityKernel = 1

theorem unitary_laws (h : A.UnitaryLevel R) : A.KernelLaws R := by
  obtain ⟨_,_,ν,_,_,V,_,_,π,L,hu,hi,hk,hl⟩ := h
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    rw [← hi,hx,inner_zero_left]
  constructor
  · intro b c
    apply LinearMap.ext
    intro x
    apply hinj
    rw [LinearMap.add_apply,map_add,hl,hl,hl,apply_sum,apply_sum,apply_sum,Submodule.coe_add,map_add]
  · intro a b
    apply LinearMap.ext
    intro x
    apply hinj
    rw [LinearMap.smul_apply,map_smul,hl,hl,apply_sum,apply_sum,Submodule.coe_smul_of_tower,map_smul]
  · intro b c
    apply LinearMap.ext
    intro x
    apply hinj
    rw [mul_apply_eq_comp,hl,hl,hl,A.apply_mul π _ (hk x)]
  · apply LinearMap.ext
    intro x
    apply hinj
    rw [hl,A.apply_one π _ (hk x)]
    rfl
#print axioms unitary_laws
