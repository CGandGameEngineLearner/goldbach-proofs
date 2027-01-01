import Ambient169
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical

namespace CompactLevel
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (π : G →* End ℂ E) (K : Subgroup G)

variable (hs : ∀ x : E, IsOpen {g : G | π g x = x})
attribute [local instance] SmoothModule.add SmoothModule.linear

variable {B : Type} [Group B] (ρ : B →* End ℂ E) (U : Subgroup B)
  (hc : ∀ b g, Commute (ρ b) (π g))

def fixed : Submodule ℂ E where
  carrier := {x | (∀ k ∈ K, π k x = x) ∧ ∀ u ∈ U, ρ u x = x}
  zero_mem' := ⟨fun _ _ => map_zero _,fun _ _ => map_zero _⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨fun k hk => by rw [map_add,hx.1 k hk,hy.1 k hk],
      fun u hu => by rw [map_add,hx.2 u hu,hy.2 u hu]⟩
  smul_mem' := by
    intro c x hx
    exact ⟨fun k hk => by rw [map_smul,hx.1 k hk],fun u hu => by rw [map_smul,hx.2 u hu]⟩

def restrictOp (hc : ∀ b g, Commute (ρ b) (π g)) (T : BernsteinOperator G) :
    End ℂ (fixed π K ρ U) :=
  (act π hs T).restrict (by
    intro x hx
    constructor
    · intro k hk
      rw [← mul_apply_eq_comp,(commute_group π hs T k).symm.eq,mul_apply_eq_comp,hx.1 k hk]
    · intro u hu
      rw [← mul_apply_eq_comp,(natural π hs T _ (hc u)).eq,mul_apply_eq_comp,hx.2 u hu])

omit [IsTopologicalGroup G] in
theorem central_comm (T S : BernsteinOperator G) :
    Commute (restrictOp π K hs ρ U hc T) (restrictOp π K hs ρ U hc S) := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext (DFunLike.congr_fun (natural π hs S _ (commute_group π hs T)).eq x.val)
#print axioms central_comm
