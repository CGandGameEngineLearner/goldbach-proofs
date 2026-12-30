import Projected169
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


variable (ho : IsOpen (K : Set G)) (hk : IsCompact (K : Set G)) (hu : IsUnitaryAction π)
  [FiniteDimensional ℂ (fixed π K ρ U)]

include ho hk hu in
theorem star_comm (T S : BernsteinOperator G) :
    Commute (star (restrictOp π K hs ρ U hc T)) (restrictOp π K hs ρ U hc S) := by
  apply LinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [mul_apply_eq_comp,mul_apply_eq_comp,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
  exact (projected π K hs ρ U hc ho hk hu T y _ (commute_group π hs S) x).symm
#print axioms star_comm
