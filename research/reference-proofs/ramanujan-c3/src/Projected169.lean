import Fixed169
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
theorem projected (T : BernsteinOperator G) (y : fixed π K ρ U)
    (R : End ℂ E) (hR : ∀ g, Commute R (π g)) (x : fixed π K ρ U) :
    ⟪x.val,R (star (restrictOp π K hs ρ U hc T) y).val⟫_ℂ =
    ⟪act π hs T x.val,R y.val⟫_ℂ := by
  let v := reverseOp π K ho T y.val
  obtain ⟨z,hz,he,hp⟩ := average π K hu v (finite_orbit π K hk hs v)
  have hf : z ∈ fixed π K ρ U := by
    refine ⟨hz,fun u h => he _ (hc u) ?_⟩
    unfold v
    rw [← mul_apply_eq_comp,(reverse_commute π K ho T _ (hc u)).eq,mul_apply_eq_comp,y.property.2 u h]
  have ha : star (restrictOp π K hs ρ U hc T) y = ⟨z,hf⟩ := by
    apply ext_inner_left ℂ
    intro t
    rw [LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
    change ⟪act π hs T t.val,y.val⟫_ℂ = ⟪t.val,z⟫_ℂ
    have ht : ⟪t.val,z⟫_ℂ = ⟪t.val,v⟫_ℂ :=
      hp 1 (fun _ => Commute.one_left _) t.val t.property.1
    exact ((ht.trans (reverse_inner π K hs ho hu T _ _ t.property.1))).symm
  rw [ha]
  change ⟪x.val,R z⟫_ℂ = _
  rw [hp R hR x.val x.property.1]
  unfold v
  rw [← mul_apply_eq_comp,(reverse_commute π K ho T _ hR).eq,mul_apply_eq_comp]
  exact reverse_inner π K hs ho hu T _ _ x.property.1
#print axioms projected
