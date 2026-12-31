import Mathlib.RepresentationTheory.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Coset.Basic

namespace LanglandsBCKit.GlobalInterfaces

/-! A left arithmetic quotient with right translation. The opposite
group permits the use of Mathlib's homogeneous space API without a
normality assumption on the arithmetic subgroup. -/

noncomputable section
namespace LanglandsBCGlobal.Automorphic

open MulOpposite
variable {G : Type*} [Group G] (Γ : Subgroup G)

abbrev Base := Gᵐᵒᵖ ⧸ Γ.op

def project (g : G) : Base Γ := QuotientGroup.mk (op g)

theorem onto : Function.Surjective (project Γ) := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨g.unop, rfl⟩

theorem projectEq (g h : G) : project Γ g = project Γ h ↔ h * g⁻¹ ∈ Γ :=
  QuotientGroup.eq

theorem projectLeft {γ : G} (h : γ ∈ Γ) (g : G) : project Γ (γ * g) = project Γ g :=
  QuotientGroup.mk_mul_of_mem (op g) (show op γ ∈ Γ.op from h)

theorem projectRight (g b : G) : project Γ (g * b) = op b • project Γ g := rfl

def descend {Y : Type*} (f : G → Y) (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) : Base Γ → Y :=
  Quotient.lift (fun g : Gᵐᵒᵖ => f g.unop) (by
    intro g k h
    have hk : k.unop * g.unop⁻¹ ∈ Γ := (QuotientGroup.leftRel_apply.mp h : g⁻¹ * k ∈ Γ.op)
    rw [← hf _ hk g.unop, inv_mul_cancel_right])

theorem descendApply {Y : Type*} (f : G → Y) (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g)
    (g : G) : descend Γ f hf (project Γ g) = f g := rfl

def regular : Representation ℂ G (Base Γ → ℂ) where
  toFun b :=
    { toFun := fun f x => f (op b • x)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext x
    exact congrArg f (one_smul Gᵐᵒᵖ x)
  map_mul' b c := by
    apply LinearMap.ext
    intro f
    funext x
    exact congrArg f (mul_smul (op c) (op b) x)

theorem regularApply (b : G) (f : Base Γ → ℂ) (g : G) :
    regular Γ b f (project Γ g) = f (project Γ (g * b)) := rfl

end LanglandsBCGlobal.Automorphic
end

end LanglandsBCKit.GlobalInterfaces
