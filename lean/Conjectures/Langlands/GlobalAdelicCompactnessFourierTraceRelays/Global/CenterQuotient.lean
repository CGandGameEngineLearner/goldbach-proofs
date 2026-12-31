import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.DiscreteChart
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Translations
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.BorelSection
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace LanglandsBCKit.GlobalInterfaces

/-! First divide out the whole center. Only the image of the rational
subgroup in this group quotient enters the discrete fundamental domain. -/

noncomputable section
namespace LanglandsBCGlobal.Centered

open Automorphic MeasureTheory
variable {G : Type*} [Group G]

abbrev Adj (G : Type*) [Group G] := G ⧸ Subgroup.center G

abbrev quotient : G →* Adj G := QuotientGroup.mk' (Subgroup.center G)

abbrev image (H : Subgroup G) := H.map quotient

abbrev Space (H : Subgroup G) := Base (image H)

def point (H : Subgroup G) (g : G) : Space H := project (image H) (quotient g)

theorem countable (H : Subgroup G) [Countable H] : Countable (image H) :=
  Set.countable_coe_iff.mpr ((Set.countable_coe_iff.mp (inferInstance : Countable H)).image
    quotient)

theorem onto (H : Subgroup G) : Function.Surjective (point H) := by
  intro x
  obtain ⟨a, rfl⟩ := Automorphic.onto (image H) x
  exact ⟨a.out, congrArg (project _) (QuotientGroup.out_eq' a)⟩

theorem pointEq (H : Subgroup G) (g h : G) :
    point H g = point H h ↔ ∃ z : Subgroup.center G, ∃ u ∈ H, h = z.val * (u * g) := by
  rw [point, point, projectEq]
  constructor
  · rintro ⟨u, hu, e⟩
    have hz : h * (u * g)⁻¹ ∈ Subgroup.center G := by
      apply (QuotientGroup.eq_one_iff _).mp
      change quotient (h * (u * g)⁻¹) = 1
      rw [map_mul, map_inv, map_mul, e, inv_mul_cancel_right, mul_inv_cancel]
    exact ⟨⟨_, hz⟩, u, hu, (inv_mul_cancel_right _ _).symm⟩
  · rintro ⟨z,u,hu,rfl⟩
    refine ⟨u,hu,?_⟩
    have e : quotient z.val = 1 := (QuotientGroup.eq_one_iff _).mpr z.property
    rw [map_mul, e, one_mul, map_mul, mul_inv_cancel_right]

theorem pointLeft (H : Subgroup G) {u : G} (hu : u ∈ H) (g : G) :
    point H (u * g) = point H g := by
  rw [point, map_mul]
  exact projectLeft _ (show quotient u ∈ image H from ⟨u, hu, rfl⟩) _

variable [MeasurableSpace (Adj G)] {H : Subgroup G}

def representative (s : Section (image H)) (x : Space H) : G := (s.rep x).out

theorem repQuotient (s : Section (image H)) (x : Space H) :
    quotient (representative s x) = s.rep x := QuotientGroup.out_eq' _

theorem pointRep (s : Section (image H)) (x : Space H) :
    point H (representative s x) = x := by
  rw [point, repQuotient, s.proj]

theorem representativeDomain (s : Section (image H)) (g : G) :
    ∃ z : Subgroup.center G, ∃ u ∈ H, g = z.val * (u * representative s (point H g)) :=
  (pointEq _ _ _).mp (pointRep _ _)

end LanglandsBCGlobal.Centered
end

end LanglandsBCKit.GlobalInterfaces
