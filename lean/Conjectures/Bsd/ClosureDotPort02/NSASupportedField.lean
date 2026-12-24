import Conjectures.Bsd.ClosureDotPort02.NSARuntimePure
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.Algebra.Field.TransferInstance

/- [NEED-PC1] The existing bounded-history carrier is a subfield of the
   ultrafilter germ field. Transport its operations and order along the
   actual germ equivalence, retaining the finite-stage representation rules.
   Compare the field portion of NSA/Algebra, OpenAI/math revision
   25d68c071b4859f800ddbe07a3d51f37830104d2, blob
   961be62bf403ea87d9350738216259c017f458d7.
   SPDX-License-Identifier: Apache-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

open Filter ShelfModel GermKit
universe u
variable {α : Type u}

namespace GermKit

def supportedSubfield (α : Type u) [Field α] : Subfield (Germ full α) := by
  let M : Submonoid (Germ full α) :=
    { carrier := {d | ∃ (j : Stage) (x : Sample → α),
        (↑(x ∘ trim j) : Germ full α) = d}
      one_mem' := (g .first (fun _ => (1 : α))).property
      mul_mem' := by
        intro a b ha hb
        exact (G.map₂ (· * ·) (⟨a, ha⟩ : G α) (⟨b, hb⟩ : G α)).property }
  let S : Subsemiring (Germ full α) :=
    ⟨M, (by
      intro a b ha hb
      exact (G.map₂ (· + ·) (⟨a, ha⟩ : G α) (⟨b, hb⟩ : G α)).property),
      (g .first (fun _ => (0 : α))).property⟩
  let R : Subring (Germ full α) := ⟨S, by
    intro a ha
    exact (G.map Neg.neg (⟨a, ha⟩ : G α)).property⟩
  exact ⟨R, by
    intro a ha
    exact (G.map Inv.inv (⟨a, ha⟩ : G α)).property⟩

def supportedEquiv (α : Type u) [Field α] : Hy α ≃ supportedSubfield α :=
  germEquiv α

end GermKit

instance boundedHyField [Field α] : Field (Hy α) :=
  (supportedEquiv α).field

def supportedRingEquiv [Field α] : Hy α ≃+* supportedSubfield α where
  toEquiv := supportedEquiv α
  map_add' x y := (supportedEquiv α).apply_symm_apply _
  map_mul' x y := (supportedEquiv α).apply_symm_apply _

def supportedToGerm [Field α] : Hy α →+* Germ full α :=
  (supportedSubfield α).subtype.comp (supportedRingEquiv (α := α)).toRingHom

theorem supportedToGerm_apply [Field α] (x : Hy α) :
    supportedToGerm x = (germEquiv α x).1 := rfl

theorem supportedToGerm_injective [Field α] :
    Function.Injective (supportedToGerm (α := α)) :=
  (supportedSubfield α).subtype_injective.comp (supportedRingEquiv (α := α)).injective

instance boundedHyLinearOrder [Field α] [LinearOrder α] : LinearOrder (Hy α) :=
  LinearOrder.lift' (supportedEquiv α) (supportedEquiv α).injective

instance boundedHyStrictOrderedRing [Field α] [LinearOrder α] [IsStrictOrderedRing α] :
    IsStrictOrderedRing (Hy α) :=
  Function.Injective.isStrictOrderedRing (supportedRingEquiv (α := α))
    (map_zero (supportedRingEquiv (α := α))) (map_one (supportedRingEquiv (α := α)))
    (map_add (supportedRingEquiv (α := α))) (map_mul (supportedRingEquiv (α := α)))
    Iff.rfl Iff.rfl

def supportedStdHom (α : Type u) [Field α] : α →+* Hy α where
  toFun := std
  map_zero' := by
    apply supportedToGerm_injective
    rw [map_zero] <;> rfl
  map_one' := by
    apply supportedToGerm_injective
    rw [map_one] <;> rfl
  map_add' x y := by
    apply supportedToGerm_injective
    rw [map_add] <;> rfl
  map_mul' x y := by
    apply supportedToGerm_injective
    rw [map_mul] <;> rfl

theorem supportedStdHom_apply [Field α] (x : α) : supportedStdHom α x = std x :=
  rfl

section RepRules
variable {j : Stage} {x y : Hy α} {a b : Sample → α}

theorem Rep.field_add [Field α] (hx : Rep j x a) (hy : Rep j y b) :
    Rep j (x + y) (fun i => a i + b i) := by
  apply rep_hy.mpr
  apply Subtype.ext
  change supportedToGerm (α := α) (x+y) = (g j (fun i => a i + b i)).1
  rw [map_add]
  rw [supportedToGerm_apply x, supportedToGerm_apply y, rep_hy.mp hx, rep_hy.mp hy]
  change (↑(a ∘ trim j) : Germ full α) + ↑(b ∘ trim j) =
    ↑((fun i => a i + b i) ∘ trim j)
  rw [← Germ.coe_add] <;> rfl

theorem Rep.field_mul [Field α] (hx : Rep j x a) (hy : Rep j y b) :
    Rep j (x * y) (fun i => a i * b i) := by
  apply rep_hy.mpr
  apply Subtype.ext
  change supportedToGerm (α := α) (x*y) = (g j (fun i => a i * b i)).1
  rw [map_mul]
  rw [supportedToGerm_apply x, supportedToGerm_apply y, rep_hy.mp hx, rep_hy.mp hy]
  change (↑(a ∘ trim j) : Germ full α) * ↑(b ∘ trim j) =
    ↑((fun i => a i * b i) ∘ trim j)
  rw [← Germ.coe_mul] <;> rfl

theorem Rep.field_neg [Field α] (hx : Rep j x a) :
    Rep j (-x) (fun i => -a i) := by
  apply rep_hy.mpr
  apply Subtype.ext
  change supportedToGerm (α := α) (-x) = (g j (fun i => -a i)).1
  rw [map_neg]
  rw [supportedToGerm_apply x, rep_hy.mp hx]
  change -(↑(a ∘ trim j) : Germ full α) = ↑((fun i => -a i) ∘ trim j)
  rw [← Germ.coe_neg] <;> rfl

theorem Rep.field_inv [Field α] (hx : Rep j x a) :
    Rep j (x⁻¹) (fun i => (a i)⁻¹) := by
  apply rep_hy.mpr
  apply Subtype.ext
  change supportedToGerm (α := α) (x⁻¹) = (g j (fun i => (a i)⁻¹)).1
  rw [map_inv₀]
  rw [supportedToGerm_apply x, rep_hy.mp hx]
  change (↑(a ∘ trim j) : Germ full α)⁻¹ = ↑((fun i => (a i)⁻¹) ∘ trim j)
  rw [← Germ.coe_inv] <;> rfl

theorem Rep.field_le [Field α] [LinearOrder α]
    (hx : Rep j x a) (hy : Rep j y b) :
    x ≤ y ↔ ∀ᶠ i in base j, a i ≤ b i := by
  change (germEquiv α x).1 ≤ (germEquiv α y).1 ↔ _
  rw [rep_hy.mp hx, rep_hy.mp hy]
  exact Germ.coe_le

theorem Rep.field_lt [Field α] [LinearOrder α]
    (hx : Rep j x a) (hy : Rep j y b) :
    x < y ↔ ∀ᶠ i in base j, a i < b i := by
  change (germEquiv α x).1 < (germEquiv α y).1 ↔ _
  rw [rep_hy.mp hx, rep_hy.mp hy]
  exact Germ.coe_lt

end RepRules

end OAI.NumberTheory.RankCircuits.NSA
