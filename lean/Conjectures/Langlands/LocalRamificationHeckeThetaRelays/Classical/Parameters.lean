import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.IsomorphismClasses

namespace LanglandsBCKit.LocalInterfaces

/-! Ordinary L-parameter categories. Fix the projection of the source
group into the Weil group or a quotient. Only vertical natural maps are
allowed. Topological and semisimplicity conditions are independent
object predicates. -/

noncomputable section
namespace LanglandsBCLocal.Parameters

open CategoryTheory


variable {Γ W L : Type*} [Group Γ] [Group W] [Group L]

abbrev project (Γ : Type*) [Group Γ] (p : L →* W) :=
  (CategoryTheory.Functor.whiskeringRight (SingleObj Γ) (SingleObj L) (SingleObj W)).obj p.toFunctor

abbrev Lifts (p : L →* W) (b : Γ →* W) := (project Γ p).Fiber b.toFunctor

abbrev Classes (p : L →* W) (b : Γ →* W) := Quotient (isIsomorphicSetoid (Lifts p b))

variable {p : L →* W} {b : Γ →* W}

def ofHom (ρ : Γ →* L) (h : p.comp ρ = b) : Lifts p b :=
  ⟨ρ.toFunctor, (MonoidHom.comp_toFunctor ρ p).symm.trans (congrArg MonoidHom.toFunctor h)⟩

def read (A : Lifts p b) : Γ →* L := (SingleObj.mapHom Γ L).symm A.val

theorem over (A : Lifts p b) : p.comp (read A) = b := by
  apply (SingleObj.mapHom Γ W).injective
  rw [SingleObj.mapHom_comp, read, Equiv.apply_symm_apply]
  exact A.property

theorem ofRead (A : Lifts p b) : ofHom (read A) (over A) = A :=
  Subtype.ext ((SingleObj.mapHom Γ L).apply_symm_apply A.val)

theorem readOf (ρ : Γ →* L) (h : p.comp ρ = b) : read (ofHom ρ h) = ρ :=
  (SingleObj.mapHom Γ L).symm_apply_apply ρ

def label (A : Lifts p b) : Classes p b := Quotient.mk _ A

variable {A B D : Lifts p b}

def value (a : A ⟶ B) : L := a.val.app (SingleObj.star Γ)

theorem ext {a c : A ⟶ B} (h : value a = value c) : a = c := by
  apply Subtype.ext
  exact NatTrans.ext (funext fun _ => h)

theorem valueId (A : Lifts p b) : value (𝟙 A) = 1 := rfl

theorem valueComp (a : A ⟶ B) (c : B ⟶ D) : value (a ≫ c) = value c * value a := rfl

theorem vertical (a : A ⟶ B) : p (value a) = 1 := by
  have _ := a.property
  have h := NatTrans.congr_app (IsHomLift.fac' (project Γ p) (𝟙 b.toFunctor) a.val)
    (SingleObj.star Γ)
  simp only [NatTrans.comp_app, eqToHom_app, eqToHom_refl, Category.id_comp] at h
  exact h

theorem natural (a : A ⟶ B) (g : Γ) : value a * read A g = read B g * value a :=
  a.val.naturality (X := SingleObj.star Γ) (Y := SingleObj.star Γ) g

def arrow (x : L) (hx : p x = 1) (h : ∀ g, x * read A g = read B g * x) : A ⟶ B := by
  let t : A.val ⟶ B.val := { app := fun _ => x, naturality := fun _ _ g => h g }
  refine ⟨t, IsHomLift.of_fac' _ _ _ A.property B.property ?_⟩
  apply NatTrans.ext
  funext i
  simp only [NatTrans.comp_app, eqToHom_app, eqToHom_refl, Category.id_comp]
  exact hx

theorem valueArrow (x : L) (hx : p x = 1) (h : ∀ g, x * read A g = read B g * x) :
    value (arrow x hx h) = x := rfl

def iso (a : A ⟶ B) : A ≅ B where
  hom := a
  inv := arrow (value a)⁻¹ (by rw [map_inv, vertical, inv_one]) (fun g => by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, natural, mul_assoc, mul_inv_cancel, mul_one])
  hom_inv_id := ext (by rw [valueComp, valueArrow, inv_mul_cancel, valueId])
  inv_hom_id := ext (by rw [valueComp, valueArrow, mul_inv_cancel, valueId])

theorem labelEq (A B : Lifts p b) :
    label A = label B ↔ ∃ x : p.ker, ∀ g, x.val * read A g = read B g * x.val := by
  constructor
  · intro h
    obtain ⟨e⟩ := Quotient.exact h
    exact ⟨⟨value e.hom, vertical e.hom⟩, natural e.hom⟩
  · rintro ⟨x, hx⟩
    exact Quotient.sound (show Nonempty (A ≅ B) from ⟨iso (arrow x.val x.property hx)⟩)

end LanglandsBCLocal.Parameters
end

end LanglandsBCKit.LocalInterfaces
