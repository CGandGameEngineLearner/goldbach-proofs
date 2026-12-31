import Mathlib
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace EmptyPatch

variable (C : Type 1) [Category.{0} C]

theorem same (x y : PUnit.{2}) : x = y := Subsingleton.elim _ _
theorem thin {x y : PUnit.{2}} (a b : x ⟶ y) : a = b := Subsingleton.elim _ _
theorem invert {x y : PUnit.{2}} (a : x ⟶ y) : IsIso a := by
  rw [thin a (eqToHom (same x y))]
  infer_instance

def unitStack : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1,1} where
  obj _ := Cat.of PUnit.{2}
  map _ := 𝟙 _
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by intros; ext; exact thin _ _
  map₂_whisker_right := by intros; ext; exact thin _ _
  map₂_associator := by intros; ext; exact thin _ _
  map₂_left_unitor := by intros; ext; exact thin _ _
  map₂_right_unitor := by intros; ext; exact thin _ _

theorem whole (J : GrothendieckTopology C) : (unitStack C).IsStack J := by
  apply Pseudofunctor.IsStack.of_isStackFor
  intro S R _
  constructor
  constructor
  · constructor
    intro x y f g _
    exact thin _ _
  · constructor
    intro x y f
    refine ⟨eqToHom (same x y), ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    intro i
    exact thin _ _
  · constructor
    intro D
    refine ⟨PUnit.unit, ⟨Pseudofunctor.DescentData.isoMk (fun i => eqToIso (same _ _)) ?_⟩⟩
    intros
    exact thin _ _

end EmptyPatch

theorem Conjectures.Cuts.Refute2ce999f4cd1ca2578c3e99eb : ¬ (by
  classical
  exact
    ∀ (S : AlgebraicGeometry.Scheme.{0}),
    let C := CategoryTheory.Over S
    let J := AlgebraicGeometry.Scheme.fpqcTopology.over S
    let ob := fun T : C => CategoryTheory.LocallyDiscrete.mk (Opposite.op T)
    ∀ (B : CategoryTheory.Pseudofunctor (CategoryTheory.LocallyDiscrete (Opposite C))
        CategoryTheory.Cat.{1,1}), B.IsStack J →
    (∀ T (x y : B.obj (ob T)) (g : Quiver.Hom x y), CategoryTheory.IsIso g) →
    ∀ (P : B.ObjectProperty) [P.IsClosedUnderMapObj] [P.IsClosedUnderIsomorphisms],
    let rep := fun (T : C) (x : B.obj (ob T)) (Z : C) (i : Quiver.Hom Z T) =>
      AlgebraicGeometry.IsClosedImmersion i.left ∧
      ∀ (V : C) (g : Quiver.Hom V T),
        (P.prop (ob V) ((B.map g.op.toLoc).toFunctor.obj x) ↔
          ∃ h : Quiver.Hom V Z, CategoryTheory.CategoryStruct.comp h i = g)
    (∀ T (x : B.obj (ob T)), ∃ R : CategoryTheory.Sieve T, R ∈ J T ∧
      ∀ (V : C) (g : Quiver.Hom V T), R g →
        ∃ (Z : C) (i : Quiver.Hom Z V), rep V ((B.map g.op.toLoc).toFunctor.obj x) Z i) →
    P.fullsubcategory.IsStack J ∧
    ∀ T (x : B.obj (ob T)), ∃ (Z : C) (i : Quiver.Hom Z T), rep T x Z i ∧
      (∀ (Z' : C) (i' : Quiver.Hom Z' T), rep T x Z' i' →
        ∃! e : CategoryTheory.Iso Z' Z, CategoryTheory.CategoryStruct.comp e.hom i = i') ∧
      ∀ (V : C) (g : Quiver.Hom V T) (W : C) (a : Quiver.Hom W Z) (b : Quiver.Hom W V),
        CategoryTheory.IsPullback a b i g → rep V ((B.map g.op.toLoc).toFunctor.obj x) W b) := by
  classical
  intro h
  let S := (⊥_ Scheme.{0})
  let B := EmptyPatch.unitStack (Over S)
  let P : B.ObjectProperty := ⟨fun _ _ => False⟩
  have hmap : P.IsClosedUnderMapObj := ⟨fun h _ => False.elim h⟩
  have hiso : P.IsClosedUnderIsomorphisms := by
    constructor
    intro X
    constructor
    intros
    contradiction
  have ans := h S B (EmptyPatch.whole _ _) (fun _ _ _ g => EmptyPatch.invert g) P (by
    intro T x
    have : IsEmpty T.left := Function.isEmpty T.hom
    refine ⟨⊥,?_,?_⟩
    · rw [GrothendieckTopology.mem_over_iff,OrderIso.map_bot]
      exact Scheme.bot_mem_propQCTopology _
    · intro V g hg
      exact False.elim hg)
  obtain ⟨Z,i,hi,_⟩ := ans.2 (Over.mk (𝟙 S)) PUnit.unit
  exact (hi.2 Z i).mpr ⟨𝟙 Z,Category.id_comp _⟩
