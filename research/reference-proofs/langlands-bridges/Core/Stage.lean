import Mathlib
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace LiuStage
universe u
theorem PointedEtaleSection :
  (by
  classical
  exact
    ∀ (X Y S : AlgebraicGeometry.Scheme.{u}) (p : Quiver.Hom Y X) [AlgebraicGeometry.Etale p] [AlgebraicGeometry.IsSeparated p]
      (s t : Quiver.Hom X Y) (b : Quiver.Hom S X),
      CategoryTheory.CategoryStruct.comp s p = CategoryTheory.CategoryStruct.id X → CategoryTheory.CategoryStruct.comp t p = CategoryTheory.CategoryStruct.id X → CategoryTheory.CategoryStruct.comp b s = CategoryTheory.CategoryStruct.comp b t →
      (∀ U : Set X, IsClopen U → Set.range b ⊆ U → U = Set.univ) →
      s = t) := by
  intro X Y S p _ _ s t b hs ht hb h
  let f : X ⟶ pullback p p := pullback.lift s t (hs.trans ht.symm)
  let d := pullback.diagonal p
  have hd : IsClopen (Set.range d) :=
    ⟨d.isClosedEmbedding.isClosed_range, d.isOpenEmbedding.isOpen_range⟩
  have eq : (b ≫ s) ≫ d = b ≫ f := by
    apply pullback.hom_ext <;> simp [d,f,hb]
  have hu : f ⁻¹' Set.range d = Set.univ := by
    apply h _ (hd.preimage f.continuous)
    rintro _ ⟨a,rfl⟩
    exact ⟨(b ≫ s) a, congrArg (fun l : S ⟶ pullback p p => l a) eq⟩
  have sub : Set.range f ⊆ Set.range d := by
    rintro _ ⟨a,rfl⟩
    exact show a ∈ f ⁻¹' Set.range d by rw [hu];trivial
  have he := IsOpenImmersion.lift_fac d f sub
  have u := congrArg (fun l : X ⟶ pullback p p => l ≫ pullback.fst p p) he
  have v := congrArg (fun l : X ⟶ pullback p p => l ≫ pullback.snd p p) he
  simp only [d,f,Category.assoc,pullback.diagonal_fst,pullback.diagonal_snd,Category.comp_id,pullback.lift_fst,pullback.lift_snd] at u v
  exact u.symm.trans v

def Sections {X Y : Scheme.{u}} (p : Y ⟶ X) := {s : X ⟶ Y // s ≫ p = 𝟙 X}
def Lifts {X Y B : Scheme.{u}} (p : Y ⟶ X) (b : B ⟶ X) := {z : B ⟶ Y // z ≫ p = b}

def restrict {X Y B : Scheme.{u}} (p : Y ⟶ X) (b : B ⟶ X) (a : Sections p) :
    Lifts p b := ⟨b ≫ a.val, by simp [a.property]⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem fiber_bijective {X Y : Scheme.{u}} [PreconnectedSpace X]
    {K : Type u} [Field K] (p : Y ⟶ X) [Etale p] [IsSeparated p]
    (b : Spec (.of K) ⟶ X)
    (split : ∀ y : Y, ∃ a : Sections p, y ∈ Set.range a.val) :
    Function.Bijective (restrict p b) := by
  constructor
  · intro a c e
    apply Subtype.ext
    refine PointedEtaleSection X Y _ p a.val c.val b a.property c.property
      (congrArg Subtype.val e) ?_
    intro U hU hb
    exact (isClopen_iff.mp hU).resolve_left (Set.Nonempty.ne_empty ⟨b default, hb ⟨_, rfl⟩⟩)
  · intro z
    obtain ⟨a,ha⟩ := split (z.val default)
    have : IsOpenImmersion a.val := by
      have h : IsOpenImmersion (a.val ≫ p) := by rw [a.property]; infer_instance
      have : MorphismProperty.HasOfPostcompProperty @IsOpenImmersion @Etale := by
        rw [MorphismProperty.hasOfPostcompProperty_iff_le_diagonal]
        intro V W f hf
        have : Etale f := hf
        exact inferInstanceAs (IsOpenImmersion (pullback.diagonal f))
      exact MorphismProperty.of_postcomp @IsOpenImmersion
        (W' := @Etale) a.val p inferInstance h
    have hsub : Set.range z.val ⊆ Set.range a.val := by
      rintro _ ⟨x,rfl⟩
      rwa [Subsingleton.elim x default]
    let l := IsOpenImmersion.lift a.val z.val hsub
    have hl : l ≫ a.val = z.val := IsOpenImmersion.lift_fac _ _ _
    have el : l = b := by
      simpa [Category.assoc,a.property,z.property] using
        congrArg (fun f => f ≫ p) hl
    exact ⟨a,Subtype.ext (show b ≫ a.val = z.val by simpa only [el] using hl)⟩

open Opposite
variable {S : Scheme.{u}}
    {F G : Sheaf (Scheme.smallEtaleTopology S) (Type u)}
    (φ : F ⟶ G)
    {ι : Type*} {Ω : ι → Type u} [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)]
    (s : ∀ i, Spec (.of (Ω i)) ⟶ S)
    (hs : ⋃ i, Set.range (s i) = Set.univ)

include hs in
theorem compare
    (X Y : ι → Scheme.{u}) [∀ i, PreconnectedSpace (X i)]
    (p : ∀ i, Y i ⟶ X i) [∀ i, Etale (p i)] [∀ i, IsSeparated (p i)]
    (b : ∀ i, Spec (.of (Ω i)) ⟶ X i)
    (split : ∀ i (y : Y i), ∃ a : Sections (p i), y ∈ Set.range a.val)
    (e : ∀ i, (Scheme.pointSmallEtale (s i)).sheafFiber.obj F ≃ Sections (p i))
    (d : ∀ i, (Scheme.pointSmallEtale (s i)).sheafFiber.obj G ≃ Lifts (p i) (b i))
    (comm : ∀ i x, d i ((Scheme.pointSmallEtale (s i)).sheafFiber.map φ x) =
      restrict (p i) (b i) (e i x)) : IsIso φ := by
  apply +allowSynthFailures (Scheme.isConservative_pointSmallEtale s hs).jointlyReflectIsomorphisms_type.isIso
  rintro ⟨_,⟨i⟩⟩
  apply (isIso_iff_bijective _).mpr
  have eq : ⇑((Scheme.pointSmallEtale (s i)).sheafFiber.map φ) =
      (d i).symm ∘ restrict (p i) (b i) ∘ e i := by
    funext x
    exact ((d i).symm_apply_eq.mpr (comm i x).symm).symm
  rw [eq]
  exact (d i).symm.bijective.comp
    ((fiber_bijective _ _ (split i)).comp (e i).bijective)

theorem extend [IsIso φ] (U : S.Etale) (z : G.obj.obj (op U)) :
    ∃! a : F.obj.obj (op U), φ.hom.app (op U) a = z := by
  have : IsIso (φ.hom.app (op U)) := by
    change IsIso (((sheafToPresheaf _ _).map φ).app (op U))
    infer_instance
  obtain ⟨a, ha⟩ := ((isIso_iff_bijective _).mp this).surjective z
  exact ⟨a,ha,fun _ h => ((isIso_iff_bijective _).mp this).injective (h.trans ha.symm)⟩
include hs in
theorem extendStage
    (X Y : ι → Scheme.{u}) [∀ i, PreconnectedSpace (X i)]
    (p : ∀ i, Y i ⟶ X i) [∀ i, Etale (p i)] [∀ i, IsSeparated (p i)]
    (b : ∀ i, Spec (.of (Ω i)) ⟶ X i)
    (split : ∀ i (y : Y i), ∃ a : Sections (p i), y ∈ Set.range a.val)
    (e : ∀ i, (Scheme.pointSmallEtale (s i)).sheafFiber.obj F ≃ Sections (p i))
    (d : ∀ i, (Scheme.pointSmallEtale (s i)).sheafFiber.obj G ≃ Lifts (p i) (b i))
    (comm : ∀ i x, d i ((Scheme.pointSmallEtale (s i)).sheafFiber.map φ x) =
      restrict (p i) (b i) (e i x))
    {A D : Scheme.{u}} (q : D ⟶ A) (t : S ⟶ A)
    (α : F.obj.obj (op (Scheme.Etale.mk (𝟙 S))) ≃ Sections q)
    (β : G.obj.obj (op (Scheme.Etale.mk (𝟙 S))) ≃ Lifts q t)
    (compat : ∀ x, β (φ.hom.app (op (Scheme.Etale.mk (𝟙 S))) x) = restrict q t (α x))
    (z : S ⟶ D) (hz : z ≫ q = t) :
    ∃! a : Sections q, t ≫ a.val = z := by
  have : IsIso φ := compare φ s hs X Y p b split e d comm
  obtain ⟨a,ha,uniq⟩ := extend φ (Scheme.Etale.mk (𝟙 S)) (β.symm ⟨z,hz⟩)
  refine ⟨α a, ?_, ?_⟩
  · have eq := compat a
    rw [ha] at eq
    exact congrArg Subtype.val (eq.symm.trans (β.apply_symm_apply ⟨z,hz⟩))
  · intro c hc
    obtain ⟨x,rfl⟩ := α.surjective c
    apply congrArg α
    apply uniq
    apply β.injective
    rw [compat]
    refine Eq.trans ?_ (β.apply_symm_apply ⟨z,hz⟩).symm
    exact Subtype.ext hc

/-- Compatibility for an inclusion into a larger stage with its pulled-back covering. -/
theorem restrictStage {A D A' D' : Scheme.{u}}
    (q : D ⟶ A) (q' : D' ⟶ A') (i : A ⟶ A') (j : D ⟶ D')
    (sq : IsPullback q j i q')
    (t : S ⟶ A) (z : S ⟶ D)
    (u : ∃! a : Sections q, t ≫ a.val = z)
    (a : Sections q) (ha : t ≫ a.val = z)
    (a' : Sections q') (ha' : (t ≫ i) ≫ a'.val = z ≫ j) :
    a.val ≫ j = i ≫ a'.val := by
  let c : Sections q :=
    ⟨sq.lift (𝟙 A) (i ≫ a'.val) (by simp [a'.property]), sq.lift_fst _ _ _⟩
  have hc : c.val ≫ j = i ≫ a'.val := sq.lift_snd _ _ _
  have eq : t ≫ c.val = z := by
    apply sq.hom_ext
    · simp [c.property, ← ha, a.property]
    · rw [Category.assoc,hc,← Category.assoc,ha']
  have he := u.unique ha eq
  rw [he,hc]

#print axioms restrictStage
#print axioms fiber_bijective
#print axioms compare
#print axioms extend
#print axioms extendStage
end LiuStage
