/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# Vanishing of `Ext¹`-classes pushed along an exact functor

Let `G : C ⥤ D` be an exact functor between abelian categories and `S` a short exact sequence
in `C`. A class of `Ext¹(A, S.X₁)` of the form `a ∘ δ_S`, with `a : A ⟶ S.X₃` and `δ_S` the
extension class of `S`, pushed forward along `G` and pulled back along some `u : A' ⟶ G A`,
vanishes exactly when `u ≫ G a` lifts along `G S.g`. When `S.X₂` is injective every class of
`Ext¹(A, S.X₁)` has this form, so the vanishing of the pushed-forward class only depends on the
functor `G` up to isomorphism and on `u` up to precomposition.

## Main statements

- `CategoryTheory.Abelian.Ext.mk₀_comp_mapExactFunctor_eq_zero_iff`: the lifting criterion.
- `CategoryTheory.Abelian.Ext.mk₀_comp_mapExactFunctor_comp_eq_zero_iff`: the class pushed
  forward along `G₁` and then along `G₂` vanishes exactly when it vanishes pushed forward
  along any functor isomorphic to `G₁ ⋙ G₂`.
- `CategoryTheory.Abelian.Ext.mapExactFunctor_mapExactFunctor_of_iso`: pushing an `Ext`-class
  forward along `G₁` and then along `G₂` is pushing it forward along any `G ≅ G₁ ⋙ G₂`, up to
  the isomorphisms given by the comparison.
- `CategoryTheory.Abelian.Ext.mapExactFunctor_evaluation_comp_mk₀_of_tower`: a derived equation
  between degree-two classes of towers, related by termwise maps after a termwise exact functor,
  gives the corresponding equation of `Ext` classes on every level.
- `CategoryTheory.Abelian.Ext.eq_of_comp_mk₀_of_natural`: a comparison of targets which
  transports a class natural under an exact functor, and whose postcomposition is detected by
  the target class, is the given target comparison.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe w w' w'' v v' v'' u u' u''

namespace CategoryTheory.Abelian.Ext

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasExt.{w} C] [HasExt.{w'} D]

/-- A class `a ∘ δ_S` of `Ext¹(A, S.X₁)`, pushed forward along an exact functor `G` and pulled
back along `u : A' ⟶ G A`, is the class `(u ≫ G a) ∘ δ_{G S}`. -/
lemma mk₀_comp_mapExactFunctor_mk₀_comp_extClass (G : C ⥤ D) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] {S : ShortComplex C}
    (hS : S.ShortExact) {A : C} {A' : D} (a : A ⟶ S.X₃) (u : A' ⟶ G.obj A) :
    (mk₀ u).comp (((mk₀ a).comp hS.extClass (zero_add 1)).mapExactFunctor G) (zero_add 1) =
      (mk₀ (u ≫ G.map a)).comp (hS.map_of_exact G).extClass (zero_add 1) := by
  rw [mapExactFunctor_comp, mapExactFunctor_mk₀, mapExactFunctor_extClass,
    ← comp_assoc_of_second_deg_zero, mk₀_comp_mk₀]

/-- A class `a ∘ δ_S` of `Ext¹(A, S.X₁)`, pushed forward along an exact functor `G` and pulled
back along `u : A' ⟶ G A`, vanishes exactly when `u ≫ G a` lifts along `G S.g`. -/
lemma mk₀_comp_mapExactFunctor_eq_zero_iff (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {S : ShortComplex C} (hS : S.ShortExact) {A : C} {A' : D}
    (a : A ⟶ S.X₃) (u : A' ⟶ G.obj A) :
    (mk₀ u).comp (((mk₀ a).comp hS.extClass (zero_add 1)).mapExactFunctor G) (zero_add 1) = 0 ↔
      ∃ c : A' ⟶ G.obj S.X₂, u ≫ G.map a = c ≫ G.map S.g := by
  have hGS := hS.map_of_exact G
  rw [mk₀_comp_mapExactFunctor_mk₀_comp_extClass]
  constructor
  · intro h
    obtain ⟨x₂, hx₂⟩ := covariant_sequence_exact₃ A' hGS (mk₀ (u ≫ G.map a)) (zero_add 1) h
    obtain ⟨c, rfl⟩ := (mk₀_bijective A' (G.obj S.X₂)).2 x₂
    refine ⟨c, (mk₀_bijective _ _).1 ?_⟩
    rw [← hx₂, mk₀_comp_mk₀]
    rfl
  · rintro ⟨c, hc⟩
    rw [hc, ← mk₀_comp_mk₀, comp_assoc_of_second_deg_zero]
    have : (mk₀ (S.map G).g).comp hGS.extClass (zero_add 1) = 0 := hGS.comp_extClass
    rw [show G.map S.g = (S.map G).g from rfl, this, comp_zero]

variable {E : Type u''} [Category.{v''} E] [Abelian E] [HasExt.{w''} E] [EnoughInjectives C]

/-- Let `G₁ : C ⥤ D`, `G₂ : D ⥤ E` and `G : C ⥤ E` be exact functors with `G ≅ G₁ ⋙ G₂`, and
let `x` be a class of `Ext¹(A, B)`. Pushing `x` forward along `G₁`, pulling it back along an
isomorphism `u₁ : A₁ ⟶ G₁ A`, pushing forward along `G₂` and pulling back along an isomorphism
`u₂ : A₂ ⟶ G₂ A₁` gives zero exactly when pushing `x` forward along `G` and pulling it back
along an isomorphism `u : A₂ ⟶ G A` gives zero. -/
lemma mk₀_comp_mapExactFunctor_comp_eq_zero_iff (G₁ : C ⥤ D) [G₁.Additive]
    [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁] (G₂ : D ⥤ E) [G₂.Additive]
    [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂] (G : C ⥤ E) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (τ : G ≅ G₁ ⋙ G₂) {A B : C}
    {A₁ : D} {A₂ : E} (u₁ : A₁ ⟶ G₁.obj A) (u₂ : A₂ ⟶ G₂.obj A₁) (u : A₂ ⟶ G.obj A)
    [IsIso u₁] [IsIso u₂] [IsIso u] (x : Ext A B 1) :
    (mk₀ u₂).comp (((mk₀ u₁).comp (x.mapExactFunctor G₁) (zero_add 1)).mapExactFunctor G₂)
        (zero_add 1) = 0 ↔
      (mk₀ u).comp (x.mapExactFunctor G) (zero_add 1) = 0 := by
  let ι := Injective.ι B
  let S := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel ι }
  obtain ⟨x₃, hx₃⟩ := covariant_sequence_exact₁ A hS x (eq_zero_of_injective _) (zero_add 1)
  obtain ⟨a, rfl⟩ := (mk₀_bijective A S.X₃).2 x₃
  subst hx₃
  rw [mk₀_comp_mapExactFunctor_mk₀_comp_extClass,
    mk₀_comp_mapExactFunctor_eq_zero_iff G₂ (hS.map_of_exact G₁),
    mk₀_comp_mapExactFunctor_eq_zero_iff G hS]
  have hτ {Z Z' : C} (f : Z ⟶ Z') :
      G₂.map (G₁.map f) = τ.inv.app Z ≫ G.map f ≫ τ.hom.app Z' := by
    simp
  change (∃ c, u₂ ≫ G₂.map (u₁ ≫ G₁.map a) = c ≫ G₂.map (G₁.map S.g)) ↔ _
  rw [Functor.map_comp, hτ a, hτ S.g]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨u ≫ τ.hom.app A ≫ inv (G₂.map u₁) ≫ inv u₂ ≫ c ≫ τ.inv.app S.X₂, ?_⟩
    have hc' := hc =≫ τ.inv.app S.X₃
    simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id] at hc'
    simp [← hc']
  · rintro ⟨c, hc⟩
    refine ⟨u₂ ≫ G₂.map u₁ ≫ τ.inv.app A ≫ inv u ≫ c ≫ τ.hom.app S.X₂, ?_⟩
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← reassoc_of% hc,
      IsIso.inv_hom_id_assoc]

omit [HasExt.{w'} D] [EnoughInjectives C] in
lemma mk₀_comp_eq_zero_iff_of_isIso {A A' B : C} (a : A' ⟶ A) [IsIso a] {n : ℕ}
    (y : Ext A B n) : (mk₀ a).comp y (zero_add n) = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, comp_zero]⟩
  have := congrArg (fun z ↦ (mk₀ (inv a)).comp z (zero_add n)) h
  simpa [← comp_assoc_of_second_deg_zero, mk₀_comp_mk₀] using this

omit [HasExt.{w'} D] [EnoughInjectives C] in
lemma comp_mk₀_eq_zero_iff_of_isIso {A B B' : C} (b : B ⟶ B') [IsIso b] {n : ℕ}
    (y : Ext A B n) : y.comp (mk₀ b) (add_zero n) = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_comp]⟩
  have := congrArg (fun z ↦ z.comp (mk₀ (inv b)) (add_zero n)) h
  simpa [comp_assoc_of_third_deg_zero, mk₀_comp_mk₀] using this

omit [HasExt.{w'} D] in
/-- Pushing a class forward along the identity functor does not change it. -/
lemma mapExactFunctor_id {A : C} (n : ℕ) :
    ∀ {B : C} (x : Ext A B n), x.mapExactFunctor (𝟭 C) = x := by
  induction n with
  | zero =>
    intro B x
    obtain ⟨a, rfl⟩ := (mk₀_bijective A B).2 x
    rw [mapExactFunctor_mk₀]
    rfl
  | succ n ih =>
    intro B x
    let ι := Injective.ι B
    let S := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel ι }
    obtain ⟨y, rfl⟩ := covariant_sequence_exact₁ A hS x (eq_zero_of_injective _) rfl
    rw [mapExactFunctor_comp, ih, mapExactFunctor_extClass]

end CategoryTheory.Abelian.Ext

namespace CategoryTheory.Abelian.Ext

open Limits

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- Precomposing with an isomorphism of degree `0` does not change whether a class vanishes. -/
lemma mk₀_comp_eq_zero_iff {A A' B : C} {n : ℕ} (u : A' ⟶ A) [IsIso u] (y : Ext A B n) :
    (mk₀ u).comp y (zero_add n) = 0 ↔ y = 0 := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ by rw [hy, comp_zero]⟩
  have := congrArg (fun z ↦ (mk₀ (inv u)).comp z (zero_add n)) hy
  simpa only [mk₀_comp_mk₀_assoc, IsIso.inv_hom_id, mk₀_id_comp, comp_zero] using this

/-- Postcomposing with an isomorphism of degree `0` does not change whether a class vanishes. -/
lemma comp_mk₀_eq_zero_iff {A B B' : C} {n : ℕ} (v : B ⟶ B') [IsIso v] (y : Ext A B n) :
    y.comp (mk₀ v) (add_zero n) = 0 ↔ y = 0 := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ by rw [hy, zero_comp]⟩
  have := congrArg (fun z ↦ z.comp (mk₀ (inv v)) (add_zero n)) hy
  simpa only [comp_assoc_of_third_deg_zero, mk₀_comp_mk₀, IsIso.hom_inv_id, comp_mk₀_id,
    zero_comp] using this

end

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {E : Type u''} [Category.{v''} E] [Abelian E]
  [HasExt.{w} C] [HasExt.{w'} D] [HasExt.{w''} E] [EnoughInjectives C]

/-- Pushing an `Ext`-class forward along `G₁` and then along `G₂` is pushing it forward along
a functor `G ≅ G₁ ⋙ G₂`, conjugated by the components of the isomorphism. -/
lemma mapExactFunctor_mapExactFunctor_of_iso (G₁ : C ⥤ D) [G₁.Additive]
    [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁] (G₂ : D ⥤ E) [G₂.Additive]
    [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂] (G : C ⥤ E) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (τ : G ≅ G₁ ⋙ G₂) {A B : C} {n : ℕ}
    (x : Ext A B n) :
    (x.mapExactFunctor G₁).mapExactFunctor G₂ =
      (mk₀ (τ.inv.app A)).comp ((x.mapExactFunctor G).comp (mk₀ (τ.hom.app B)) (add_zero n))
        (zero_add n) := by
  induction n generalizing B with
  | zero =>
    obtain ⟨f, rfl⟩ := (mk₀_bijective A B).2 x
    rw [mapExactFunctor_mk₀, mapExactFunctor_mk₀, mapExactFunctor_mk₀, mk₀_comp_mk₀,
      mk₀_comp_mk₀]
    congr 1
    simp
  | succ n ih =>
    let ι := Injective.ι B
    let S := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel ι }
    obtain ⟨y, rfl⟩ := covariant_sequence_exact₁ A hS x (eq_zero_of_injective _) rfl
    have h₁ := hS.map_of_exact G₁
    have h₁₂ := h₁.map_of_exact G₂
    have h := hS.map_of_exact G
    let φ : S.map G ⟶ (S.map G₁).map G₂ :=
      { τ₁ := τ.hom.app S.X₁
        τ₂ := τ.hom.app S.X₂
        τ₃ := τ.hom.app S.X₃
        comm₁₂ := (τ.hom.naturality S.f).symm
        comm₂₃ := (τ.hom.naturality S.g).symm }
    have hφ : h.extClass.comp (mk₀ (τ.hom.app B)) (add_zero 1) =
        (mk₀ (τ.hom.app S.X₃)).comp h₁₂.extClass (zero_add 1) :=
      h.extClass_naturality h₁₂ φ
    have e₁ : ((y.comp hS.extClass rfl).mapExactFunctor G₁).mapExactFunctor G₂ =
        ((y.mapExactFunctor G₁).mapExactFunctor G₂).comp h₁₂.extClass rfl := by
      rw [mapExactFunctor_comp, mapExactFunctor_extClass, mapExactFunctor_comp,
        mapExactFunctor_extClass]
    have e₂ : (y.comp hS.extClass rfl).mapExactFunctor G =
        (y.mapExactFunctor G).comp h.extClass rfl := by
      rw [mapExactFunctor_comp, mapExactFunctor_extClass]
    rw [e₁, e₂, ih y, comp_assoc_of_third_deg_zero (y.mapExactFunctor G) h.extClass, hφ,
      comp_assoc _ _ _ (zero_add n) rfl (by omega), comp_assoc_of_second_deg_zero]

end CategoryTheory.Abelian.Ext

namespace CategoryTheory.Abelian.Ext

open Limits Opposite

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]

section Tower

variable [extA : HasExt.{w} (ℕᵒᵖ ⥤ A)] [extB : HasExt.{w'} (ℕᵒᵖ ⥤ B)] [HasExt.{w} A] [HasExt.{w'} B]
  [HasDerivedCategory.{w} (ℕᵒᵖ ⥤ A)] [HasDerivedCategory.{w'} (ℕᵒᵖ ⥤ B)]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits ((Functor.whiskeringRight ℕᵒᵖ A B).obj F)]
  [PreservesFiniteColimits ((Functor.whiskeringRight ℕᵒᵖ A B).obj F)]

omit [HasExt.{w} A] [HasExt.{w'} B] [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
/-- A derived equation between degree-two classes of towers, related by termwise maps after the
termwise functor `F`, is an equation of `Ext` classes of towers. -/
lemma mapExactFunctor_comp_mk₀_of_tower {S H : ℕᵒᵖ ⥤ A} {S' H' : ℕᵒᵖ ⥤ B}
    (c : Ext S H 2) (c' : Ext S' H' 2)
    (σ : ((Functor.whiskeringRight ℕᵒᵖ A B).obj F).obj S ⟶ S')
    (ρ : ((Functor.whiskeringRight ℕᵒᵖ A B).obj F).obj H ⟶ H')
    (h : ((Functor.whiskeringRight ℕᵒᵖ A B).obj F).mapDerivedCategory.map c.hom ≫
        (((Functor.whiskeringRight ℕᵒᵖ A B).obj F).mapDerivedCategory.commShiftIso
          (2 : ℤ)).hom.app ((DerivedCategory.singleFunctor _ 0).obj H) ≫
        ((((Functor.whiskeringRight ℕᵒᵖ A B).obj F).mapDerivedCategorySingleFunctor
          0).hom.app H ≫ (DerivedCategory.singleFunctor _ 0).map ρ)⟦(2 : ℤ)⟧' =
      ((((Functor.whiskeringRight ℕᵒᵖ A B).obj F).mapDerivedCategorySingleFunctor 0).hom.app S ≫
        (DerivedCategory.singleFunctor _ 0).map σ) ≫ c'.hom) :
    (c.mapExactFunctor ((Functor.whiskeringRight ℕᵒᵖ A B).obj F)).comp (mk₀ ρ) (add_zero 2) =
      (mk₀ σ).comp c' (zero_add 2) := by
  ext
  rw [comp_hom, comp_hom, mk₀_hom, mk₀_hom, ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp,
    mapExactFunctor_hom, ← cancel_epi ((((Functor.whiskeringRight ℕᵒᵖ A B).obj
      F).mapDerivedCategorySingleFunctor 0).hom.app S), ← Category.assoc _ _ c'.hom, ← h]
  simp [ShiftedHom.map, Functor.map_comp]

/-- A derived equation between degree-two classes of towers, related by termwise maps after the
termwise functor `F`, gives on every level `n` the equation `F(c(n)) ∘ ρ(n) = σ(n) ∘ c'(n)`. -/
lemma mapExactFunctor_evaluation_comp_mk₀_of_tower {S H : ℕᵒᵖ ⥤ A} {S' H' : ℕᵒᵖ ⥤ B}
    (c : Ext S H 2) (c' : Ext S' H' 2)
    (σ : ((Functor.whiskeringRight ℕᵒᵖ A B).obj F).obj S ⟶ S')
    (ρ : ((Functor.whiskeringRight ℕᵒᵖ A B).obj F).obj H ⟶ H')
    (h : ((Functor.whiskeringRight ℕᵒᵖ A B).obj F).mapDerivedCategory.map c.hom ≫
        (((Functor.whiskeringRight ℕᵒᵖ A B).obj F).mapDerivedCategory.commShiftIso
          (2 : ℤ)).hom.app ((DerivedCategory.singleFunctor _ 0).obj H) ≫
        ((((Functor.whiskeringRight ℕᵒᵖ A B).obj F).mapDerivedCategorySingleFunctor
          0).hom.app H ≫ (DerivedCategory.singleFunctor _ 0).map ρ)⟦(2 : ℤ)⟧' =
      ((((Functor.whiskeringRight ℕᵒᵖ A B).obj F).mapDerivedCategorySingleFunctor 0).hom.app S ≫
        (DerivedCategory.singleFunctor _ 0).map σ) ≫ c'.hom) (n : ℕ) :
    ((c.mapExactFunctor ((evaluation ℕᵒᵖ A).obj (op n))).mapExactFunctor F).comp
        (mk₀ (ρ.app (op n))) (add_zero 2) =
      (mk₀ (σ.app (op n))).comp (c'.mapExactFunctor ((evaluation ℕᵒᵖ B).obj (op n)))
        (zero_add 2) := by
  have h₁ := congrArg (mapExactFunctor ((evaluation ℕᵒᵖ B).obj (op n)))
    (mapExactFunctor_comp_mk₀_of_tower F c c' σ ρ h)
  rw [mapExactFunctor_comp, mapExactFunctor_comp, mapExactFunctor_mk₀,
    mapExactFunctor_mk₀, ← comp_mapExactFunctor] at h₁
  have h₂ := mapExactFunctor_comp_mk₀_natTransApp c
    (F := (Functor.whiskeringRight ℕᵒᵖ A B).obj F ⋙ (evaluation ℕᵒᵖ B).obj (op n))
    (G := (evaluation ℕᵒᵖ A).obj (op n) ⋙ F) (𝟙 _)
  rw [NatTrans.id_app, NatTrans.id_app, comp_mk₀_id, mk₀_id_comp,
    comp_mapExactFunctor c ((evaluation ℕᵒᵖ A).obj (op n)) F] at h₂
  rw [h₂] at h₁
  exact h₁

end Tower

section Level

variable [HasExt.{w} A] [HasExt.{w'} B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Let `c`, `c'` be identified with classes `κ`, `κ'` through `s, t` and `s', t'`, and let
`F(c) ∘ ρ = σ ∘ c'`. If `κ` is natural under `F` for an invertible source comparison `e` and a
target comparison `μ`, if `σ` is `e` in the identifications, and if postcomposition with `κ'`
detects endomorphisms, then `ρ` is `μ` in the identifications. -/
lemma eq_of_comp_mk₀_of_natural {E H P Q : A} {E' H' P' Q' : B}
    (c : Ext E H 2) (c' : Ext E' H' 2) (κ : Ext P Q 2) (κ' : Ext P' Q' 2)
    (s : E ≅ P) (t : H ≅ Q) (s' : E' ≅ P') (t' : H' ≅ Q')
    (hc : (mk₀ s.inv).comp (c.comp (mk₀ t.hom) (add_zero 2)) (zero_add 2) = κ)
    (hc' : (mk₀ s'.inv).comp (c'.comp (mk₀ t'.hom) (add_zero 2)) (zero_add 2) = κ')
    (σ : F.obj E ⟶ E') (ρ : F.obj H ⟶ H')
    (h : (c.mapExactFunctor F).comp (mk₀ ρ) (add_zero 2) = (mk₀ σ).comp c' (zero_add 2))
    (e : F.obj P ⟶ P') [IsIso e] (μ : F.obj Q ≅ Q')
    (hσ : F.map s.inv ≫ σ ≫ s'.hom = e)
    (hκ : (mk₀ e).comp κ' (zero_add 2) = (κ.mapExactFunctor F).comp (mk₀ μ.hom) (add_zero 2))
    (hdet : Function.Injective (fun f : Q' ⟶ Q' ↦ κ'.comp (mk₀ f) (add_zero 2))) :
    ρ = F.map t.hom ≫ μ.hom ≫ t'.inv := by
  have hc₀' : c'.comp (mk₀ t'.hom) (add_zero 2) = (mk₀ s'.hom).comp κ' (zero_add 2) := by
    rw [← hc', mk₀_comp_mk₀_assoc, Iso.hom_inv_id, mk₀_id_comp]
  have key : (κ.mapExactFunctor F).comp (mk₀ (F.map t.inv ≫ ρ ≫ t'.hom)) (add_zero 2) =
      (mk₀ e).comp κ' (zero_add 2) := by
    rw [← hc, ← hσ, mapExactFunctor_comp, mapExactFunctor_comp, mapExactFunctor_mk₀,
      mapExactFunctor_mk₀, comp_assoc_of_third_deg_zero, comp_assoc_of_third_deg_zero,
      mk₀_comp_mk₀, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp,
      ← mk₀_comp_mk₀ ρ t'.hom, ← comp_assoc_of_third_deg_zero (c.mapExactFunctor F), h,
      comp_assoc_of_third_deg_zero, hc₀',
      mk₀_comp_mk₀_assoc, mk₀_comp_mk₀_assoc, Category.assoc]
  have hid : μ.inv ≫ F.map t.inv ≫ ρ ≫ t'.hom = 𝟙 _ := by
    apply hdet
    have h₁ := congrArg (fun z ↦ (mk₀ (inv e)).comp z (zero_add 2))
      (congrArg (fun z ↦ z.comp (mk₀ (μ.inv ≫ F.map t.inv ≫ ρ ≫ t'.hom)) (add_zero 2)) hκ)
    rw [comp_assoc_of_third_deg_zero, mk₀_comp_mk₀_assoc, IsIso.inv_hom_id, mk₀_id_comp,
      comp_assoc_of_third_deg_zero, mk₀_comp_mk₀, Iso.hom_inv_id_assoc, key,
      mk₀_comp_mk₀_assoc, IsIso.inv_hom_id, mk₀_id_comp] at h₁
    exact h₁.trans (comp_mk₀_id κ').symm
  rw [Iso.inv_comp_eq, Category.comp_id] at hid
  rw [← Category.assoc, Iso.eq_comp_inv, ← hid, ← Category.assoc (F.map t.hom), ← F.map_comp,
    Iso.hom_inv_id, F.map_id, Category.id_comp]

/-- Let `c`, `c'` be identified with classes `κ`, `κ'` in some normalized identifications, and
let `F(c) ∘ ρ = σ ∘ c'`. If `κ` is natural under `F` for an invertible source comparison `e` and
a target comparison `μ`, if `σ` is `e` in all normalized identifications, and if postcomposition
with `κ'` detects endomorphisms, then `ρ` satisfies every predicate `R` satisfied by the
conjugates of `μ` by normalized identifications of the targets. -/
lemma of_comp_mk₀_of_natural {E H P Q : A} {E' H' P' Q' : B}
    (c : Ext E H 2) (c' : Ext E' H' 2) (κ : Ext P Q 2) (κ' : Ext P' Q' 2)
    (sourceNorm : (E ≅ P) → Prop) (targetNorm : (H ≅ Q) → Prop)
    (sourceNorm' : (E' ≅ P') → Prop) (targetNorm' : (H' ≅ Q') → Prop)
    (hc : ∃ (s : E ≅ P) (t : H ≅ Q), sourceNorm s ∧ targetNorm t ∧
      (mk₀ s.inv).comp (c.comp (mk₀ t.hom) (add_zero 2)) (zero_add 2) = κ)
    (hc' : ∃ (s' : E' ≅ P') (t' : H' ≅ Q'), sourceNorm' s' ∧ targetNorm' t' ∧
      (mk₀ s'.inv).comp (c'.comp (mk₀ t'.hom) (add_zero 2)) (zero_add 2) = κ')
    (σ : F.obj E ⟶ E') (ρ : F.obj H ⟶ H')
    (h : (c.mapExactFunctor F).comp (mk₀ ρ) (add_zero 2) = (mk₀ σ).comp c' (zero_add 2))
    (e : F.obj P ⟶ P') [he : IsIso e] (μ : F.obj Q ≅ Q')
    (hσ : ∀ (s : E ≅ P) (s' : E' ≅ P'), sourceNorm s → sourceNorm' s' →
      F.map s.inv ≫ σ ≫ s'.hom = e)
    (hκ : (mk₀ e).comp κ' (zero_add 2) = (κ.mapExactFunctor F).comp (mk₀ μ.hom) (add_zero 2))
    (hdet : Function.Injective (fun f : Q' ⟶ Q' ↦ κ'.comp (mk₀ f) (add_zero 2)))
    (R : (F.obj H ⟶ H') → Prop)
    (hR : ∀ (t : H ≅ Q) (t' : H' ≅ Q'), targetNorm t → targetNorm' t' →
      R (F.map t.hom ≫ μ.hom ≫ t'.inv)) :
    R ρ := by
  obtain ⟨s, t, hs, ht, hct⟩ := hc
  obtain ⟨s', t', hs', ht', hct'⟩ := hc'
  rw [eq_of_comp_mk₀_of_natural F c c' κ κ' s t s' t' hct hct' σ ρ h e μ (hσ s s' hs hs') hκ
    hdet]
  exact hR t t' ht ht'

end Level

section Square

variable {C D E : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
  [Category E] [Abelian E] [HasExt.{w} A] [HasExt.{w} B] [HasExt.{w} C] [HasExt.{w} D]

/-- Let `s : V ⋙ U ≅ H ⋙ W` be an isomorphism of composites of exact functors. If a degree-two
class `κ'` is the image `H(κ)` of a class `κ` through comparisons `e` and `t`, then `W(κ')` is
`U(V(κ))` through the comparisons `s ≫ W(e)` and `s ≫ W(t)`. -/
lemma mk₀_comp_mapExactFunctor_of_square (V : A ⥤ C) (U : C ⥤ D) (H : A ⥤ B) (W : B ⥤ D)
    [V.Additive] [U.Additive] [H.Additive] [W.Additive]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    (s : V ⋙ U ≅ H ⋙ W) {X Y : A} {X' Y' : B} (e : H.obj X ⟶ X') (t : H.obj Y ⟶ Y')
    (κ : Ext X Y 2) (κ' : Ext X' Y' 2)
    (hκ : (mk₀ e).comp κ' (zero_add 2) = (κ.mapExactFunctor H).comp (mk₀ t) (add_zero 2)) :
    (mk₀ (s.hom.app X ≫ W.map e)).comp (κ'.mapExactFunctor W) (zero_add 2) =
      ((κ.mapExactFunctor V).mapExactFunctor U).comp (mk₀ (s.hom.app Y ≫ W.map t))
        (add_zero 2) := by
  have h₁ := congrArg (mapExactFunctor W) hκ
  rw [mapExactFunctor_comp, mapExactFunctor_comp, mapExactFunctor_mk₀,
    mapExactFunctor_mk₀] at h₁
  have h₂ := mapExactFunctor_comp_mk₀_natTransApp κ s.hom
  rw [comp_mapExactFunctor, comp_mapExactFunctor] at h₂
  rw [← mk₀_comp_mk₀_assoc, h₁, ← mk₀_comp_mk₀, ← comp_assoc_of_third_deg_zero, ← h₂,
    comp_assoc_of_third_deg_zero]

end Square

end CategoryTheory.Abelian.Ext
