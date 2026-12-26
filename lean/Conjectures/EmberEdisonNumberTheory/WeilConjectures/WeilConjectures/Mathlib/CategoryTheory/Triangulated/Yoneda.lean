/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Representing pairs and distinguished triangles

For a functor `F : C ⥤ D`, an object `H : C` and a morphism `ε : F.obj H ⟶ K`, consider the
maps `β ↦ F.map β ≫ ε` from `X ⟶ H` to `F.obj X ⟶ K`. We show that the objects `X` on which
they are bijective are closed under binary biproducts when `F` is additive,
and, when `F` is triangulated, under the third vertex of a distinguished triangle whose first two
vertices and their shifts have this property (a five lemma, where injectivity on the first vertex
and surjectivity on the shift of the second suffice).

## Main statements

* `CategoryTheory.Functor.bijective_map_comp_of_distTriang`: the five lemma for these maps.
* `CategoryTheory.Functor.exists_iso_map_comp_eq`: uniqueness of representing pairs.
* `CategoryTheory.Pretriangulated.Triangle.isIso_inl_comp_mor₂`: in a distinguished triangle
  `A ⟶ B₁ ⊞ B₂ ⟶ C ⟶` whose component `A ⟶ B₂` is an isomorphism, `B₁ ⟶ C` is an isomorphism.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

namespace CategoryTheory

open Limits Pretriangulated

namespace Pretriangulated.Triangle

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C] {T : Triangle C}

/-- Let `T` be a distinguished triangle whose second object is identified with `B₁ ⊞ B₂`. If the
component `T.obj₁ ⟶ B₂` of `T.mor₁` is an isomorphism, then the composite `B₁ ⟶ T.obj₃` of the
inclusion and `T.mor₂` is an isomorphism. -/
lemma isIso_inl_comp_mor₂ (hT : T ∈ distTriang C) {B₁ B₂ : C} [HasBinaryBiproduct B₁ B₂]
    (e : T.obj₂ ≅ B₁ ⊞ B₂)
    [IsIso (T.mor₁ ≫ e.hom ≫ biprod.snd)] : IsIso (biprod.inl ≫ e.inv ≫ T.mor₂) := by
  set u := T.mor₁ ≫ e.hom ≫ biprod.snd with hu
  have hinr : (biprod.inr : B₂ ⟶ B₁ ⊞ B₂) ≫ e.inv ≫ T.mor₂ =
      -(inv u ≫ T.mor₁ ≫ e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv ≫ T.mor₂) := by
    have hdec : (biprod.inr : B₂ ⟶ B₁ ⊞ B₂) = inv u ≫ T.mor₁ ≫ e.hom -
        inv u ≫ T.mor₁ ≫ e.hom ≫ biprod.fst ≫ biprod.inl := by
      apply biprod.hom_ext
      · simp
      · simp [hu]
    rw [hdec]
    simp [comp_distTriang_mor_zero₁₂ _ hT]
  refine isIso_of_yoneda_map_bijective _ fun Y ↦ ⟨fun a a' h ↦ ?_, fun v ↦ ?_⟩
  · rw [← sub_eq_zero]
    replace h : (a - a') ≫ biprod.inl ≫ e.inv ≫ T.mor₂ = 0 := by
      rw [Preadditive.sub_comp]; exact sub_eq_zero.2 h
    obtain ⟨w, hw⟩ := coyoneda_exact₂ T hT ((a - a') ≫ biprod.inl ≫ e.inv)
      (by simpa only [Category.assoc] using h)
    have hw0 : w = 0 := by
      rw [← cancel_mono u, zero_comp]
      simpa [u] using congrArg (· ≫ e.hom ≫ biprod.snd) hw.symm
    simpa [hw0] using congrArg (· ≫ e.hom ≫ biprod.fst) hw
  · have hmono : Mono (T.mor₁⟦(1 : ℤ)⟧') := by
      have : IsIso (u⟦(1 : ℤ)⟧') := inferInstance
      have : Mono (T.mor₁⟦(1 : ℤ)⟧' ≫ (e.hom ≫ biprod.snd)⟦(1 : ℤ)⟧') := by
        rw [← Functor.map_comp]; infer_instance
      exact mono_of_mono _ ((e.hom ≫ biprod.snd)⟦(1 : ℤ)⟧')
    have hv : v ≫ T.mor₃ = 0 := by
      rw [← cancel_mono (T.mor₁⟦(1 : ℤ)⟧'), Category.assoc, comp_distTriang_mor_zero₃₁ _ hT,
        comp_zero, zero_comp]
    obtain ⟨b, rfl⟩ := coyoneda_exact₃ T hT v hv
    refine ⟨b ≫ e.hom ≫ biprod.fst - b ≫ e.hom ≫ biprod.snd ≫ inv u ≫ T.mor₁ ≫ e.hom ≫
      biprod.fst, ?_⟩
    change (_ - _) ≫ _ = _
    have ht : b ≫ T.mor₂ = b ≫ e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
        e.inv ≫ T.mor₂ := by simp
    rw [ht, Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.assoc, hinr]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_neg,
      Preadditive.neg_comp, Category.assoc, sub_eq_add_neg]

end Pretriangulated.Triangle

namespace Functor

/-- If `β ↦ F(β) ≫ ε` is bijective on morphisms from `X` and from `Y` to `H`, then it is
bijective on morphisms from `X ⊞ Y` to `H`. -/
theorem bijective_map_comp_biprod {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] (F : C ⥤ D) [F.Additive] {H : C} {K : D} (ε : F.obj H ⟶ K) {X Y : C}
    [HasBinaryBiproduct X Y]
    (hX : Function.Bijective fun β : X ⟶ H ↦ F.map β ≫ ε)
    (hY : Function.Bijective fun β : Y ⟶ H ↦ F.map β ≫ ε) :
    Function.Bijective fun β : X ⊞ Y ⟶ H ↦ F.map β ≫ ε := by
  have htotal : F.map (biprod.fst : X ⊞ Y ⟶ X) ≫ F.map biprod.inl +
      F.map (biprod.snd : X ⊞ Y ⟶ Y) ≫ F.map biprod.inr = 𝟙 _ := by
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  refine ⟨fun β₁ β₂ hβ ↦ ?_, fun φ ↦ ?_⟩
  · replace hβ : F.map β₁ ≫ ε = F.map β₂ ≫ ε := hβ
    apply biprod.hom_ext'
    · refine hX.1 ?_
      change F.map (biprod.inl ≫ β₁) ≫ ε = F.map (biprod.inl ≫ β₂) ≫ ε
      rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, hβ]
    · refine hY.1 ?_
      change F.map (biprod.inr ≫ β₁) ≫ ε = F.map (biprod.inr ≫ β₂) ≫ ε
      rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, hβ]
  · obtain ⟨a, ha⟩ := hX.2 (F.map biprod.inl ≫ φ)
    obtain ⟨c, hc⟩ := hY.2 (F.map biprod.inr ≫ φ)
    replace ha : F.map a ≫ ε = F.map biprod.inl ≫ φ := ha
    replace hc : F.map c ≫ ε = F.map biprod.inr ≫ φ := hc
    refine ⟨biprod.desc a c, ?_⟩
    change F.map (biprod.desc a c) ≫ ε = φ
    conv_rhs => rw [← Category.id_comp φ, ← htotal]
    conv_lhs => rw [← Category.id_comp (F.map (biprod.desc a c) ≫ ε), ← htotal]
    simp only [Preadditive.add_comp, Category.assoc, ← F.map_comp_assoc, biprod.inl_desc,
      biprod.inr_desc, ha, hc]

/-- **Uniqueness of representing pairs.** If `β ↦ F(β) ≫ ε'` is surjective on morphisms
`H ⟶ H'`, `β ↦ F(β) ≫ ε` is surjective on morphisms `H' ⟶ H`, and both maps are injective on
endomorphisms, then there is an isomorphism `σ : H ≅ H'` with `F(σ) ≫ ε' = ε`. -/
theorem exists_iso_map_comp_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {H H' : C} {K : D} (ε : F.obj H ⟶ K) (ε' : F.obj H' ⟶ K)
    (h : Function.Surjective fun β : H ⟶ H' ↦ F.map β ≫ ε')
    (h' : Function.Surjective fun β : H' ⟶ H ↦ F.map β ≫ ε)
    (hH : Function.Injective fun β : H ⟶ H ↦ F.map β ≫ ε)
    (hH' : Function.Injective fun β : H' ⟶ H' ↦ F.map β ≫ ε') :
    ∃ σ : H ≅ H', F.map σ.hom ≫ ε' = ε := by
  obtain ⟨a, ha⟩ := h ε
  obtain ⟨b, hb⟩ := h' ε'
  replace ha : F.map a ≫ ε' = ε := ha
  replace hb : F.map b ≫ ε = ε' := hb
  refine ⟨⟨a, b, hH ?_, hH' ?_⟩, ha⟩
  · change F.map (a ≫ b) ≫ ε = F.map (𝟙 H) ≫ ε
    rw [F.map_comp, Category.assoc, hb, ha, F.map_id, Category.id_comp]
  · change F.map (b ≫ a) ≫ ε' = F.map (𝟙 H') ≫ ε'
    rw [F.map_comp, Category.assoc, ha, hb, F.map_id, Category.id_comp]

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- **Five lemma for representing pairs.** Let `F` be a triangulated functor, `ε : F H ⟶ K` and
`T` a distinguished triangle. If `β ↦ F(β) ≫ ε` is injective on morphisms from `T.obj₁`,
bijective on morphisms from `T.obj₂` and `T.obj₁⟦1⟧` and surjective on morphisms from
`T.obj₂⟦1⟧` to `H`, then it is bijective on morphisms from `T.obj₃` to `H`. -/
theorem bijective_map_comp_of_distTriang (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {H : C} {K : D} (ε : F.obj H ⟶ K) (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : Function.Injective fun β : T.obj₁ ⟶ H ↦ F.map β ≫ ε)
    (h₂ : Function.Bijective fun β : T.obj₂ ⟶ H ↦ F.map β ≫ ε)
    (h₁' : Function.Bijective fun β : T.obj₁⟦(1 : ℤ)⟧ ⟶ H ↦ F.map β ≫ ε)
    (h₂' : Function.Surjective fun β : T.obj₂⟦(1 : ℤ)⟧ ⟶ H ↦ F.map β ≫ ε) :
    Function.Bijective fun β : T.obj₃ ⟶ H ↦ F.map β ≫ ε := by
  have hF : Triangle.mk (F.map T.mor₁) (F.map T.mor₂)
      (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁) ∈ distTriang D :=
    F.map_distinguished _ hT
  refine ⟨fun g₁ g₂ hg ↦ ?_, fun y ↦ ?_⟩
  · rw [← sub_eq_zero]
    have h0 : F.map (g₁ - g₂) ≫ ε = 0 := by
      rw [Functor.map_sub, Preadditive.sub_comp, sub_eq_zero]
      exact hg
    generalize g₁ - g₂ = g at h0 ⊢
    obtain ⟨g', rfl⟩ := Triangle.yoneda_exact₃ _ hT g (h₂.1 (by simp [h0]))
    have hF' : Triangle.mk (F.map T.mor₂)
        (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁)
        (-(F.map T.mor₁)⟦(1 : ℤ)⟧') ∈ distTriang D :=
      rot_of_distTriang _ hF
    obtain ⟨k₀, hk₀⟩ := Triangle.yoneda_exact₃ _ hF'
      ((F.commShiftIso (1 : ℤ)).inv.app T.obj₁ ≫ F.map g' ≫ ε) (by simpa using h0)
    obtain ⟨k, hk⟩ := h₂' ((F.commShiftIso (1 : ℤ)).hom.app T.obj₂ ≫ k₀)
    obtain rfl : g' = -(T.mor₁⟦(1 : ℤ)⟧' ≫ k) := h₁'.1 (by
      dsimp only at hk ⊢
      rw [← Iso.hom_inv_id_app_assoc (F.commShiftIso (1 : ℤ)) T.obj₁ (F.map g' ≫ ε), hk₀,
        Functor.map_neg, Preadditive.neg_comp, Functor.map_comp, Category.assoc, hk,
        F.commShiftIso_hom_naturality_assoc]
      simp)
    rw [Preadditive.comp_neg, ← Category.assoc, comp_distTriang_mor_zero₃₁ _ hT, zero_comp,
      neg_zero]
  · obtain ⟨x, hx⟩ := h₂.2 (F.map T.mor₂ ≫ y)
    dsimp only at hx
    obtain ⟨z, rfl⟩ := Triangle.yoneda_exact₂ _ hT x (h₁ (by
      dsimp only
      rw [Functor.map_comp, Category.assoc, hx, ← Functor.map_comp_assoc,
        comp_distTriang_mor_zero₁₂ _ hT]
      simp))
    obtain ⟨w, hw⟩ := Triangle.yoneda_exact₃ _ hF (y - F.map z ≫ ε) (by
      rw [Functor.map_comp, Category.assoc] at hx
      simp [Preadditive.comp_sub, ← hx])
    obtain ⟨k, hk⟩ := h₁'.2 ((F.commShiftIso (1 : ℤ)).hom.app T.obj₁ ≫ w)
    rw [sub_eq_iff_eq_add'] at hw
    refine ⟨z + T.mor₃ ≫ k, ?_⟩
    dsimp only at hk ⊢
    rw [Functor.map_add, Preadditive.add_comp, Functor.map_comp, Category.assoc, hk, hw]
    simp

/-- Let `F` be a triangulated functor and `A ⟶ B₁ ⊞ B₂ ⟶ X ⟶` a distinguished triangle. If `F`
sends the component `A ⟶ B₂` to an isomorphism, it sends the composite `B₁ ⟶ X` to an
isomorphism. -/
theorem isIso_map_inl_comp_of_distTriang {C D : Type*}
    [Category* C] [Category* D] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Additive] {A B₁ B₂ X : C}
    (u : A ⟶ B₁ ⊞ B₂)
    (v : B₁ ⊞ B₂ ⟶ X) (w : X ⟶ A⟦(1 : ℤ)⟧) (hT : Triangle.mk u v w ∈ distTriang C)
    (h : IsIso (F.map (u ≫ biprod.snd))) : IsIso (F.map (biprod.inl ≫ v)) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  have : IsIso ((F.mapTriangle.obj (Triangle.mk u v w)).mor₁ ≫ (F.mapBiprod B₁ B₂).hom ≫
      biprod.snd) := by
    rw [Functor.mapBiprod_hom, biprod.lift_snd]
    simpa using h
  have h' := Triangle.isIso_inl_comp_mor₂ (F.map_distinguished _ hT) (F.mapBiprod B₁ B₂)
  rw [Functor.mapBiprod_inv, biprod.inl_desc_assoc] at h'
  simpa using h'

/-- Let `F` be a triangulated functor and `A ⟶ B₁ ⊞ B₂ ⟶ X ⟶` a distinguished triangle. If `F`
sends the component `A ⟶ B₁` to an isomorphism, it sends the composite `B₂ ⟶ X` to an
isomorphism. -/
theorem isIso_map_inr_comp_of_distTriang {C D : Type*}
    [Category* C] [Category* D] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Additive] {A B₁ B₂ X : C}
    (u : A ⟶ B₁ ⊞ B₂)
    (v : B₁ ⊞ B₂ ⟶ X) (w : X ⟶ A⟦(1 : ℤ)⟧) (hT : Triangle.mk u v w ∈ distTriang C)
    (h : IsIso (F.map (u ≫ biprod.fst))) : IsIso (F.map (biprod.inr ≫ v)) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  have : IsIso ((F.mapTriangle.obj (Triangle.mk u v w)).mor₁ ≫
      (F.mapBiprod B₁ B₂ ≪≫ biprod.braiding _ _).hom ≫ biprod.snd) := by
    rw [Iso.trans_hom, Category.assoc, biprod.braiding, biprod.lift_snd, Functor.mapBiprod_hom,
      biprod.lift_fst]
    simpa using h
  have h' := Triangle.isIso_inl_comp_mor₂ (F.map_distinguished _ hT)
    (F.mapBiprod B₁ B₂ ≪≫ biprod.braiding _ _)
  rw [Iso.trans_inv, Category.assoc, biprod.braiding, Functor.mapBiprod_inv] at h'
  simpa using h'


end Functor

end CategoryTheory
