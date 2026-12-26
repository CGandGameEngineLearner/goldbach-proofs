/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Level transformations read through a left adjoint of evaluation

Let `ev : T ⥤ C` and `ev' : T' ⥤ C'` be "evaluations", and let `κ : S₁ ⟶ S₂` be a natural
transformation of functors `T ⥤ T'` which, along `ev` and `ev'`, become functors
`s₁, s₂ : C ⥤ C'`. If `ev` has a left adjoint with invertible unit, then `κ` induces a natural
transformation `κ₀ : s₁ ⟶ s₂` whose components at every `ev N` are the evaluations of `κ_N`.

Dually to `CategoryTheory.ObjectProperty.exists_iso_counit_eq_of_bijective_leftAdjoint`, a
natural transformation `u : 𝟭 ⟶ H` which, after an isomorphism `F_d ⋙ G_d ≅ H` on a full
subcategory, consists of universal arrows for `F_d`, is the unit of a given adjunction
`F_d ⊣ G_d` between full subcategories, up to an automorphism of `F_d`.

## Main statements

* `CategoryTheory.Adjunction.exists_natTrans_comp_app_eq_of_isIso_unit`.
* `CategoryTheory.ObjectProperty.exists_iso_unit_eq_of_bijective`.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory

namespace Adjunction

variable {T : Type u₁} [Category.{v₁} T] {T' : Type u₂} [Category.{v₂} T']
  {C : Type u₃} [Category.{v₃} C] {C' : Type u₄} [Category.{v₄} C']

/-- Let `κ : S₁ ⟶ S₂` be a natural transformation of functors `T ⥤ T'`, with comparisons
`a : S₁ ⋙ ev' ≅ ev ⋙ s₁` and `b : S₂ ⋙ ev' ≅ ev ⋙ s₂`. If `ev` has a left adjoint `L` with
invertible unit, there is a natural transformation `κ₀ : s₁ ⟶ s₂` such that
`ev' κ_N ≫ b_N = a_N ≫ κ₀_{ev N}` for every `N`. -/
theorem exists_natTrans_comp_app_eq_of_isIso_unit {S₁ S₂ : T ⥤ T'} (κ : S₁ ⟶ S₂)
    {ev : T ⥤ C} {ev' : T' ⥤ C'} {s₁ s₂ : C ⥤ C'} (a : S₁ ⋙ ev' ≅ ev ⋙ s₁)
    (b : S₂ ⋙ ev' ≅ ev ⋙ s₂) {L : C ⥤ T} (adj : L ⊣ ev) [IsIso adj.unit] :
    ∃ κ₀ : s₁ ⟶ s₂, ∀ N : T,
      ev'.map (κ.app N) ≫ b.hom.app N = a.hom.app N ≫ κ₀.app (ev.obj N) := by
  let e := asIso adj.unit
  let κ₀ : s₁ ⟶ s₂ :=
    (Functor.leftUnitor s₁).inv ≫ (Functor.isoWhiskerRight e s₁).hom ≫
      (Functor.associator L ev s₁).hom ≫ Functor.whiskerLeft L a.inv ≫
      Functor.whiskerLeft L (Functor.whiskerRight κ ev') ≫ Functor.whiskerLeft L b.hom ≫
      (Functor.associator L ev s₂).inv ≫ (Functor.isoWhiskerRight e s₂).inv ≫
      (Functor.leftUnitor s₂).hom
  refine ⟨κ₀, fun N ↦ ?_⟩
  have ht := adj.right_triangle_components N
  have hinv : inv (adj.unit.app (ev.obj N)) = ev.map (adj.counit.app N) :=
    IsIso.inv_eq_of_hom_inv_id ht
  have na := a.hom.naturality (adj.counit.app N)
  have nb := b.hom.naturality (adj.counit.app N)
  have nκ := κ.naturality (adj.counit.app N)
  dsimp at na nb
  have nκ' : ev'.map (κ.app (L.obj (ev.obj N))) ≫ ev'.map (S₂.map (adj.counit.app N)) =
      ev'.map (S₁.map (adj.counit.app N)) ≫ ev'.map (κ.app N) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg ev'.map nκ.symm
  have na' : ev'.map (S₁.map (adj.counit.app N)) =
      a.hom.app (L.obj (ev.obj N)) ≫ s₁.map (ev.map (adj.counit.app N)) ≫ a.inv.app N := by
    simp [← reassoc_of% na]
  have hs : s₁.map (adj.unit.app (ev.obj N)) ≫ s₁.map (ev.map (adj.counit.app N)) = 𝟙 _ := by
    rw [← s₁.map_comp, ht]
    exact s₁.map_id _
  have hκ₀ : κ₀.app (ev.obj N) = s₁.map (adj.unit.app (ev.obj N)) ≫
      a.inv.app (L.obj (ev.obj N)) ≫ ev'.map (κ.app (L.obj (ev.obj N))) ≫
      b.hom.app (L.obj (ev.obj N)) ≫ s₂.map (ev.map (adj.counit.app N)) := by
    simp [κ₀, e, ← hinv]
  rw [hκ₀, ← nb, reassoc_of% nκ', na']
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, reassoc_of% hs, Iso.hom_inv_id_app_assoc]

end Adjunction

namespace ObjectProperty

variable {DP : Type u₁} [Category.{v₁} DP] {DS : Type u₂} [Category.{v₂} DS]

/-- Let `F_d ⊣ G_d` be an adjunction between the restrictions of `F_d : DP ⥤ DS` and
`G_d : DS ⥤ DP` to full subcategories `Q_P` and `Q_S`, let `u : 𝟭 ⟶ H` be a natural
transformation and `ρ : F_d ⋙ G_d ⟶ H` be invertible on `Q_P`. If `β ↦ u_K ≫ ρ_K⁻¹ ≫ G_d β`
is a bijection from `F_d K ⟶ N` to `K ⟶ G_d N` for all `K ∈ Q_P` and `N ∈ Q_S`, then there is an
automorphism `α` of the restriction of `F_d` such that `u_K` is the unit at `K` followed by
`G_d α_K` and `ρ_K`, for every `K ∈ Q_P`. -/
theorem exists_iso_unit_eq_of_bijective {Fd : DP ⥤ DS} {Gd : DS ⥤ DP}
    {QS : ObjectProperty DS} {QP : ObjectProperty DP}
    (hF : ∀ X : QP.FullSubcategory, QS (Fd.obj X.obj))
    (hG : ∀ X : QS.FullSubcategory, QP (Gd.obj X.obj))
    (adj : QS.lift (QP.ι ⋙ Fd) hF ⊣ QP.lift (QS.ι ⋙ Gd) hG)
    {H : DP ⥤ DP} (u : 𝟭 DP ⟶ H) (ρ : Fd ⋙ Gd ⟶ H) (hρ : ∀ K, QP K → IsIso (ρ.app K))
    (h : ∀ (K : DP) (hK : QP K) (N : DS), QS N →
      Function.Bijective fun β : Fd.obj K ⟶ N ↦
        u.app K ≫ @inv _ _ _ _ (ρ.app K) (hρ K hK) ≫ Gd.map β) :
    ∃ α : QS.lift (QP.ι ⋙ Fd) hF ≅ QS.lift (QP.ι ⋙ Fd) hF,
      ∀ (K : DP) (hK : QP K),
        u.app K = (adj.unit.app ⟨K, hK⟩).hom ≫
          ((QP.lift (QS.ι ⋙ Gd) hG).map (α.hom.app ⟨K, hK⟩)).hom ≫ ρ.app K := by
  let Fn := QS.lift (QP.ι ⋙ Fd) hF
  let Gn := QP.lift (QS.ι ⋙ Gd) hG
  let r (K : QP.FullSubcategory) : H.obj K.obj ⟶ Gd.obj (Fd.obj K.obj) :=
    @inv _ _ _ _ (ρ.app K.obj) (hρ K.obj K.property)
  have hr (K : QP.FullSubcategory) : ρ.app K.obj ≫ r K = 𝟙 _ :=
    @IsIso.hom_inv_id _ _ _ _ _ (hρ K.obj K.property)
  have hr' (K : QP.FullSubcategory) : r K ≫ ρ.app K.obj = 𝟙 _ :=
    @IsIso.inv_hom_id _ _ _ _ _ (hρ K.obj K.property)
  let θ : 𝟭 _ ⟶ Fn ⋙ Gn :=
    { app K := ObjectProperty.homMk (u.app K.obj ≫ r K)
      naturality {K K'} f := by
        ext
        have hu := u.naturality f.hom
        have hρn := ρ.naturality f.hom
        dsimp at hu hρn
        have := hρ K.obj K.property
        change f.hom ≫ (u.app K'.obj ≫ r K') = (u.app K.obj ≫ r K) ≫ Gd.map (Fd.map f.hom)
        have : r K ≫ Gd.map (Fd.map f.hom) = H.map f.hom ≫ r K' := by
          rw [← cancel_epi (ρ.app K.obj), ← reassoc_of% hρn, reassoc_of% (hr K), hr K']
          exact (Category.comp_id _).symm
        rw [Category.assoc, this, reassoc_of% hu] }
  have hb (K : QP.FullSubcategory) (N : QS.FullSubcategory) :
      Function.Bijective fun β : Fn.obj K ⟶ N ↦ θ.app K ≫ Gn.map β := by
    have key : (fun β : Fn.obj K ⟶ N ↦ θ.app K ≫ Gn.map β) =
        (fun g ↦ ObjectProperty.homMk g) ∘
          (fun β : Fd.obj K.obj ⟶ N.obj ↦ u.app K.obj ≫ r K ≫ Gd.map β) ∘
          (fun β ↦ β.hom) := by
      funext β
      ext
      simp [θ, Gn]
    rw [key]
    refine Function.Bijective.comp ?_
      (Function.Bijective.comp (h _ K.property _ N.property) ?_)
    · exact ⟨fun g g' hg ↦ congrArg InducedCategory.Hom.hom hg,
        fun g ↦ ⟨g.hom, rfl⟩⟩
    · exact ⟨fun β β' hβ ↦ by ext; exact hβ, fun g ↦ ⟨ObjectProperty.homMk g, rfl⟩⟩
  obtain ⟨α, hα⟩ := adj.exists_iso_unit_eq_of_bijective θ hb
  refine ⟨α, fun K hK ↦ ?_⟩
  have h₁ := congrArg InducedCategory.Hom.hom (hα ⟨K, hK⟩)
  change u.app K ≫ r ⟨K, hK⟩ = (adj.unit.app ⟨K, hK⟩).hom ≫
      ((QP.lift (QS.ι ⋙ Gd) hG).map (α.hom.app ⟨K, hK⟩)).hom at h₁
  rw [← reassoc_of% h₁, hr' ⟨K, hK⟩, Category.comp_id]

end ObjectProperty

end CategoryTheory
