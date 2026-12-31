import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.ConcreteCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.LowerShriek.OpenImmersion.Defs

/- The extension-by-zero comparison below adapts Ex458.canon and Ex458.uniq by
ushuaia05 in Conjectures.LanglandsBridges.BridgeEtaleExtensionByZero, 61317f281d34.
The WeilConjectures definitions imported above are due to Christian Merten.
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry.Etale

namespace CompactEtale
noncomputable section

private abbrev BridgeSh (X : Scheme.{0}) :=
  Sheaf X.smallEtaleTopology AddCommGrpCat.{1}

private abbrev Extension {U X : Scheme.{0}} (j : U ⟶ X) (L : BridgeSh U ⥤ BridgeSh X) : Prop :=
  ∃ (B : U.Etale ⥤ X.Etale) (R : BridgeSh X ⥤ BridgeSh U),
    Nonempty (B ⋙ Scheme.Etale.forget X ≅ Scheme.Etale.forget U ⋙ Over.map j) ∧
    (∃ α : ∀ F : BridgeSh X, (R.obj F).obj ≅ B.op ⋙ F.obj,
      ∀ (F G : BridgeSh X) (a : F ⟶ G) (T : U.Etale),
        (R.map a).hom.app (op T) ≫ (α G).hom.app (op T) =
        (α F).hom.app (op T) ≫ a.hom.app (op (B.obj T))) ∧
    Nonempty (L ⊣ R)

private def inclusion {U X : Scheme.{0}} (j : U ⟶ X) (hj : Etale j) : U.Etale ⥤ X.Etale :=
  @MorphismProperty.Over.map Scheme.{0} _ (@Etale) ⊤ _ U X
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition j hj

theorem ext0 {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] :
    Extension j ((j)_!open[AddCommGrpCat.{1}]) := by
  refine ⟨inclusion j inferInstance, Etale.openImmersionRestriction AddCommGrpCat.{1} j,
    ⟨Iso.refl _⟩, ⟨fun _ => Iso.refl _, ?_⟩,
    ⟨Etale.openImmersionLowerShriekAdjunction AddCommGrpCat.{1} j⟩⟩
  intro F G a T
  exact (Category.comp_id (a.hom.app (op ((inclusion j inferInstance).obj T)))).trans
    (Category.id_comp _).symm

theorem unique {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (M : BridgeSh U ⥤ BridgeSh X) (h : Extension j M) :
    Nonempty (M ≅ (j)_!open[AddCommGrpCat.{1}]) := by
  obtain ⟨B, R, ⟨e⟩, ⟨α, hα⟩, ⟨a⟩⟩ := h
  obtain ⟨C, S, ⟨f⟩, ⟨β, hβ⟩, ⟨b⟩⟩ := ext0 j
  let ff := (Scheme.Etale.forgetFullyFaithful X).whiskeringRight U.Etale
  let θ : C ≅ B := ff.preimageIso (X := C) (Y := B) (f ≪≫ e.symm)
  let π := sheafToPresheaf U.smallEtaleTopology AddCommGrpCat.{1}
  let ρ := sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{1}
  let p := Functor.whiskeringLeft U.Etaleᵒᵖ X.Etaleᵒᵖ AddCommGrpCat.{1}
  let u : R ⋙ π ≅ ρ ⋙ p.obj B.op := NatIso.ofComponents α (by
    intro F G t
    apply NatTrans.ext
    funext T
    exact hα F G t T.unop)
  let v : S ⋙ π ≅ ρ ⋙ p.obj C.op := NatIso.ofComponents β (by
    intro F G t
    apply NatTrans.ext
    funext T
    exact hβ F G t T.unop)
  let w : R ⋙ π ≅ S ⋙ π :=
    u ≪≫ Functor.isoWhiskerLeft ρ (p.mapIso (NatIso.op θ)) ≪≫ v.symm
  let rs : R ≅ S :=
    ((fullyFaithfulSheafToPresheaf U.smallEtaleTopology AddCommGrpCat.{1}).whiskeringRight
      (BridgeSh X)).preimageIso (X := R) (Y := S) w
  exact ⟨(a.ofNatIsoRight rs).leftAdjointUniq b⟩

private def basePullback (P : MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
    {X S : Scheme.{0}} (p : X ⟶ S) : P.Over ⊤ S ⥤ P.Over ⊤ X :=
  MorphismProperty.Over.pullback P ⊤ p

theorem push {X S : Scheme.{0}} (p : X ⟶ S) :
    let R := (p)_*[AddCommGrpCat.{1}]
    ∃ B : S.Etale ⥤ X.Etale,
      Nonempty (B ⋙ Scheme.Etale.forget X ≅ Scheme.Etale.forget S ⋙ Over.pullback p) ∧
      ∃ α : ∀ F : BridgeSh X, (R.obj F).obj ≅ B.op ⋙ F.obj,
        ∀ (F G : BridgeSh X) (a : F ⟶ G) (T : S.Etale),
          (R.map a).hom.app (op T) ≫ (α G).hom.app (op T) =
          (α F).hom.app (op T) ≫ a.hom.app (op (B.obj T)) := by
  let B : S.Etale ⥤ X.Etale := basePullback (@Etale) p
  refine ⟨B, ⟨Iso.refl _⟩, fun _ => Iso.refl _, ?_⟩
  intro F G a T
  exact (Category.comp_id (a.hom.app (op (B.obj T)))).trans (Category.id_comp _).symm

end
end CompactEtale
