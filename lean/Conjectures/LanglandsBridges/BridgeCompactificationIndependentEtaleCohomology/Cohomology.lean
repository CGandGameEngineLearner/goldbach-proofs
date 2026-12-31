import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.PlusSingle
open CategoryTheory AlgebraicGeometry
namespace CI
abbrev Sh (X : Scheme.{0}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{1}
def tor (X : Scheme.{0}) : ObjectProperty (Sh X) :=
  fun F => ∃ d : ℕ, 0 < d ∧ ∀ (T : X.Etale) (x : F.obj.obj (Opposite.op T)), d • x = 0


variable {C D : Type*} [Category* C] [Category* D]
theorem onObjects (P : ObjectProperty C) (A B : C ⥤ D) (e : P.ι ⋙ A ≅ P.ι ⋙ B) :
    ∃ d : ∀ F : C, P F → Iso (A.obj F) (B.obj F),
      ∀ (F G : C) (hF : P F) (hG : P G) (a : F ⟶ G),
        A.map a ≫ (d G hG).hom = (d F hF).hom ≫ B.map a := by
  refine ⟨fun F hF => e.app ⟨F,hF⟩, ?_⟩
  intro F G hF hG a
  exact e.hom.naturality (X := ⟨F,hF⟩) (Y := ⟨G,hG⟩) (ObjectProperty.homMk a)

theorem onGroups (P : ObjectProperty C) (A B : C ⥤ AddCommGrpCat.{1}) (e : P.ι ⋙ A ≅ P.ι ⋙ B) :
    ∃ d : ∀ F : C, P F → (A.obj F ≃+ B.obj F),
      ∀ (F G : C) (hF : P F) (hG : P G) (a : F ⟶ G) (x : A.obj F),
        d G hG (A.map a x) = B.map a (d F hF x) := by
  obtain ⟨d,hd⟩ := onObjects P A B e
  refine ⟨fun F hF => (d F hF).addCommGroupIsoToAddEquiv, ?_⟩
  intro F G hF hG a x
  exact ConcreteCategory.congr_hom (hd F G hF hG a) x

theorem transfer (P : ObjectProperty C) {A B : C ⥤ D} {D' : Type*} [Category* D']
    (H : D ⥤ D') (A' B' : C ⥤ D') (a : A ⋙ H ≅ A') (b : B ⋙ H ≅ B')
    (e : P.ι ⋙ A ≅ P.ι ⋙ B) : Nonempty (P.ι ⋙ A' ≅ P.ι ⋙ B') :=
  ⟨Functor.isoWhiskerLeft P.ι a.symm ≪≫ (Functor.associator P.ι A H).symm ≪≫
    Functor.isoWhiskerRight e H ≪≫ Functor.associator P.ι B H ≪≫ Functor.isoWhiskerLeft P.ι b⟩

theorem after (P : ObjectProperty C) {X Y : Type*} [Category* X] [Category* Y]
    (L : C ⥤ X) (M : C ⥤ Y) (R : X ⥤ D) (T : Y ⥤ D) {D' : Type*} [Category* D']
    (H : D ⥤ D') (A' : X ⥤ D') (B' : Y ⥤ D')
    (a : R ⋙ H ≅ A') (b : T ⋙ H ≅ B')
    (e : P.ι ⋙ L ⋙ R ≅ P.ι ⋙ M ⋙ T) : Nonempty (P.ι ⋙ L ⋙ A' ≅ P.ι ⋙ M ⋙ B') :=
  transfer P (A := L ⋙ R) (B := M ⋙ T) H _ _
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L a)
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft M b) e

variable {U X Y S : Scheme.{0}}

section
variable [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives C] [HasInjectiveResolutions C]
noncomputable abbrev total (R : C ⥤ D) [R.Additive] :=
  DerivedCategory.Plus.singleFunctor C 0 ⋙ R.rightDerivedFunctorPlus

noncomputable def cohom (R : C ⥤ D) [R.Additive] (n : ℕ) :
    total R ⋙ DerivedCategory.Plus.homologyFunctor D (n : ℤ) ≅ R.rightDerived n :=
  Functor.associator _ _ _ ≪≫ R.singleFunctorCompRightDerivedFunctorPlusCompHomologyFunctorIso n
end

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 400000 in
theorem conclude [HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1})] [HasExt.{1} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{1})]
    [HasInjectiveResolutions (Sh X)] [HasInjectiveResolutions (Sh Y)]
    (L : Sh U ⥤ Sh X) (M : Sh U ⥤ Sh Y)
    (R : Sh X ⥤ Sh S) (T : Sh Y ⥤ Sh S) [R.Additive] [T.Additive] (n : ℕ)
    (e : (tor U).ι ⋙ L ⋙ Sheaf.functorH.{1,1,0,1} X.smallEtaleTopology n ≅
      (tor U).ι ⋙ M ⋙ Sheaf.functorH.{1,1,0,1} Y.smallEtaleTopology n)
    (d : (tor U).ι ⋙ L ⋙ R.rightDerived n ≅ (tor U).ι ⋙ M ⋙ T.rightDerived n) :
    (∃ e : ∀ F : Sh U, tor U F → Sheaf.H (L.obj F) n ≃+ Sheaf.H (M.obj F) n,
      ∀ (F G : Sh U) (hF : tor U F) (hG : tor U G) (a : F ⟶ G)
        (x : Sheaf.H (L.obj F) n),
        e G hG (Sheaf.H.map (L.map a) n x) = Sheaf.H.map (M.map a) n (e F hF x)) ∧
    ∃ d : ∀ F : Sh U, tor U F → Iso ((R.rightDerived n).obj (L.obj F))
        ((T.rightDerived n).obj (M.obj F)),
      ∀ (F G : Sh U) (hF : tor U F) (hG : tor U G) (a : F ⟶ G),
        (R.rightDerived n).map (L.map a) ≫ (d G hG).hom =
          (d F hF).hom ≫ (T.rightDerived n).map (M.map a) := by

  exact ⟨onGroups (tor U) (L ⋙ Sheaf.functorH.{1,1,0,1} X.smallEtaleTopology n)
    (M ⋙ Sheaf.functorH.{1,1,0,1} Y.smallEtaleTopology n) e,
    onObjects (tor U) (L ⋙ R.rightDerived n) (M ⋙ T.rightDerived n) d⟩
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 400000 in
theorem assemble
    [HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1})]
    [HasExt.{1} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{1})]
    [EnoughInjectives (Sh X)] [EnoughInjectives (Sh Y)]
    [HasInjectiveResolutions (Sh X)] [HasInjectiveResolutions (Sh Y)]
    [HasDerivedCategory.{1} (Sh X)] [HasDerivedCategory.{1} (Sh Y)] [HasDerivedCategory.{1} (Sh S)]
    (L : Sh U ⥤ Sh X) (M : Sh U ⥤ Sh Y)
    (R : Sh X ⥤ Sh S) (T : Sh Y ⥤ Sh S) [R.Additive] [T.Additive] (n : ℕ)
    (e : (tor U).ι ⋙ L ⋙ total R ≅ (tor U).ι ⋙ M ⋙ total T)
    (H : DerivedCategory.Plus (Sh S) ⥤ AddCommGrpCat.{1})
    (a : Sheaf.functorH.{1,1,0,1} X.smallEtaleTopology n ≅ total R ⋙ H)
    (b : Sheaf.functorH.{1,1,0,1} Y.smallEtaleTopology n ≅ total T ⋙ H) :
    (∃ e : ∀ F : Sh U, tor U F → Sheaf.H (L.obj F) n ≃+ Sheaf.H (M.obj F) n,
      ∀ (F G : Sh U) (hF : tor U F) (hG : tor U G) (a : F ⟶ G)
        (x : Sheaf.H (L.obj F) n),
        e G hG (Sheaf.H.map (L.map a) n x) = Sheaf.H.map (M.map a) n (e F hF x)) ∧
    ∃ d : ∀ F : Sh U, tor U F → Iso ((R.rightDerived n).obj (L.obj F))
        ((T.rightDerived n).obj (M.obj F)),
      ∀ (F G : Sh U) (hF : tor U F) (hG : tor U G) (a : F ⟶ G),
        (R.rightDerived n).map (L.map a) ≫ (d G hG).hom =
          (d F hF).hom ≫ (T.rightDerived n).map (M.map a) := by
  obtain ⟨h⟩ := after (tor U) L M (total R) (total T) H _ _ a.symm b.symm e
  obtain ⟨k⟩ := after (tor U) L M (total R) (total T)
    (DerivedCategory.Plus.homologyFunctor (Sh S) (n : ℤ)) _ _ (cohom R n) (cohom T n) e
  exact conclude L M R T n h k

theorem killed {F : Sh U} {N : ℕ}
    (hs : ∀ (T : U.Etale) (x : F.obj.obj (Opposite.op T)), N • x = 0) :
    N • 𝟙 F = 0 := by
  apply (sheafToPresheaf _ _).map_injective
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero]
  apply NatTrans.ext
  funext T
  rw [NatTrans.app_nsmul, NatTrans.id_app, NatTrans.app_zero]
  apply ConcreteCategory.hom_ext
  intro x
  exact hs T.unop x

theorem killedMap {E E' : Type*} [Category* E] [Category* E']
    [Preadditive E] [Preadditive E'] (G : E ⥤ E') [G.Additive] {K : E}
    {N : ℕ} (hk : N • 𝟙 K = 0) : N • 𝟙 (G.obj K) = 0 := by
  rw [← G.map_id, ← Functor.map_nsmul, hk, Functor.map_zero]
end CI
