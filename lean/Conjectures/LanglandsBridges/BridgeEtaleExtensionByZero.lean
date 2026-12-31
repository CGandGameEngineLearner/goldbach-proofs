import Mathlib
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.LowerShriek.OpenImmersion.FullyFaithful
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.LowerShriek.OpenImmersion.Complement


namespace Ex458

open CategoryTheory Opposite

theorem comp : (by
  classical
  exact
    let Sch := AlgebraicGeometry.Scheme.{0}
    let J := AlgebraicGeometry.Scheme.smallEtaleTopology
    let Sh := fun X : Sch => CategoryTheory.Sheaf (J X) AddCommGrpCat.{1}
    let Ext0 := fun (U X : Sch) (j : Quiver.Hom U X) (L : CategoryTheory.Functor (Sh U) (Sh X)) =>
      ∃ (B : CategoryTheory.Functor U.Etale X.Etale)
        (R : CategoryTheory.Functor (Sh X) (Sh U)),
        Nonempty (CategoryTheory.Iso (B.comp (AlgebraicGeometry.Scheme.Etale.forget X))
          ((AlgebraicGeometry.Scheme.Etale.forget U).comp (CategoryTheory.Over.map j))) ∧
        (∃ α : ∀ F : Sh X, CategoryTheory.Iso (R.obj F).obj (B.op.comp F.obj),
          ∀ (F G : Sh X) (a : Quiver.Hom F G) (T : U.Etale),
            CategoryTheory.CategoryStruct.comp ((R.map a).hom.app (Opposite.op T))
              ((α G).hom.app (Opposite.op T)) =
            CategoryTheory.CategoryStruct.comp ((α F).hom.app (Opposite.op T))
              (a.hom.app (Opposite.op (B.obj T)))) ∧
        Nonempty (CategoryTheory.Adjunction L R)
    ∀ (U X : Sch) (j : Quiver.Hom U X), AlgebraicGeometry.IsOpenImmersion j →
      ∀ L, Ext0 U X j L →
        ∀ (Y : Sch) (i : Quiver.Hom X Y), AlgebraicGeometry.IsOpenImmersion i →
        ∀ M, Ext0 X Y i M →
          Ext0 U Y (CategoryTheory.CategoryStruct.comp j i) (L.comp M)) := by
  classical
  intro Sch J Sh Ext0 U X j _ L hL Y i _ M hM
  obtain ⟨B,R,⟨b⟩,⟨α,hα⟩,⟨l⟩⟩ := hL
  obtain ⟨C,S,⟨c⟩,⟨β,hβ⟩,⟨m⟩⟩ := hM
  refine ⟨B ⋙ C,S ⋙ R,⟨?_⟩,?_,⟨l.comp m⟩⟩
  · exact (Functor.isoWhiskerLeft B c) ≪≫ (Functor.isoWhiskerRight b (Over.map i)) ≪≫
      Functor.isoWhiskerLeft (AlgebraicGeometry.Scheme.Etale.forget U) (Over.mapComp j i).symm
  · refine ⟨fun F => α (S.obj F) ≪≫ Functor.isoWhiskerLeft B.op (β F), ?_⟩
    intro F G a T
    change (R.map (S.map a)).hom.app (op T) ≫
      (α (S.obj G)).hom.app (op T) ≫ (β G).hom.app (op (B.obj T)) =
      ((α (S.obj F)).hom.app (op T) ≫ (β F).hom.app (op (B.obj T))) ≫
        a.hom.app (op (C.obj (B.obj T)))
    rw [← Category.assoc, hα _ _ (S.map a) T, Category.assoc,
      hβ F G a (B.obj T), Category.assoc]

end Ex458

namespace Ex458
open CategoryTheory AlgebraicGeometry

theorem uniq : (by
  classical
  exact
    let Sch := AlgebraicGeometry.Scheme.{0}
    let J := AlgebraicGeometry.Scheme.smallEtaleTopology
    let Sh := fun X : Sch => CategoryTheory.Sheaf (J X) AddCommGrpCat.{1}
    let Ext0 := fun (U X : Sch) (j : Quiver.Hom U X) (L : CategoryTheory.Functor (Sh U) (Sh X)) =>
      ∃ (B : CategoryTheory.Functor U.Etale X.Etale)
        (R : CategoryTheory.Functor (Sh X) (Sh U)),
        Nonempty (CategoryTheory.Iso (B.comp (AlgebraicGeometry.Scheme.Etale.forget X))
          ((AlgebraicGeometry.Scheme.Etale.forget U).comp (CategoryTheory.Over.map j))) ∧
        (∃ α : ∀ F : Sh X, CategoryTheory.Iso (R.obj F).obj (B.op.comp F.obj),
          ∀ (F G : Sh X) (a : Quiver.Hom F G) (T : U.Etale),
            CategoryTheory.CategoryStruct.comp ((R.map a).hom.app (Opposite.op T))
              ((α G).hom.app (Opposite.op T)) =
            CategoryTheory.CategoryStruct.comp ((α F).hom.app (Opposite.op T))
              (a.hom.app (Opposite.op (B.obj T)))) ∧
        Nonempty (CategoryTheory.Adjunction L R)
    ∀ (U X : Sch) (j : Quiver.Hom U X), AlgebraicGeometry.IsOpenImmersion j →
      ∀ L, Ext0 U X j L → ∀ N, Ext0 U X j N → Nonempty (CategoryTheory.Iso L N)) := by
  intro Sch J Sh Ext0 U X j _ L hL N hN
  obtain ⟨B,R,⟨e⟩,⟨α,hα⟩,⟨a⟩⟩ := hL
  obtain ⟨C,S,⟨f⟩,⟨β,hβ⟩,⟨b⟩⟩ := hN
  let forget := Scheme.Etale.forget X
  let hff := (Functor.FullyFaithful.ofFullyFaithful forget).whiskeringRight U.Etale
  let θ : C ≅ B := hff.preimageIso (X := C) (Y := B) (f ≪≫ e.symm)
  let π := sheafToPresheaf (J U) AddCommGrpCat.{1}
  let ρ := sheafToPresheaf (J X) AddCommGrpCat.{1}
  let p := Functor.whiskeringLeft U.Etaleᵒᵖ X.Etaleᵒᵖ AddCommGrpCat.{1}
  let u : R ⋙ π ≅ ρ ⋙ p.obj B.op := NatIso.ofComponents α (by
    intro F G h
    apply NatTrans.ext
    funext T
    exact hα F G h T.unop)
  let v : S ⋙ π ≅ ρ ⋙ p.obj C.op := NatIso.ofComponents β (by
    intro F G h
    apply NatTrans.ext
    funext T
    exact hβ F G h T.unop)
  let w : R ⋙ π ≅ S ⋙ π :=
    u ≪≫ Functor.isoWhiskerLeft ρ (p.mapIso (NatIso.op θ)) ≪≫ v.symm
  let rs : R ≅ S :=
    ((fullyFaithfulSheafToPresheaf (J U) AddCommGrpCat.{1}).whiskeringRight (Sh X)).preimageIso
      (X := R) (Y := S) w
  exact ⟨(a.ofNatIsoRight rs).leftAdjointUniq b⟩

end Ex458

namespace Ex458

open AlgebraicGeometry CategoryTheory

theorem outside : (by
  classical
  exact
    let Sch := AlgebraicGeometry.Scheme.{0}
    let J := AlgebraicGeometry.Scheme.smallEtaleTopology
    let Sh := fun X : Sch => CategoryTheory.Sheaf (J X) AddCommGrpCat.{1}
    ∀ (U X : Sch) (j : Quiver.Hom U X), AlgebraicGeometry.IsOpenImmersion j →
      ∀ (G : Sh X), (∀ (W : Sch) (k : Quiver.Hom W X), AlgebraicGeometry.IsOpenImmersion k →
        Disjoint (Set.range j) (Set.range k) → ∀ (T : W.Etale) (V : X.Etale),
          Nonempty (CategoryTheory.Iso ((AlgebraicGeometry.Scheme.Etale.forget X).obj V)
            ((CategoryTheory.Over.map k).obj ((AlgebraicGeometry.Scheme.Etale.forget W).obj T))) →
          Subsingleton (G.obj.obj (Opposite.op V))) →
      ∀ (T : X.Etale), Disjoint (Set.range T.hom) (Set.range j) →
        Subsingleton (G.obj.obj (Opposite.op T))) := by
  intro Sch J Sh U X j _ G h T hd
  have ht : Etale T.hom := T.prop
  let W : X.Opens := ⟨Set.range T.hom, T.hom.isOpenMap.isOpen_range⟩
  have he : Set.range W.ι = Set.range T.hom := W.range_ι
  let g := IsOpenImmersion.lift W.ι T.hom he.ge
  have hg : g ≫ W.ι = T.hom := IsOpenImmersion.lift_fac W.ι T.hom he.ge
  have hge : Etale (g ≫ W.ι) := hg.symm ▸ ht
  have hg' : Etale g := Etale.of_comp g W.ι
  apply h W.toScheme W.ι inferInstance (by rw [he]; exact hd.symm) (Scheme.Etale.mk g) T
  refine ⟨Over.isoMk (Iso.refl T.left) ?_⟩
  change 𝟙 T.left ≫ g ≫ W.ι = T.hom
  rw [Category.id_comp, hg]

end Ex458

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Ex458

noncomputable def incl {U X : Scheme.{0}} (j : U ⟶ X) (hj : Etale j) : U.Etale ⥤ X.Etale :=
  @MorphismProperty.Over.map Scheme.{0} _ (@Etale) ⊤ _ U X
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition j hj

theorem canon : (by
  classical
  exact
    let Sch := AlgebraicGeometry.Scheme.{0}
    let J := AlgebraicGeometry.Scheme.smallEtaleTopology
    let Sh := fun X : Sch => CategoryTheory.Sheaf (J X) AddCommGrpCat.{1}
    let Ext0 := fun (U X : Sch) (j : Quiver.Hom U X) (L : CategoryTheory.Functor (Sh U) (Sh X)) =>
      ∃ (B : CategoryTheory.Functor U.Etale X.Etale)
        (R : CategoryTheory.Functor (Sh X) (Sh U)),
        Nonempty (CategoryTheory.Iso (B.comp (AlgebraicGeometry.Scheme.Etale.forget X))
          ((AlgebraicGeometry.Scheme.Etale.forget U).comp (CategoryTheory.Over.map j))) ∧
        (∃ α : ∀ F : Sh X, CategoryTheory.Iso (R.obj F).obj (B.op.comp F.obj),
          ∀ (F G : Sh X) (a : Quiver.Hom F G) (T : U.Etale),
            CategoryTheory.CategoryStruct.comp ((R.map a).hom.app (Opposite.op T))
              ((α G).hom.app (Opposite.op T)) =
            CategoryTheory.CategoryStruct.comp ((α F).hom.app (Opposite.op T))
              (a.hom.app (Opposite.op (B.obj T)))) ∧
        Nonempty (CategoryTheory.Adjunction L R)
    ∀ (U X : Sch) (j : Quiver.Hom U X) [AlgebraicGeometry.IsOpenImmersion j],
      Ext0 U X j (Etale.openImmersionLowerShriek AddCommGrpCat.{1} j)) := by
  dsimp only
  intro U X j hj
  have hj' : Etale j := inferInstance
  refine ⟨incl j hj',
    Etale.openImmersionRestriction AddCommGrpCat.{1} j, ⟨Iso.refl _⟩,
    ⟨fun _ => Iso.refl _, ?_⟩, ⟨Etale.openImmersionLowerShriekAdjunction AddCommGrpCat.{1} j⟩⟩
  intro F G a T
  simp only [Iso.refl_hom, NatTrans.id_app]
  rfl

end Ex458

theorem Conjectures.LanglandsBridges.BridgeEtaleExtensionByZero : (by
  classical
  exact
    let Sch := AlgebraicGeometry.Scheme.{0}
    let J := AlgebraicGeometry.Scheme.smallEtaleTopology
    let Sh := fun X : Sch => CategoryTheory.Sheaf (J X) AddCommGrpCat.{1}
    let Ext0 := fun (U X : Sch) (j : Quiver.Hom U X) (L : CategoryTheory.Functor (Sh U) (Sh X)) =>
      ∃ (B : CategoryTheory.Functor U.Etale X.Etale)
        (R : CategoryTheory.Functor (Sh X) (Sh U)),
        Nonempty (CategoryTheory.Iso (B.comp (AlgebraicGeometry.Scheme.Etale.forget X))
          ((AlgebraicGeometry.Scheme.Etale.forget U).comp (CategoryTheory.Over.map j))) ∧
        (∃ α : ∀ F : Sh X, CategoryTheory.Iso (R.obj F).obj (B.op.comp F.obj),
          ∀ (F G : Sh X) (a : Quiver.Hom F G) (T : U.Etale),
            CategoryTheory.CategoryStruct.comp ((R.map a).hom.app (Opposite.op T))
              ((α G).hom.app (Opposite.op T)) =
            CategoryTheory.CategoryStruct.comp ((α F).hom.app (Opposite.op T))
              (a.hom.app (Opposite.op (B.obj T)))) ∧
        Nonempty (CategoryTheory.Adjunction L R)
    ∀ (U X : Sch) (j : Quiver.Hom U X), AlgebraicGeometry.IsOpenImmersion j →
      (∃ L, Ext0 U X j L) ∧
      ∀ L, Ext0 U X j L →
        L.Full ∧ L.Faithful ∧ CategoryTheory.Limits.PreservesFiniteLimits L ∧
        CategoryTheory.Limits.PreservesFiniteColimits L ∧
        (∀ (F : Sh U) (T : X.Etale),
          Disjoint (Set.range T.hom) (Set.range j) →
          Subsingleton ((L.obj F).obj.obj (Opposite.op T))) ∧
        ∀ (Y : Sch) (i : Quiver.Hom X Y), AlgebraicGeometry.IsOpenImmersion i →
        ∀ M, Ext0 X Y i M →
          Ext0 U Y (CategoryTheory.CategoryStruct.comp j i) (L.comp M) ∧
          ∀ N, Ext0 U Y (CategoryTheory.CategoryStruct.comp j i) N →
            Nonempty (CategoryTheory.Iso (L.comp M) N)) := by
  dsimp only
  intro U X j hj
  let R := Etale.openImmersionLowerShriek AddCommGrpCat.{1} j
  have hc := Ex458.canon U X j
  refine ⟨⟨R,hc⟩,?_⟩
  intro L hl
  obtain ⟨e⟩ := Ex458.uniq U X j hj R hc L hl
  let _ : R.Full := (Etale.fullyFaithfulOpenImmersionLowerShriek AddCommGrpCat.{1} j).full
  let _ : R.Faithful := Etale.faithful_openImmersionLowerShriek _ _
  let _ : PreservesFiniteLimits R := Etale.preservesFiniteLimits_openImmersionLowerShriek _ _
  let _ : PreservesFiniteColimits R := by unfold R; infer_instance
  refine ⟨Functor.Full.of_iso e, Functor.Faithful.of_iso e, preservesFiniteLimits_of_natIso e,
    preservesFiniteColimits_of_natIso e, ?_, ?_⟩
  · intro F
    apply Ex458.outside U X j hj
    rintro W k hk hd T V ⟨a⟩
    let B : W.Etale ⥤ X.Etale := Ex458.incl k inferInstance
    let i : V ≅ B.obj T := (Scheme.Etale.forget X).preimageIso a
    have z := (Etale.isInitial_openImmersionRestriction_openImmersionLowerShriek
      AddCommGrpCat.{1} j k hd F).isZero
    have z' := ((sheafToPresheaf _ _) ⋙ (evaluation _ _).obj (op T)).map_isZero z
    apply AddCommGrpCat.isZero_iff_subsingleton.mp
    have z'' : IsZero ((R.obj F).obj.obj (op (B.obj T))) := z'
    apply z''.of_iso
    exact ((L.obj F).obj.mapIso i.op.symm) ≪≫
      (((sheafToPresheaf _ _) ⋙ (evaluation _ _).obj (op (B.obj T))).mapIso (e.symm.app F))
  · intro Y i hi M hm
    have hm' := Ex458.comp U X j hj L hl Y i hi M hm
    exact ⟨hm',fun N hN => Ex458.uniq U Y (j ≫ i) inferInstance _ hm' N hN⟩
