import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Compactification.NagataCompactification
import Conjectures.LanglandsBridges.BridgeCompactificationIndependentEtaleCohomology.Compare
import Conjectures.LanglandsBridges.BridgeCompactificationIndependentEtaleCohomology.Bridge

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry.Etale
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 400000 in

theorem Conjectures.LanglandsBridges.BridgeCompactificationIndependentEtaleCohomology : (by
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
    ∀ (S U : Sch) (f : Quiver.Hom U S),
    AlgebraicGeometry.IsNoetherian S → AlgebraicGeometry.IsSeparated f →
    AlgebraicGeometry.QuasiCompact f → AlgebraicGeometry.LocallyOfFiniteType f →
    let push := fun (X : Sch) (p : Quiver.Hom X S) (R : CategoryTheory.Functor (Sh X) (Sh S)) =>
      ∃ B : CategoryTheory.Functor S.Etale X.Etale,
        Nonempty (CategoryTheory.Iso (B.comp (AlgebraicGeometry.Scheme.Etale.forget X))
          ((AlgebraicGeometry.Scheme.Etale.forget S).comp (CategoryTheory.Over.pullback p))) ∧
        ∃ α : ∀ F : Sh X, CategoryTheory.Iso (R.obj F).obj (B.op.comp F.obj),
          ∀ (F G : Sh X) (a : Quiver.Hom F G) (T : S.Etale),
            CategoryTheory.CategoryStruct.comp ((R.map a).hom.app (Opposite.op T))
              ((α G).hom.app (Opposite.op T)) =
            CategoryTheory.CategoryStruct.comp ((α F).hom.app (Opposite.op T))
              (a.hom.app (Opposite.op (B.obj T)))
    let compact := fun (X : Sch) (j : Quiver.Hom U X) (p : Quiver.Hom X S) =>
      AlgebraicGeometry.IsOpenImmersion j ∧ AlgebraicGeometry.IsProper p ∧
      CategoryTheory.CategoryStruct.comp j p = f
    let tors := fun F : Sh U =>
      ∃ d : ℕ, 0 < d ∧ ∀ (T : U.Etale) (x : F.obj.obj (Opposite.op T)), d • x = 0
    ∃ (X : Sch) (j : Quiver.Hom U X) (p : Quiver.Hom X S) (L : CategoryTheory.Functor (Sh U) (Sh X)),
      compact X j p ∧ Ext0 U X j L ∧
      ∃ (_ : CategoryTheory.HasExt.{1} (Sh X)) (_ : CategoryTheory.HasInjectiveResolutions (Sh X))
        (R : CategoryTheory.Functor (Sh X) (Sh S)) (_ : R.Additive), push X p R ∧
      ∀ (Y : Sch) (i : Quiver.Hom U Y) (q : Quiver.Hom Y S),
      compact Y i q → ∀ M, Ext0 U Y i M →
      ∃ (_ : CategoryTheory.HasExt.{1} (Sh Y)) (_ : CategoryTheory.HasInjectiveResolutions (Sh Y))
        (T : CategoryTheory.Functor (Sh Y) (Sh S)) (_ : T.Additive), push Y q T ∧
      ∀ n : ℕ, (∃ e : ∀ F : Sh U, tors F →
        CategoryTheory.Sheaf.H (L.obj F) n ≃+ CategoryTheory.Sheaf.H (M.obj F) n,
        ∀ (F G : Sh U) (hF : tors F) (hG : tors G) (a : Quiver.Hom F G)
          (x : CategoryTheory.Sheaf.H (L.obj F) n),
          e G hG (CategoryTheory.Sheaf.H.map (L.map a) n x) =
            CategoryTheory.Sheaf.H.map (M.map a) n (e F hF x)) ∧
        ∃ d : ∀ F : Sh U, tors F → CategoryTheory.Iso
            ((R.rightDerived n).obj (L.obj F)) ((T.rightDerived n).obj (M.obj F)),
          ∀ (F G : Sh U) (hF : tors F) (hG : tors G) (a : Quiver.Hom F G),
            CategoryTheory.CategoryStruct.comp ((R.rightDerived n).map (L.map a)) (d G hG).hom =
              CategoryTheory.CategoryStruct.comp (d F hF).hom ((T.rightDerived n).map (M.map a))) := by
  classical
  intro Sch J Sh Ext0 S U f hS hs hq ht push compact tors
  let c := NagataCompactification f
  refine ⟨c.Z,c.i,c.g,(c.i)_!open[AddCommGrpCat.{1}],
    ⟨c.isOpenImmersion,c.isProper,c.comm.symm⟩,CompactEtale.ext0 c.i,
    inferInstance,inferInstance,(c.g)_*[AddCommGrpCat.{1}],inferInstance,CompactEtale.push c.g,?_⟩
  intro Y i q hy M hm
  obtain ⟨hi,hproper,hcomm⟩ := hy
  let d : Compactification f := ⟨Y,q,i,hcomm.symm,hproper,hi⟩
  obtain ⟨e⟩ := CompactEtale.unique i M hm
  refine ⟨inferInstance,inferInstance,(q)_*[AddCommGrpCat.{1}],inferInstance,CompactEtale.push q,?_⟩
  intro n
  obtain ⟨a⟩ := CompactEtale.hiso c.g n
  obtain ⟨b⟩ := CompactEtale.hiso q n
  exact CI.assemble (U := U) (X := c.Z) (Y := Y) (S := S)
    ((c.i)_!open[AddCommGrpCat.{1}]) M ((c.g)_*[AddCommGrpCat.{1}])
    ((q)_*[AddCommGrpCat.{1}]) n (CI.compare c d M e) (CompactEtale.globalH S n) a b
