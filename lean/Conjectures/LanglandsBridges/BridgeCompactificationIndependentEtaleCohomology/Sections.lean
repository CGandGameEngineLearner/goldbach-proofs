import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Conjectures.LanglandsBridges.BridgeCompactificationIndependentEtaleCohomology.Cohomology
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.ConcreteCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Sites.SheafCohomologyRightDerived
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.PlusSingle
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.UpperLowerStarCoherence

open CategoryTheory Limits AlgebraicGeometry
namespace CompactEtale

private theorem topComparison {C D : Type*} [Category* C] [Category* D]
    (F G : C ⥤ D)
    (h : Nonempty ((⊤ : ObjectProperty C).ι ⋙ F ≅ (⊤ : ObjectProperty C).ι ⋙ G)) :
    Nonempty (G ≅ F) := by
  obtain ⟨e⟩ := h
  exact ⟨NatIso.ofComponents (fun X => e.symm.app ⟨X, trivial⟩)
    (fun {X Y} f => e.inv.naturality
      (ObjectProperty.homMk (X := (⟨X, trivial⟩ : (⊤ : ObjectProperty C).FullSubcategory))
        (Y := ⟨Y, trivial⟩) f))⟩

noncomputable abbrev globalH (S : Scheme.{0}) (n : ℕ) :=
  (Sheaf.sectionsFunctorAt S.smallEtaleTopology (⊤_ S.Etale) :
    Sheaf _ AddCommGrpCat.{1} ⥤ AddCommGrpCat.{1}).rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{1} (n : ℤ)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 400000 in
theorem hiso {X S : Scheme.{0}} (p : X ⟶ S) (n : ℕ) :
    Nonempty (Sheaf.functorH.{1,1,0,1} X.smallEtaleTopology n ≅
      CI.total (Etale.lowerStar AddCommGrpCat.{1} p) ⋙ globalH S n) := by
  let ΓX : Sheaf X.smallEtaleTopology AddCommGrpCat.{1} ⥤ AddCommGrpCat.{1} :=
    Sheaf.sectionsFunctorAt X.smallEtaleTopology (⊤_ X.Etale)
  let ΓS : Sheaf S.smallEtaleTopology AddCommGrpCat.{1} ⥤ AddCommGrpCat.{1} :=
    Sheaf.sectionsFunctorAt S.smallEtaleTopology (⊤_ S.Etale)
  let P := Etale.lowerStar AddCommGrpCat.{1} p
  haveI : P.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (Etale.upperStarLowerStarAdjunction AddCommGrpCat.{1} p)
  obtain ⟨a⟩ := topComparison (ΓX.rightDerived n) (Sheaf.functorH.{1,1,0,1} X.smallEtaleTopology n)
    (Sheaf.nonempty_rightDerived_sections_iso_functorH
      X.smallEtaleTopology (terminalIsTerminal (C := X.Etale)) n)
  let b : P ⋙ ΓS ≅ ΓX :=
    Etale.lowerStarCompSheafSectionsTerminalIso AddCommGrpCat.{1} p
  let c := Functor.rightDerivedFunctorPlusCompIso' P ΓS b
  let H := DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{1} (n : ℤ)
  exact ⟨a ≪≫ (ΓX.singleFunctorCompRightDerivedFunctorPlusCompHomologyFunctorIso n).symm ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor _ 0)
      (Functor.isoWhiskerRight c.symm H ≪≫
        Functor.associator P.rightDerivedFunctorPlus ΓS.rightDerivedFunctorPlus H) ≪≫
      (Functor.associator (DerivedCategory.Plus.singleFunctor _ 0)
        P.rightDerivedFunctorPlus (globalH S n)).symm⟩

end CompactEtale
