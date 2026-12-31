import Conjectures.LanglandsBridges.BridgeCompactificationIndependentEtaleCohomology.Unit
import Conjectures.LanglandsBridges.BridgeCompactificationIndependentEtaleCohomology.Sections

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry.Etale
namespace CI

noncomputable section
variable {U S : Scheme.{0}} {f : U ⟶ S}

abbrev base (c : Compactification f) :=
  (tor U).ι ⋙ DerivedCategory.Plus.singleFunctor (Sh U) 0 ⋙
    Etale.rightDerivedLowerShriekOfCompactificationPlus AddCommGrpCat.{1} c

set_option maxHeartbeats 400000 in
def refinement {c d : Compactification f} (r : c.Refinement d)
    (h : IsPullback c.i (𝟙 U) r.hom d.i) : base d ≅ base c := by
  let v := Etale.rightDerivedLowerShriekOfCompactificationPlusComparison AddCommGrpCat.{1} r h
  let w : base d ⟶ base c := Functor.whiskerLeft (tor U).ι
    (Functor.whiskerLeft (DerivedCategory.Plus.singleFunctor (Sh U) 0) v)
  have hw : ∀ F, IsIso (w.app F) :=
    fun F => Etale.comparisonSingleAb r h F.obj F.property
  have : IsIso w := NatIso.isIso_of_isIso_app w
  exact asIso w

set_option maxHeartbeats 400000 in
def identify (c : Compactification f) :
    base c ≅ (tor U).ι ⋙ (c.i)_!open[AddCommGrpCat.{1}] ⋙ total ((c.g)_*[AddCommGrpCat.{1}]) := by
  let L := (c.i)_!open[AddCommGrpCat.{1}]
  let T := ((c.g)_*[AddCommGrpCat.{1}]).rightDerivedFunctorPlus
  exact Functor.isoWhiskerLeft (tor U).ι
    ((Functor.associator (DerivedCategory.Plus.singleFunctor (Sh U) 0)
      L.mapDerivedCategoryPlus T).symm ≪≫
      Functor.isoWhiskerRight (L.mapDerivedCategoryPlusSingleFunctor 0) T ≪≫
      Functor.associator L (DerivedCategory.Plus.singleFunctor (Sh c.Z) 0) T)

set_option maxHeartbeats 400000 in
def compare [QuasiCompact f] (c d : Compactification f)
    (M : Sh U ⥤ Sh d.Z) (e : M ≅ (d.i)_!open[AddCommGrpCat.{1}]) :
    (tor U).ι ⋙ (c.i)_!open[AddCommGrpCat.{1}] ⋙ total ((c.g)_*[AddCommGrpCat.{1}]) ≅
      (tor U).ι ⋙ M ⋙ total ((d.g)_*[AddCommGrpCat.{1}]) :=
  (identify c).symm ≪≫
    refinement (Compactification.infFst c d) (Compactification.isPullback_infFst c d) ≪≫
    (refinement (Compactification.infSnd c d) (Compactification.isPullback_infSnd c d)).symm ≪≫
    identify d ≪≫ Functor.isoWhiskerLeft (tor U).ι
      (Functor.isoWhiskerRight e.symm (total ((d.g)_*[AddCommGrpCat.{1}])))

end
end CI
