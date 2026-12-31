import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.CategoryTheory.Localization.LocallySmall
import Mathlib.CategoryTheory.Localization.Equivalence


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
namespace Six

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A choice with small Homs, made via localization on a small model.
No instance is added for arbitrary abelian categories. -/
def smallDerived (A : Type 1) [Category.{0} A] [Abelian A] [EssentiallySmall.{0} A] :
    HasDerivedCategory.{0} A := by
  let e := (equivSmallModel.{0} A).symm
  letI : HasZeroMorphisms (SmallModel.{0} A) := e.fullyFaithfulFunctor.hasZeroMorphisms
  letI : e.functor.PreservesZeroMorphisms :=
    ⟨fun _ _ => e.fullyFaithfulFunctor.map_preimage _⟩
  let E := e.mapHomologicalComplex (.up ℤ)
  let W := HomologicalComplex.quasiIso A (.up ℤ)
  let U := W.isoClosure.inverseImage E.functor
  let L := E.inverse ⋙ U.Q
  haveI : L.IsLocalization W := by
    refine IsLocalization.of_equivalence_source U.Q U L W E le_rfl ?_
      ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight E.unitIso.symm _ ≪≫ leftUnitor _)
    exact fun X Y f h => Localization.inverts U.Q U (E.inverse.map f)
      ⟨X,Y,f,h,⟨Arrow.isoMk (E.counitIso.symm.app X) (E.counitIso.symm.app Y)
        (E.counitIso.inv.naturality f).symm⟩⟩
  exact MorphismProperty.hasLocalizationOfLocallySmall' W L

end Six

end LFInfra.StratifiedSixFunctors
