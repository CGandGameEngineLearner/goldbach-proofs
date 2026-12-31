import Conjectures.LanglandsBridges.BridgeCompactificationIndependentEtaleCohomology.Cohomology
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.ConcreteCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.AbTorsionSheaf
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.LowerShriekIndependence
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Sites.TorsionSheaf

/-
Copyright (c) 2026 Weil conjectures project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Weil conjectures project
Adapted from SixFunctors.Etale.Derived.LowerShriekIndependence for abelian
sheaves annihilated by a fixed positive integer. The comparison is tested
at individual complexes using proper base change for torsion homology.
-/

open CategoryTheory Limits
open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

variable {X Y : Scheme.{0}} {f : X ⟶ Y}

private theorem torsionAb (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}))
    {N : ℕ} (hN : 0 < N) (hk : N • 𝟙 K = 0) :
    Etale.DerivedCategory.Plus.torsionHomology X K := by
  intro n
  apply (Scheme.isTorsionSheaf_iff_isTorsion _).2
  apply Scheme.isTorsion_of_nsmul_id_eq_zero hN
  exact CI.killedMap (DerivedCategory.Plus.homologyFunctor _ n) hk

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 400000 in
theorem unitAb {c d : Compactification f}
    (r : c.Refinement d) (hcart : IsPullback c.i (𝟙 X) r.hom d.i)
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}))
    {N : ℕ} (hN : 0 < N) (hk : N • 𝟙 K = 0) :
    haveI : ((r.hom)_*[AddCommGrpCat.{1}]).PreservesInjectiveObjects :=
      Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
        (Etale.upperStarLowerStarAdjunction _ r.hom)
    IsIso ((Etale.upperStarLowerStarAdjunction (AddCommGrpCat.{1}) r.hom).derivedPlus.unit.app
      (D+((d.i)_!open[AddCommGrpCat.{1}]).obj K)) := by
  have : ((r.hom)_*[AddCommGrpCat.{1}]).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (Etale.upperStarLowerStarAdjunction _ r.hom)
  have hdisj : Disjoint (Set.range d.i.closedComplement.base) (Set.range d.i.base) := by
    rw [d.i.range_closedComplement]
    exact disjoint_compl_left
  -- full faithfulness of the extensions by zero on the bounded below derived categories
  have hff : ∀ {Z : Scheme.{0}} (j : X ⟶ Z) [IsOpenImmersion j],
      D+((j)_!open[AddCommGrpCat.{1}]).Full ∧ D+((j)_!open[AddCommGrpCat.{1}]).Faithful := by
    intro Z j _
    let adj := derivedOpenImmersionLowerShriekUpperStarAdjunction (AddCommGrpCat.{1}) j
    have := adj.fullyFaithfulLOfIsIsoUnit.full
    have := adj.fullyFaithfulLOfIsIsoUnit.faithful
    have : (D+((j)_!open[AddCommGrpCat.{1}]) ⋙ DerivedCategory.Plus.ι).Full :=
      Functor.Full.of_iso ((j)_!open[AddCommGrpCat.{1}]).mapDerivedCategoryPlusCompatibility.symm
    have : (D+((j)_!open[AddCommGrpCat.{1}]) ⋙ DerivedCategory.Plus.ι).Faithful :=
      Functor.Faithful.of_iso
        ((j)_!open[AddCommGrpCat.{1}]).mapDerivedCategoryPlusCompatibility.symm
    exact ⟨Functor.Full.of_comp_faithful _ DerivedCategory.Plus.ι,
      Functor.Faithful.of_comp _ DerivedCategory.Plus.ι⟩
  have := (hff d.i).1
  have := (hff d.i).2
  have := (hff c.i).1
  have := (hff c.i).2
  have : (D+((d.i)_!open[AddCommGrpCat.{1}]) ⋙ D+((r.hom)^*[AddCommGrpCat.{1}])).Full :=
    Functor.Full.of_iso (refinementLowerShriekBaseChangeDerivedPlusIso _ r hcart)
  have : (D+((d.i)_!open[AddCommGrpCat.{1}]) ⋙ D+((r.hom)^*[AddCommGrpCat.{1}])).Faithful :=
    Functor.Faithful.of_iso (refinementLowerShriekBaseChangeDerivedPlusIso _ r hcart)
  have hopen := Adjunction.isIso_map_unit_app_obj
    (Etale.upperStarLowerStarAdjunction (AddCommGrpCat.{1}) r.hom).derivedPlus
    (derivedOpenImmersionLowerShriekUpperStarAdjunctionPlus (AddCommGrpCat.{1}) d.i) K
  -- the closed part: source and target vanish
  have hι : ∀ {Z : Scheme.{0}}
      (M : DerivedCategory.Plus (Sheaf Z.smallEtaleTopology (AddCommGrpCat.{1}))),
      IsZero (DerivedCategory.Plus.ι.obj M) → IsZero M :=
    fun M hM ↦ IsZero.of_full_of_faithful_of_isZero DerivedCategory.Plus.ι M hM
  let sq := IsPullback.of_hasPullback r.hom d.i.closedComplement
  have hbc := Etale.isIso_baseChange_of_isProper sq _
    (torsionAb (X := c.Z) _ hN (CI.killedMap D+((r.hom)^*[AddCommGrpCat.{1}])
      (CI.killedMap D+((d.i)_!open[AddCommGrpCat.{1}]) hk)))
  rw [Etale.baseChange_eq_derivedBaseChangeMapPlus] at hbc
  have hsource : IsZero (D+((d.i.closedComplement)^*[AddCommGrpCat.{1}]).obj
      (D+((d.i)_!open[AddCommGrpCat.{1}]).obj K)) :=
    hι _ (isZero_mapDerivedCategoryUpperStar_obj_openImmersionLowerShriek_of_disjoint_range _ d.i
      d.i.closedComplement hdisj (DerivedCategory.Plus.ι.obj K))
  have hN : IsZero (D+((pullback.fst r.hom d.i.closedComplement)^*[AddCommGrpCat.{1}]).obj
      (D+((r.hom)^*[AddCommGrpCat.{1}]).obj (D+((d.i)_!open[AddCommGrpCat.{1}]).obj K))) := by
    refine hι _ (IsZero.of_iso ?_
      ((Functor.mapDerivedCategoryNatIso (Etale.upperStarComp _
        (pullback.fst r.hom d.i.closedComplement) r.hom) ≪≫
        (Functor.mapDerivedCategoryCompIso _ _).symm).app _).symm)
    refine isZero_mapDerivedCategoryUpperStar_obj_openImmersionLowerShriek_of_disjoint_range _
      d.i _ (hdisj.mono_left ?_) _
    rw [pullback.condition, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact Set.range_comp_subset_range _ _
  have htarget : IsZero (D+((d.i.closedComplement)^*[AddCommGrpCat.{1}]).obj
      ((r.hom)_*[AddCommGrpCat.{1}].rightDerivedFunctorPlus.obj
        (D+((r.hom)^*[AddCommGrpCat.{1}]).obj (D+((d.i)_!open[AddCommGrpCat.{1}]).obj K)))) :=
    IsZero.of_iso
      (((pullback.snd r.hom d.i.closedComplement)_*[AddCommGrpCat.{1}]).rightDerivedFunctorPlus
        |>.map_isZero hN)
      (asIso ((Etale.derivedBaseChangeMapPlus AddCommGrpCat.{1} sq.toCommSq).app
        (D+((r.hom)^*[AddCommGrpCat.{1}]).obj (D+((d.i)_!open[AddCommGrpCat.{1}]).obj K))))
  -- conclude by open–closed conservativity, after the inclusion into `D`
  suffices IsIso (DerivedCategory.Plus.ι.map ((Etale.upperStarLowerStarAdjunction
      (AddCommGrpCat.{1}) r.hom).derivedPlus.unit.app
        (D+((d.i)_!open[AddCommGrpCat.{1}]).obj K))) from
    isIso_of_fully_faithful DerivedCategory.Plus.ι _
  refine isIso_of_isIso_mapDerivedCategoryUpperStar_map _ d.i d.i.closedComplement
    d.i.range_closedComplement _ ?_ ?_
  · exact (inferInstance : IsIso (DerivedCategory.Plus.ι.map
      (D+((d.i)^*[AddCommGrpCat.{1}]).map ((Etale.upperStarLowerStarAdjunction
        (AddCommGrpCat.{1}) r.hom).derivedPlus.unit.app
          (D+((d.i)_!open[AddCommGrpCat.{1}]).obj K)))))
  · have := isIso_of_source_target_iso_zero (D+((d.i.closedComplement)^*[AddCommGrpCat.{1}]).map
      ((Etale.upperStarLowerStarAdjunction (AddCommGrpCat.{1}) r.hom).derivedPlus.unit.app
        (D+((d.i)_!open[AddCommGrpCat.{1}]).obj K))) hsource.isoZero htarget.isoZero
    exact (inferInstance : IsIso (DerivedCategory.Plus.ι.map
      (D+((d.i.closedComplement)^*[AddCommGrpCat.{1}]).map ((Etale.upperStarLowerStarAdjunction
        (AddCommGrpCat.{1}) r.hom).derivedPlus.unit.app
          (D+((d.i)_!open[AddCommGrpCat.{1}]).obj K)))))

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 400000 in
theorem comparisonAb {c d : Compactification f}
    (r : c.Refinement d) (hcart : IsPullback c.i (𝟙 X) r.hom d.i)
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}))
    {N : ℕ} (hN : 0 < N) (hk : N • 𝟙 K = 0) :
    IsIso ((rightDerivedLowerShriekOfCompactificationPlusComparison AddCommGrpCat.{1}
      r hcart).app K) := by
  have : ((r.hom)_*[AddCommGrpCat.{1}]).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (Etale.upperStarLowerStarAdjunction _ r.hom)
  have hu := unitAb r hcart K hN hk
  unfold rightDerivedLowerShriekOfCompactificationPlusComparison
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  infer_instance

set_option maxHeartbeats 400000 in
theorem comparisonSingleAb {c d : Compactification f}
    (r : c.Refinement d) (hcart : IsPullback c.i (𝟙 X) r.hom d.i)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{1})
    (hF : ∃ d : ℕ, 0 < d ∧ ∀ (T : X.Etale) (x : F.obj.obj (Opposite.op T)), d • x = 0) :
    IsIso ((rightDerivedLowerShriekOfCompactificationPlusComparison AddCommGrpCat.{1}
      r hcart).app ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) := by
  obtain ⟨N, hN, hs⟩ := hF
  have hk : N • 𝟙 F = 0 := CI.killed (U := X) (F := F) hs
  exact comparisonAb r hcart _ hN (CI.killedMap (DerivedCategory.Plus.singleFunctor _ 0) hk)

end Etale
end AlgebraicGeometry
