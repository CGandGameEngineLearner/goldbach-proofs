/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Topology.AbelianOpenExtensionByZero
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Topology.AbelianOpenExtensionByZeroStalks
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Topology.Sheaves.Over

/-! # Integer extensions by zero embed in the constant integer sheaf

## References

* Stacks Project, Tag 02UX.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u
open CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TopCat

private noncomputable def integerRestrictionIso (X : TopCat.{u}) (U : Opens X) :
    (constantSheaf (Opens.grothendieckTopology ((Opens.toTopCat X).obj U))
      AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ≅
    TopCat.Sheaf.abelianOpenRestriction U
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))) := by
  let J := Opens.grothendieckTopology X
  let K := J.over U
  let A := AddCommGrpCat.{u}
  let M := AddCommGrpCat.of (ULift.{u} ℤ)
  let G := U.overEquivalence.inverse
  let e : constantSheaf K A ⋙ U.sheafEquivOver.functor ≅
      constantSheaf (Opens.grothendieckTopology U) A :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (Functor.const (Over U)ᵒᵖ)
        ((G.pushforwardContinuousSheafificationCompatibility A
          (Opens.grothendieckTopology U) K).symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.constCompWhiskeringLeftIso _ G.op)
        (presheafToSheaf (Opens.grothendieckTopology U) A)
  exact (e.app M).symm ≪≫ U.sheafEquivOver.functor.mapIso
    ((J.overPullbackConstantSheafIso A U).app M).symm

/-- The integer extension by zero on any open embeds in the constant integer sheaf. -/
theorem abelianIntegerExtension_exists_mono (X : TopCat.{u}) (U : Opens X) :
    ∃ ι : (TopCat.Sheaf.abelianOpenExtensionByZero U).obj
      ((constantSheaf (Opens.grothendieckTopology ((Opens.toTopCat X).obj U))
        AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) ⟶
      (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)), Mono ι := by
  classical
  let C := (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))
  let e := integerRestrictionIso X U
  let ε := TopCat.Sheaf.abelianOpenCounit U C
  have hε : Mono ε := by
    apply (TopCat.Presheaf.mono_iff_stalk_mono ε).2
    intro x
    obtain ⟨a, _, _, hout, hεst⟩ := TopCat.Sheaf.abelianOpenExtensionByZero_stalks X U
    by_cases hx : x ∈ U
    · obtain ⟨r, _, hr⟩ := hεst C ⟨x, hx⟩
      have hcomp : Mono ((a ⟨x, hx⟩ (TopCat.Sheaf.abelianOpenRestriction U C)).hom ≫
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ε.hom) := by
        rw [hr]
        infer_instance
      let _ := hcomp
      rw [← mono_comp_iff_of_isIso
        (a ⟨x, hx⟩ (TopCat.Sheaf.abelianOpenRestriction U C)).hom]
      exact hcomp
    · exact mono_of_source_iso_zero _
        (hout (TopCat.Sheaf.abelianOpenRestriction U C) x hx).isoZero
  let _ := hε
  refine ⟨(TopCat.Sheaf.abelianOpenExtensionByZero U).map e.hom ≫ ε, ?_⟩
  infer_instance

end TopCat
