import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.OpenClosed.ClosedPullbackLimitsAb
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXZeroLimits
section
section
open CategoryTheory Limits AlgebraicGeometry Scheme
namespace GWXCompact
noncomputable section



set_option maxHeartbeats 1100000 in
private lemma reflects_joint {C D V W : Type*} [Category* C] [Category* D] [Category* V]
    [Category* W] (P : C ⥤ D) (R : D ⥤ V) (S : D ⥤ W)
    (h : ∀ {X Y : D} (f : X ⟶ Y), IsIso (R.map f) → IsIso (S.map f) → IsIso f)
    (J : Type*) [Category* J] [HasLimitsOfShape J D]
    [PreservesLimitsOfShape J R] [PreservesLimitsOfShape J S]
    [PreservesLimitsOfShape J (P ⋙ R)] [PreservesLimitsOfShape J (P ⋙ S)] :
    PreservesLimitsOfShape J P where
  preservesLimit {K} := ⟨fun {c} hc => ⟨by
    let a := (limit.isLimit (K ⋙ P)).liftConeMorphism (P.mapCone c)
    have h₁ : IsIso ((Cone.functoriality _ R).map a) :=
      (isLimitOfPreserves (P ⋙ R) hc).hom_isIso
        (isLimitOfPreserves R (limit.isLimit _)) _
    have h₂ : IsIso ((Cone.functoriality _ S).map a) :=
      (isLimitOfPreserves (P ⋙ S) hc).hom_isIso
        (isLimitOfPreserves S (limit.isLimit _)) _
    have ha : IsIso ((limit.isLimit (K ⋙ P)).lift (P.mapCone c)) := h a.hom ((Cone.forget _).map_isIso ((Cone.functoriality _ R).map a))
      ((Cone.forget _).map_isIso ((Cone.functoriality _ S).map a))
    exact IsLimit.ofPointIso (limit.isLimit (K ⋙ P))⟩⟩

open AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale
variable {X Z U : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
  (hij : IsCompl (Set.range i.base) (Set.range j.base))

omit [IsOpenImmersion j] in
include hij in
set_option maxHeartbeats 1100000 in
lemma jointAb {M N : Sheaf (ProEt.topology X) Ab.{1}} (f : M ⟶ N)
    (hi : IsIso ((i)^*[Ab.{1}].map f)) (hj : IsIso ((j)^*[Ab.{1}].map f)) : IsIso f := by
  let e := fun (Y : Scheme.{0}) => (sheafComposeUliftIntModuleToAb Y).inv
  have aux {Y : Scheme.{0}} (u : Y ⟶ X) (h : IsIso ((u)^*[Ab.{1}].map f)) :
      IsIso ((u)^*[ModuleCat.{1} (ULift.{1} ℤ)].map ((e X).map f)) := by
    have h' : IsIso (((u)^*[Ab.{1}] ⋙ e Y).map f) := by
      exact (e Y).map_isIso _
    exact (NatIso.isIso_map_iff (sheafComposeInverseCompUpperStarIso u) f).mpr h'
  have h₁ := aux i hi
  have h₂ := aux j hj
  have := isIso_of_isIso_upperStar_of_isCompl i j hij ((e X).map f)
  exact isIso_of_reflects_iso f (e X)



include hij in
set_option maxHeartbeats 1100000 in
theorem jShriekPreserves [CompactSpace X] [QuasiSeparatedSpace X] :
    PreservesLimitsOfSize.{1,1} ((j)_!open[Ab.{1}]) := by
  have hi := preservesLimitsOfSize_upperStar_ab_of_isCompl i j hij
  have hj : PreservesLimitsOfSize.{1,1} ((j)^*[Ab.{1}]) :=
    (openImmersionLowerShriekUpperStarAdjunction Ab.{1} j).rightAdjoint_preservesLimits
  have hzero : IsZero ((j)_!open[Ab.{1}] ⋙ (i)^*[Ab.{1}]) :=
    Functor.isZero _ fun M => isZero_upperStar_openImmersionLowerShriek Ab.{1} j i
      (Set.disjoint_iff_inter_eq_empty.mp hij.disjoint.symm) M
  have hzi : PreservesLimitsOfSize.{1,1} ((j)_!open[Ab.{1}] ⋙ (i)^*[Ab.{1}]) :=
    Functor.preservesLimitsOfSize_of_isZero _ hzero
  have hui : PreservesLimitsOfSize.{1,1} ((j)_!open[Ab.{1}] ⋙ (j)^*[Ab.{1}]) :=
    preservesLimits_of_natIso (asIso (openImmersionLowerShriekUpperStarAdjunction Ab.{1} j).unit)
  exact ⟨fun {J} _ => reflects_joint _ _ _ (jointAb i j hij) J⟩

end
end GWXCompact

end
end
