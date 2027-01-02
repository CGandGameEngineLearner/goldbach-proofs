-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Mathlib
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.IntegralOfDomainStalks
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkRegular
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.RegularRings.IsDomain
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_geometricallyIntegral_of_smooth_of_geometricallyConnected
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SmoothConnectedIntegral

theorem isIntegral_of_smooth_of_connectedSpace {K : Type u} [Field K] {X : Scheme.{u}}
    (t : X ⟶ Spec (CommRingCat.of K)) [Smooth t] [ConnectedSpace X] : IsIntegral X := by
  haveI : LocallyOfFiniteType t := inferInstance
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian t
  exact AlgebraicGeometry.isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk
    X fun x => by
      haveI := AlgebraicGeometry.Smooth.isRegularLocalRing_stalk (f := t) x
      exact IsRegularLocalRing.isDomain _

end SmoothConnectedIntegral

open SmoothConnectedIntegral in
theorem solution
    {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] [GeometricallyConnected f] :
    GeometricallyIntegral f := by
  refine ⟨fun K _ y Z fst snd h => ?_⟩
  haveI : Smooth (pullback.snd f y) := MorphismProperty.pullback_snd (P := @Smooth) _ _ ‹_›
  haveI : ConnectedSpace ↥(pullback f y) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (pullback.snd f y)
  haveI : IsIntegral (pullback f y) := isIntegral_of_smooth_of_connectedSpace (pullback.snd f y)
  exact IsIntegral.of_isIso h.isoPullback.inv

end S_AlgebraicGeometry_geometricallyIntegral_of_smooth_of_geometricallyConnected
end FermatProofs
end
section
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.geometricallyIntegral_of_smooth_of_geometricallyConnected
    {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] [GeometricallyConnected f] :
    GeometricallyIntegral f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_geometricallyIntegral_of_smooth_of_geometricallyConnected.solution
end
