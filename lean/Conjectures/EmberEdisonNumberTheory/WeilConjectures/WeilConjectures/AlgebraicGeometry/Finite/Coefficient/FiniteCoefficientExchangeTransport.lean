/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Ringed.RingedEtaleOriginWitness
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Finite.FiniteLevelRingedProEtaleBaseChange
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Finite.Coefficient.FiniteCoefficientSectionsExchange
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Finite.Coefficient.FiniteCoefficientSectionsOrigin
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.LowerShriekBaseChange

/-!
# Transport of finite coefficient exchange

This is the coefficient transport step for the finite-level proper base-change theorem.

## Implementation details

In `Scheme.finiteOriginToConstant_map_ambientExchange_isIso`, the identifications of the constant
ring with the coefficient rings transported from `Y` turn the exchange into the derived base
change map of pro-étale sheaves of `Λ`-modules
(`Scheme.isIso_proEtaleAmbientRingedExchange_app_of_finiteSection`), which is invertible because
the underlying sheaf of `Λ`-modules of `K` has bounded below étale origin
(`Scheme.plusEtaleOrigin_finiteSectionFunctor`).

## References

* Stacks Project, Tags 09C8, 09C9
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

variable {X' X Y' Y : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
  {f : X ⟶ Y} {g : Y' ⟶ Y}

/-- After restriction from the continuous-function coefficient presentation to the constant
coefficient presentation, the ambient finite exchange is invertible at a complex `K` with an
étale origin witness `W`, for arbitrary coefficient identifications. -/
theorem finiteOriginToConstant_map_ambientExchange_isIso
    (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]
    (sq : ChosenCartesianSquare g' f' f g) [IsProper f]
    (c_f : (proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj
      (finiteOriginFunctionRing Y Λ) ≅ finiteOriginFunctionRing X Λ)
    (c_g : (proEtaleSheafInverseImage g CommRingCat.{u + 1}).obj
      (finiteOriginFunctionRing Y Λ) ≅ finiteOriginFunctionRing Y' Λ)
    (c_g' : (proEtaleSheafInverseImage g' CommRingCat.{u + 1}).obj
      (finiteOriginFunctionRing X Λ) ≅ finiteOriginFunctionRing X' Λ)
    (c_f' : (proEtaleSheafInverseImage f' CommRingCat.{u + 1}).obj
      (finiteOriginFunctionRing Y' Λ) ≅ finiteOriginFunctionRing X' Λ)
    (hc : HEq
      (proEtaleRingCompositeCoefficients g' f (finiteOriginFunctionRing Y Λ)
        (finiteOriginFunctionRing X Λ) (finiteOriginFunctionRing X' Λ) c_f c_g')
      (proEtaleRingCompositeCoefficients f' g (finiteOriginFunctionRing Y Λ)
        (finiteOriginFunctionRing Y' Λ) (finiteOriginFunctionRing X' Λ) c_g c_f'))
    (K : DerivedCategory (proEtaleRingModules X (finiteOriginFunctionRing X Λ)))
    (W : FiniteEtaleOriginWitness X Λ K) :
    IsIso ((finiteOriginToConstant Y' Λ).map
      ((proEtaleAmbientRingedExchange sq (finiteOriginFunctionRing X Λ)
        (finiteOriginFunctionRing Y Λ) (finiteOriginFunctionRing X' Λ)
        (finiteOriginFunctionRing Y' Λ) c_f c_g c_g' c_f' hc).app K)) := by
  let eY := finiteOriginConstantIso Y Λ
  let eX := finiteSectionTransport Λ f c_f eY
  let eX' := finiteSectionTransport Λ g' c_g' eX
  have hf := finiteSectionTransport_compatible Λ f c_f eY
  have hg := finiteSectionTransport_compatible Λ g c_g eY
  have hg' := finiteSectionTransport_compatible Λ g' c_g' eX
  have hf' := FiniteSectionCompatible.of_comp hg
    (FiniteSectionCompatible.congr sq.w hc
      (hf.comp hg' : FiniteSectionCompatible Λ (g' ≫ f) _ eY eX'))
  have hsq : IsPullback g' f' f g :=
    IsPullback.of_iso_pullback sq.toCommSq sq.isoPullback sq.hom_fst sq.hom_snd
  have hK := ProEtale.isIso_derivedBaseChangeMap_app_of_isProper Λ hsq _
    (plusEtaleOrigin_finiteSectionFunctor Λ eX K W)
  have := isIso_proEtaleAmbientRingedExchange_app_of_finiteSection Λ (sq := sq) hc hf hg hg'
    hf' K hK
  exact Functor.map_isIso _ _

end AlgebraicGeometry.Scheme
