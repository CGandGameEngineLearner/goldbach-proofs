/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.Defs
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.TensorColimits

import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.Pullback
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.UpperLowerStar.Monoidal
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.FiniteConstantModel
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.UpperLowerStar.InternalHom
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.ConstantFiniteDual

/-! # Local constancy of coefficient duals -/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {Λ : Type (u + 1)} [CommRing Λ] [IsNoetherianRing Λ]
variable {F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)}

/-- Over a Noetherian ring `Λ`, the coefficient dual `ihom F 𝟙` of a finite locally constant
sheaf `F` of `Λ`-modules is locally constant. -/
theorem IsFiniteLocallyConstantSheaf.ihom_unit_locallyConstant
    (hF : IsFiniteLocallyConstantSheaf F) :
    IsLocallyConstantSheaf ((ihom F).obj (𝟙_ _)) := by
  obtain ⟨d⟩ := hF.toIsLocallyConstantSheaf.nonempty_locallyConstantDatum
  let A := ModuleCat.{u + 1} Λ
  refine ⟨⟨⟨d.cover, fun i ↦ ?_⟩⟩⟩
  rw [isConstant_over_iff_upperStar]
  let f := d.cover.f i
  have : Etale f := d.cover.map_prop i
  have hc : ((Etale.upperStar A f).obj F).IsConstant (d.cover.X i).smallEtaleTopology :=
    (isConstant_over_iff_upperStar A (d.cover.etalePrecoverageToEtale i) F).mp
      (d.isConstant i)
  let := hF.toIsFiniteSheaf
  have hf := IsFiniteSheaf.upperStar f F
  obtain ⟨M, hM, ⟨eM⟩⟩ := exists_finite_constant_model _ hc hf
  let := hM
  have := Etale.isIso_ihomComparison_upperStar A f F
  let eH := asIso ((Functor.LaxMonoidal.ihomComparison
    (Etale.upperStar A f) F).app (𝟙_ _))
  obtain ⟨eD⟩ := nonempty_constant_finite_dual_iso (d.cover.X i) M
  exact Sheaf.isConstant_of_iso _
    (eH ≪≫ (ihom ((Etale.upperStar A f).obj F)).mapIso
        (Functor.Monoidal.εIso (Etale.upperStar A f)).symm ≪≫
      (MonoidalClosed.internalHom.mapIso eM.symm.op).app (𝟙_ _) ≪≫ eD)

end AlgebraicGeometry.Scheme
