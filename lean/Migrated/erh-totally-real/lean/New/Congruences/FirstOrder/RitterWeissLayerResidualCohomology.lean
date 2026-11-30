import New.Congruences.FirstOrder.RitterWeissLayerMarkedCover
import New.Congruences.FirstOrder.RitterWeissResidualCohomology
import New.Congruences.FirstOrder.RitterWeissLayerRoster

/-! # Residual cohomology on the arithmetic dyadic tower -/

noncomputable section
namespace New.OddPart.RitterWeiss.Tate

open NumberField New.BrumerStark
open scoped NumberField.AdeleRing
attribute [local instance] layerRosterDyadicPrime layerRosterBaseAlgebra
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
variable (b : ℕ) (q : FinPlace (maximalRealSubfield E))
local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "G" => H ≃ₐ[F] H
local notation "B" => dyadicPlaces (E := E) b
local notation "T" => layerPlacesAbove 2 E b q
private local instance : IsGalois F H := isGalois_layer_over_real (ℓ := 2) (E := E) b

/-- All residual factors in the original square have vanishing H¹ and H²
on the Sylow. The tower supplies the ramification hypothesis at every
depth, for every smoothing prime. -/
theorem layer_residual_vanishing [New.HasUnitSubStar E] (P : Sylow 2 G) :
    RestrictionH1H2 P.toSubgroup (residualRep («F» := F) (layerRosterResidualUnits (E := E) b q)
      Finset.univ (layerRosterResidualUnits_stable (E := E) b q) (fun _ _ _ ↦ Finset.mem_univ _)).asModule := by
  have off (w : FinPlace H) (hw : w ∉ B) : w ∉ New.placesDividing H 2 := by
    rwa [← dyadicPlaces_coe]
  exact residual_h1_h2 B T (dyadicPlaces_stable (E := E) b) (layerSmoothing_stable (E := E) b q)
    P.toSubgroup P.isPGroup (fun w _ hw ↦ off w hw)
    (fun w hw _ ↦ layer_ramificationIdx_eq_one (E := E) (p := 2) b w (off w hw))

end New.OddPart.RitterWeiss.Tate
