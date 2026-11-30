import New.LiteratureInputs.DyadicPrimeOrbit
import New.LiteratureInputs.DyadicSplitStabilizer

/-! # The literal DKSW unit theorem supplies the endpoint dyadic input
All coefficient, prime, and signed-label dictionaries are proved. No derived
Brumer–Stark predicate is assumed as an external axiom.
-/
noncomputable section
open scoped Classical
open New New.BrumerStark NumberField New.OddPart New.OddPart.SelmerLayer
open New.OddPart.RitterWeiss.Tate

namespace ERH.LiteratureInputs
private local instance : ThePrime 2 := @ThePrime.mk 2 ⟨Nat.prime_two⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
    [HasUnitSubStar E] (b : ℕ)
local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "Q" => RibetLayerQuotient 2 E b
private local instance : Algebra F H := layerBaseAlgebra b
private local instance : IsGalois F H := isGalois_layer_over_real (ℓ := 2) (E := E) b
private local instance : @IsScalarTower F H Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq (R := F) (S := H) (A := Ω) fun _ ↦ rfl

/-- The exact literal unit theorem implies the endpoint statement on the same CM layer. -/
theorem brumerStarkStatement_of_dkswDyadicUnits
    (hUnit : ERHLiteratureInputs.DKSWDyadicUnits E b) : BrumerStarkStatement 2 E b := by
  intro η hη q q₀ hq₁ hq₂ hqchar z hz
  obtain ⟨θ, hθ⟩ := exists_stickelbergerInt hη hq₁ hq₂ hqchar hz
  refine ⟨θ, hθ, ?_⟩
  intro A p hA hηp hpq hFrob
  have hp : (2 : 𝓞 F) ∉ p.asIdeal := fun h ↦ hηp (hη.apply_of_dvd p h)
  obtain ⟨P, hAP, hP⟩ := hA.exists_above (L := H)
  have hsplit : ∀ g : Q, layerQuotientRestriction 2 E b g • P = P → g = 1 :=
    ERHLiteratureInputs.layerQuotient_eq_one_of_smul_eq_of_isFrob_layerKer
      b hp hA hFrob hAP
  obtain ⟨x, hoff, horbit⟩ := exists_unit_with_original_orbit_coefficients
    b hUnit hη hq₁ hq₂ hqchar hz hθ p hp hpq P hP hsplit
  refine ⟨x, fun u ↦ original_divisor_of_orbit_coefficients b hAP hsplit θ x ?_ horbit u⟩
  intro u hu
  exact hoff u (hP ▸ hu)

end ERH.LiteratureInputs
