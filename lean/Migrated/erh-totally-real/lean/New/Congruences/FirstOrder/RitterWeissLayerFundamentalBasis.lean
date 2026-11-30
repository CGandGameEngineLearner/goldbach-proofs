import New.Congruences.FirstOrder.RitterWeissLayerLocalUpper
import New.Congruences.FirstOrder.RitterWeissCanonicalDeterminant

/-! # The square presentation on the physical parameter tower

The normalized representatives agree with the receiver’s global and local
cocycles. The restricted upper terms supply both cohomological inputs on
the chosen auxiliary roster. -/

noncomputable section
namespace New.OddPart.RitterWeiss.Tate
open NumberField New.BrumerStark LinearMap
open scoped MonoidAlgebra DiscreteCoefficients Classical NumberField.AdeleRing

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
attribute [local instance] layerRosterDyadicPrime
local notation "realBase" => maximalRealSubfield E
attribute [local instance] layerRosterBaseAlgebra
variable (b : ℕ)
local notation "H" => layerField 2 E b
local notation "G" => H ≃ₐ[realBase] H
local notation "c" => layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
local notation "dyadic" => dyadicPlaces (E := E) b
local notation "arch" => (Finset.univ : Finset (InfinitePlace H))
local notation "i₀" => (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b) (Finset.mem_univ _) : arch) : dyadic ⊕ arch)
local notation "S" => orbitDecomposition (F := realBase) dyadic arch i₀
local notation "emb" => orbitEmbedding (F := realBase) dyadic arch i₀
local notation "J" => exceptionalOrbits (F := realBase) dyadic arch
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ

private local instance canonicalDeterminantGalois : IsGalois realBase H := isGalois_layer_over_real (ℓ := 2) (E := E) b

local notation "α" => New.globalFundamentalClass realBase H
local notation "ha" => fundamentalClass_compatibleAt (F := realBase) (K := H)
variable (q : FinPlace (maximalRealSubfield E))
local notation "localClass" => layerFundamentalLocal (E := E) b
local notation "globalClass" => formationGlobalCocycle α
local notation "comparison" => layerFundamentalCompatible (E := E) b α ha
local notation "ray" => layerPlacesAbove 2 E b q
local notation "old" => localGlobalSquare globalClass S localClass emb comparison (layerResidualCoefficient (E := E) b q)
local notation "idx" => {j : J // j ≠ orbitOf (F := realBase) dyadic arch i₀}
attribute [local instance] layerRosterOldUpperAdd layerRosterOldUpperModule
attribute [local instance] layerRosterOldLowerAdd layerRosterOldLowerModule
attribute [local instance] layerRosterCommGroup
/-- A single auxiliary roster, away from the excluded primes, computes the
Fitting ideal in the dyadic minus ring of the original module. -/
theorem exists_layer_square_presentation [New.HasUnitSubStar E] (hq : (2 : 𝓞 realBase) ∉ q.asIdeal)
    {η : Ideal (𝓞 realBase) →* ℤ} (hη : IsRelSymbol 2 E η) (hηq : η q.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ q.asIdeal → Module.finrank ℚ realBase + 1 < r)
    (P : Sylow 2 G)
    (excluded : Finset (FinPlace H)) :
    ∃ (m : ℕ) (w : Fin m → FinPlace H)
      (hw : ∀ i, w i ∉ ((dyadic : Set (FinPlace H)) ∪ ray) ∪ (excluded : Set _) ∧
        Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal),
      Function.Injective (fun i ↦ Quotient.mk (MulAction.orbitRel G (FinPlace H)) (w i)) ∧
      HasFormationDeterminant (E := E) b α ha q w (fun i ↦ (hw i).2) :=
  exists_layer_canonical_determinant (E := E) b q hq hη hηq hchar P
    (layer_canonical_local_vanishing (E := E) b q P) excluded

section Parameters

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (params : New.Parameters k) (s n : ℕ)
local notation "Eₛ" => params.E s
local notation "Fₛ" => maximalRealSubfield Eₛ
local notation "Kₙ" => layerField 2 Eₛ n
local notation "φ" => New.globalFundamentalClass Fₛ Kₙ

/-- The exact smoothing hypotheses of the dyadic receiver already
ensure the existence of the based kernel presentation at every stage. -/
theorem stage_smoothing_square_presentation
    {η : Ideal (𝓞 Fₛ) →* ℤ} (hη : IsRelSymbol 2 Eₛ η)
    (v : FinPlace Fₛ) (sign : ℤˣ) (hsign : (sign : ℤ) = η v.asIdeal)
    (hr : ∀ r : ℕ, r.Prime → (r : 𝓞 Fₛ) ∈ v.asIdeal → Module.finrank ℚ Fₛ + 1 < r)
    (excluded : Finset (FinPlace Kₙ)) :
    ∃ (m : ℕ) (w : Fin m → FinPlace Kₙ)
      (hw : ∀ i, w i ∉ ((dyadicPlaces (E := Eₛ) n : Set (FinPlace Kₙ)) ∪
        layerPlacesAbove 2 Eₛ n v) ∪ (excluded : Set _) ∧ Algebra.IsUnramifiedAt (𝓞 Fₛ) (w i).asIdeal),
      Function.Injective (fun i ↦ Quotient.mk (MulAction.orbitRel (Kₙ ≃ₐ[Fₛ] Kₙ) (FinPlace Kₙ)) (w i)) ∧
      HasFormationDeterminant (E := Eₛ) n φ (fundamentalClass_compatibleAt (F := Fₛ) (K := Kₙ)) v w
        (fun i ↦ (hw i).2) := by
  have hv : (2 : 𝓞 Fₛ) ∉ v.asIdeal := by
    intro h
    have hbound := hr 2 Nat.prime_two (by simpa using h)
    have hd : 0 < Module.finrank ℚ Fₛ := Module.finrank_pos
    omega
  exact exists_layer_square_presentation (E := Eₛ) n v hv hη (hsign ▸ sign.ne_zero) hr
    (Classical.choice (inferInstance : Nonempty (Sylow 2 (Kₙ ≃ₐ[Fₛ] Kₙ)))) excluded

end Parameters

end New.OddPart.RitterWeiss.Tate
