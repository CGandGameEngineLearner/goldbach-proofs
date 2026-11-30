import New.Congruences.FirstOrder.RibetLayerEuler
import New.Congruences.FirstOrder.RelSymbolUnramified

/-!
# DKSW Theorem 1.1 on the actual dyadic cyclotomic layers

Source: arXiv:2310.16399v1, Theorem 1.1, printed pp.3–4.
This is a specialization of the UNIT theorem, not an annihilation/Fitting axiom.
The base is the maximal real subfield of E; H is E(mu_(2^b)). `HasUnitSubStar`
ensures E/E+ is unramified at finite places, so S consists of infinity and primes
above 2. T is the singleton q with the paper's large-residue-characteristic
condition. Complete splitting is expressed by the trivial decomposition group
of the chosen prime. Q is canonically the actual finite Galois group, via
`layerQuotientRestriction` and `layerQuotientEquiv`.

All three conclusions of the paper are retained: absolute values away from p,
including complex embeddings; all character valuations; and T congruence.
At the trivial character the dyadic depleted factor is zero, so the primitive
pole-removal convention in `layerEulerReading` has no effect on this value at 0.
There are no free zeta coefficients, theta elements, modules or annihilation
conclusions in this statement. No axiom is declared here.
-/

noncomputable section
open scoped Classical
open New New.BrumerStark NumberField New.OddPart New.OddPart.SelmerLayer
open New.OddPart.RitterWeiss.Tate

namespace ERHLiteratureInputs
private local instance : ThePrime 2 := @ThePrime.mk 2 ⟨Nat.prime_two⟩
variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
    (b : ℕ)
local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "U" => layerPlusSubgroup 2 E b
local notation "Q" => RibetLayerQuotient 2 E b
local instance : Algebra F H := layerBaseAlgebra b
local instance : IsGalois F H := isGalois_layer_over_real (ℓ := 2) (E := E) b
local instance : Finite Q := (layerPlusSubgroup 2 E b).toSubgroup.quotient_finite_of_isOpen (layerPlusSubgroup 2 E b).isOpen'
local instance : Fintype Q := Fintype.ofFinite _

/-- DKSW's actual unit theorem restricted to the dyadic layers used by ERH.
Its hypotheses are source hypotheses; the required endpoint specialization
and its splitting/character dictionaries must be proved separately. -/
def DKSWDyadicUnits : Prop :=
  HasUnitSubStar E →
  ∀ (q : FinPlace F), (2 : 𝓞 F) ∉ q.asIdeal →
    (∀ r : ℕ, r.Prime → (r : 𝓞 F) ∈ q.asIdeal → Module.finrank ℚ F + 1 < r) →
  ∀ (p : FinPlace F), (2 : 𝓞 F) ∉ p.asIdeal → p ≠ q →
  ∀ (P : FinPlace H), P.below F = p →
    (∀ g : Q, layerQuotientRestriction 2 E b g • P = P → g = 1) →
  ∃ u : Hˣ,
    (∀ w : FinPlace H, w.below F ≠ p → w.valuation H (u : H) = 1) ∧
    (∀ φ : H →+* ℂ, ‖φ (u : H)‖ = 1) ∧
    (∀ χ : Q →* ℂˣ,
      (∑ g : Q, (χ g : ℂ) *
        (-(((layerQuotientRestriction 2 E b g⁻¹) • P).valuation H (u : H)).log : ℤ)) =
        layerEulerReading 2 E b q
          ((finite_natCast_mem (K := F) 2).toFinset) (rationalAngleCharacter χ)) ∧
    (∀ w : FinPlace H, w.below F = q → w.valuation H ((u : H) - 1) < 1)
end ERHLiteratureInputs
