import New.Congruences.FirstOrder.StrongBrumerStarkOfRayClass

/-!
# Explicit arithmetic bridges for literature inputs

This module introduces NO axioms. The two predicates below are derived layer
specializations, NOT verbatim published theorem statements. In particular,
`RayClassFittingSpecialization` is not to be cited as DK Theorem 1.3 without the
additional arithmetic and group-ring dictionary recorded in the accompanying audit.
The published theorem is about the contragredient dual of the actual ray class
module over the minus group ring; this predicate uses its finite-depth polynomial
presentation. `LayerUnitSpecialization` omits conditions from DKSW Theorem 1.1
and uses the project-specific analytic class labels.

The proofs here isolate the already formalized part of the bridge. The private
conditional project must keep the literature-to-specialization obligations visible.
-/

open New NumberField Polynomial New.OddPart

namespace ERH.LiteratureInputs

/-- Derived odd-prime ray-class Fitting specialization. This is an explicit
bridge obligation, not a literature axiom. -/
def RayClassFittingSpecialization (ℓ : ℕ) [New.ThePrime ℓ]
    (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (b : ℕ) : Prop :=
  ℓ ≠ 2 → ∀ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ, IsRelSymbol ℓ E η →
      ∀ (𝔮 : FinPlace (maximalRealSubfield E)) (q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ),
        (((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b))) →
        (((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal) →
        (∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
          Module.finrank ℚ (maximalRealSubfield E) + 1 < r) →
      ∀ (h𝔮 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal)
        (z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ), (∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z p)) →
      ∀ (θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ),
        (∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹)) →
      ∀ B₀ : ℕ, ∃ B, B₀ ≤ B ∧
        ∀ (g : Gal(New.Ω / E)) (m : ℕ), 0 < m →
          (∀ x : Gal(New.Ω / E), ∃ i : ℕ, (g ^ i)⁻¹ * x ∈ New.OddPart.layerKer ℓ E b) →
          (∀ i : ℕ, g ^ i ∈ New.OddPart.layerKer ℓ E b ↔ m ∣ i) →
          ∀ [Module.Finite (ℤ_[ℓ])[X]
            (Module.AEval' (rayClassDualMinusGal (O := ℤ_[ℓ]) (b := b) (B := B) h𝔮 g))],
          (∑ i : Fin m, C (((θ (layerClass ℓ E b (g ^ (i : ℕ)) false) -
              θ (layerClass ℓ E b (g ^ (i : ℕ)) true) : ℤ)) : ℤ_[ℓ]) * X ^ (i : ℕ) : (ℤ_[ℓ])[X]) ∈
            New.Selmer.fitt (ℤ_[ℓ])[X]
              (Module.AEval' (rayClassDualMinusGal (O := ℤ_[ℓ]) (b := b) (B := B) h𝔮 g)) ⊔
              Ideal.span {(X ^ m - 1 : (ℤ_[ℓ])[X])}

/-- The actual class-field and finite-presentation bridge is already proved. -/
theorem strongBrumerStark_of_rayClassFittingSpecialization
    {ℓ b : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω]
    (h : RayClassFittingSpecialization ℓ E b) :
    New.OddPart.StrongBrumerStarkStatement ℓ E b :=
  New.OddPart.StrongBrumerStarkStatement.of_fitt_rayClass h

/-- Derived dyadic unit/divisor specialization, with the source dictionary still
required. It is weaker than the full published unit theorem. -/
def LayerUnitSpecialization (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  ∀ (P : New.Parameters k) (s b : ℕ) [New.ThePrime 2],
    New.OddPart.BrumerStarkStatement 2 (P.E s) b

/-- Derived odd-prime specializations at the actual fields used by ERH. -/
def OddRayClassSpecializations (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  ∀ (P : New.Parameters k) (s ℓ : ℕ) [New.ThePrime ℓ], ℓ ≠ 2 → ∀ b : ℕ,
    RayClassFittingSpecialization ℓ (P.E s) b

/-- The dyadic principal-divisor to localized-annihilation bridge. -/
theorem dkswAtTwoInput_of_layerUnitSpecialization
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (h : LayerUnitSpecialization k) : ERH.DKSWAtTwoInput k :=
  fun P s b _ ↦ New.OddPart.localizedAnnihilation_of_brumerStark (h P s b)

/-- The odd-prime ray-class to endpoint bridge. -/
theorem oddInput_of_rayClassSpecializations
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (h : OddRayClassSpecializations k) : ERH.DasguptaKakdeOddInput k :=
  fun P s ℓ _ hℓ b ↦ strongBrumerStark_of_rayClassFittingSpecialization (h P s ℓ hℓ b)

/-- This theorem is conditional on the explicitly named derived specializations.
It does not assert that the missing literature dictionaries have been proved. -/
theorem integralBrumerStarkInput_of_layer_specializations
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (h₂ : LayerUnitSpecialization k) (hodd : OddRayClassSpecializations k) :
    ERH.IntegralBrumerStarkInput k :=
  ⟨dkswAtTwoInput_of_layerUnitSpecialization h₂,
    oddInput_of_rayClassSpecializations hodd⟩

end ERH.LiteratureInputs
