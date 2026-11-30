import New.Congruences.FirstOrder.DyadicEvenVanishing
import New.Congruences.FirstOrder.RibetLayerEuler

/-! # All-character readings of the actual dyadic Stickelberger coefficients

The nontrivial-character formula is already proved upstream. We add the trivial
character using the actual dyadic depleted Euler factor, and transport every finite
complex character through the existing exact rational-angle character. No L-value
matching hypothesis is added. Field/prime conditions for the literal DKSW unit
existence theorem remain separate from this analytic dictionary.
-/

noncomputable section
open scoped Classical
open New New.BrumerStark NumberField New.OddPart New.OddPart.SelmerLayer

namespace ERH.LiteratureInputs
private local instance : ThePrime 2 := @ThePrime.mk 2 ⟨Nat.prime_two⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
    (b : ℕ)
local notation "F" => maximalRealSubfield E
local notation "U" => layerPlusSubgroup 2 E b
local notation "Q" => RibetLayerQuotient 2 E b
local instance : Finite Q := (layerPlusSubgroup 2 E b).toSubgroup.quotient_finite_of_isOpen (layerPlusSubgroup 2 E b).isOpen'
local instance : Fintype Q := Fintype.ofFinite _

/-- Every finite-prime Euler value of the trivial layer character is one. -/
theorem layer_trivial_artin_prime (v : FinPlace F) :
    QZChar.artinHeckeChar (pullbackQZChar U (1 : Q →* Multiplicative QZ)) v.asIdeal = 1 := by
  have hunr : inertiaGroup Gal(Ω/F) (placeOver v) ≤
      QZChar.ker (pullbackQZChar U (1 : Q →* Multiplicative QZ)) := by
    intro σ _
    rw [QZChar.mem_ker_iff, ← ofAdd_eq_one, ← QZChar.toHom_apply,
      pullbackQZChar_apply, MonoidHom.one_apply]
  obtain ⟨σ, hσ⟩ := v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)
  rw [QZChar.artinHeckeChar_prime_of_unramified _ hunr hσ, pullbackQZChar_apply,
    MonoidHom.one_apply]
  simp

variable {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol 2 E η)
    (S : Finset (FinPlace (maximalRealSubfield E))) (hS : ∀ v : FinPlace (maximalRealSubfield E), v ∈ S ↔ η v.asIdeal = 0)
    {q : FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (2 ^ b))ˣ × ℤˣ}
    (hq₁ : (q₀.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b)))
    (hq₂ : (q₀.2 : ℤ) = η q.asIdeal)
    {z : (ZMod (2 ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ t, IsDirichletValue (classCoeff 2 η b t) 0 (z t))
    {θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ t, (θ t : ℂ) = z t - (q.q : ℂ) * z (t * q₀⁻¹))

include hη hS hq₁ hq₂ hz hθ

/-- The original depleted/smoothed reading identity for ALL characters,
including the trivial character. -/
theorem dyadic_theta_all_qz_readings (ψ : Q →* Multiplicative QZ) :
    (∑ g : Q, (qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb 2 E b g) : ℂ)) =
      layerEulerReading 2 E b q S ψ := by
  by_cases hψ : ψ = 1
  · subst ψ
    have hzero : layerEulerReading 2 E b q S (1 : Q →* Multiplicative QZ) = 0 := by
      have hp : (∏ v ∈ S,
          (1 - QZChar.artinHeckeChar (pullbackQZChar U (1 : Q →* Multiplicative QZ))
            v.asIdeal)) = 0 := by
        obtain ⟨v, hv⟩ := FinPlace.exists_natCast_mem F 2
        apply Finset.prod_eq_zero ((hS v).2 (hη.apply_of_dvd v hv))
        rw [layer_trivial_artin_prime]
        exact sub_self _
      simp only [layerEulerReading, hp, mul_zero, zero_mul]
    rw [hzero]
    simpa using DyadicEvenVanishing.sum_theta_eq_zero hη b S hS hq₁ hq₂ hz hθ
  · exact New.BrumerStark.sum_qzToComplex_mul_theta_eq
      hη b S hS hq₁ hq₂ hz hθ ψ hψ

/-- Exact complex-character version, using the already proved lift of every
finite complex character to rational angles. -/
theorem dyadic_theta_all_complex_readings (χ : Q →* ℂˣ) :
    (∑ g : Q, (χ g : ℂ) * (θ (layerPlusEmb 2 E b g) : ℂ)) =
      layerEulerReading 2 E b q S (rationalAngleCharacter χ) := by
  simpa only [rationalAngleCharacter_spec] using
    dyadic_theta_all_qz_readings b hη S hS hq₁ hq₂ hz hθ (rationalAngleCharacter χ)
end ERH.LiteratureInputs
