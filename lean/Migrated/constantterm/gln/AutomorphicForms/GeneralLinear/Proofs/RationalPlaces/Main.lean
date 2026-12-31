-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.EveryPlace.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory Polynomial
open scoped Classical ComplexConjugate NumberTheorySymbols

noncomputable section
namespace GeneralLinearForms.Proofs₂.RationalPlacesDescription

abbrev φ : 𝓞 ℚ ≃+* ℤ := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)

def e : Nat.Primes ≃ Pl ℚ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm

lemma gen (p : Nat.Primes) : Rat.HeightOneSpectrum.natGenerator (e p) = (p : ℕ) := by
  have : Rat.HeightOneSpectrum.primesEquiv (e p) = p := Equiv.apply_symm_apply _ p
  exact congrArg Subtype.val this

lemma absNorm_eq_natGenerator (v : Pl ℚ) : Ideal.absNorm v.asIdeal = Rat.HeightOneSpectrum.natGenerator v := by
  have e := Ideal.quotientEquiv v.asIdeal (Ideal.span {((Rat.HeightOneSpectrum.natGenerator v : ℕ) : ℤ)})
    (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) (by rw [Rat.HeightOneSpectrum.span_natGenerator]; rfl)
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr e.toEquiv,
    Nat.card_congr (Int.quotientSpanNatEquivZMod _).toEquiv, Nat.card_zmod]

lemma mem_iff (p : Nat.Primes) (a : 𝓞 ℚ) : a ∈ (e p).asIdeal ↔ ((p : ℕ) : ℤ) ∣ φ a := by
  rw [← Ideal.apply_mem_of_equiv_iff (f := φ), ← Rat.HeightOneSpectrum.span_natGenerator, gen,
    Ideal.mem_span_singleton]

theorem delta_places : ∃ E : Nat.Primes ≃ Pl ℚ, ∀ p,
    Ideal.absNorm (E p).asIdeal = p ∧ ((p : ℕ) : 𝓞 ℚ) ∈ (E p).asIdeal := by
  refine ⟨e, fun p => ⟨by rw [absNorm_eq_natGenerator, gen], ?_⟩⟩
  simpa only [mem_iff, map_natCast] using (dvd_refl ((p : ℕ) : ℤ))

end GeneralLinearForms.Proofs₂.RationalPlacesDescription
