import New.Colmez.KeyLemmaOfApproximation

/-!
# Lemma 6.1 of Yuan–Zhang with the complex conjugate of `ρ∞`

In this development the real additive character is `e^{-2πi t}`, so the standard Gaussian has
weight `-m` under the rotations and the approximation (6.2.1) of a pseudo-theta series holds with
the complex conjugate of `ρ∞ δ` (`RealStandardValue.lean`). `keyLemma_of_approximation_conj` is
`ERH.Colmez.keyLemma_of_approximation` for that form of the approximation, with real sign
functions; it is obtained by applying the lemma to the complex conjugates of all the functions.
-/

noncomputable section

namespace ERH.Colmez

open NumberField IsDedekindDomain Topology Matrix Complex

open scoped ComplexConjugate

variable (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-- **Lemma 6.1 of Yuan–Zhang, given (6.2.1) with `conj (ρ∞ δ)` for each term.** -/
theorem keyLemma_of_approximation_conj (S : Finset (HeightOneSpectrum (𝓞 K)))
    (U : ∀ v : HeightOneSpectrum (𝓞 K), Set (GL (Fin 2) (v.adicCompletion K)))
    (hU : ∀ v ∈ S, U v ∈ 𝓝 1) {ι : Type*} [Fintype ι] {n : ℕ} (k₁ k₀ : ι → Fin (n + 1))
    (A θ₁ θ₀ : ι → GL (Fin 2) (AdeleRing (𝓞 K) K) → ℂ)
    (f : GL (Fin 2) (AdeleRing (𝓞 K) K) → ℂ)
    (c : Fin (n + 1) → GL (Fin 2) (AdeleRing (𝓞 K) K) → ℂ)
    (hf_cont : Continuous f)
    (hf_aut : ∀ γ ∈ rationalGL K (Fin 2), ∀ g, f (γ * g) = f g)
    (hθ₁_cont : ∀ ℓ, Continuous (θ₁ ℓ))
    (hθ₁_aut : ∀ ℓ, ∀ γ ∈ rationalGL K (Fin 2), ∀ g, θ₁ ℓ (γ * g) = θ₁ ℓ g)
    (hθ₀_cont : ∀ ℓ, Continuous (θ₀ ℓ))
    (hθ₀_aut : ∀ ℓ, ∀ γ ∈ rationalGL K (Fin 2), ∀ g, θ₀ ℓ (γ * g) = θ₀ ℓ g)
    (hc_zero : ∀ g, c 0 g = 1) (hc_ne : ∀ k g, c k g ≠ 0)
    (hc_real : ∀ k g, conj (c k g) = c k g)
    (hc_inv : ∀ k (g κ : GL (Fin 2) (AdeleRing (𝓞 K) K)),
      (∀ v : HeightOneSpectrum (𝓞 K), IsIntegralGL (evalFiniteGL K v κ)) → c k (g * κ) = c k g)
    (hsum : ∀ g, f g = ∑ ℓ, A ℓ g)
    (happrox : ∀ ℓ (g : GL (Fin 2) (AdeleRing (𝓞 K) K)), (∀ v ∈ S, evalFiniteGL K v g ∈ U v) →
      A ℓ g = conj (adelicRhoDelta K g) ^ (k₁ ℓ : ℕ) * (c (k₁ ℓ) g * θ₁ ℓ g) -
        conj (adelicRhoDelta K g) ^ (k₀ ℓ : ℕ) * (c (k₀ ℓ) g * θ₀ ℓ g)) :
    (∀ g, f g = ∑ ℓ with k₁ ℓ = 0, θ₁ ℓ g - ∑ ℓ with k₀ ℓ = 0, θ₀ ℓ g) ∧
      ∀ k : Fin (n + 1), k ≠ 0 → ∀ g,
        ∑ ℓ with k₁ ℓ = k, θ₁ ℓ g - ∑ ℓ with k₀ ℓ = k, θ₀ ℓ g = 0 := by
  have hcont : ∀ F : GL (Fin 2) (AdeleRing (𝓞 K) K) → ℂ, Continuous F →
      Continuous fun g ↦ conj (F g) := fun F hF ↦ Complex.continuous_conj.comp hF
  obtain ⟨h1, h2⟩ := keyLemma_of_approximation K S U hU k₁ k₀
    (fun ℓ g ↦ conj (A ℓ g)) (fun ℓ g ↦ conj (θ₁ ℓ g)) (fun ℓ g ↦ conj (θ₀ ℓ g))
    (fun g ↦ conj (f g)) c (hcont f hf_cont)
    (fun γ hγ g ↦ by rw [hf_aut γ hγ g])
    (fun ℓ ↦ hcont _ (hθ₁_cont ℓ)) (fun ℓ γ hγ g ↦ by rw [hθ₁_aut ℓ γ hγ g])
    (fun ℓ ↦ hcont _ (hθ₀_cont ℓ)) (fun ℓ γ hγ g ↦ by rw [hθ₀_aut ℓ γ hγ g])
    hc_zero hc_ne hc_inv
    (fun g ↦ by rw [hsum g, map_sum])
    (fun ℓ g hg ↦ by
      rw [happrox ℓ g hg, map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
        Complex.conj_conj, hc_real, hc_real])
  refine ⟨fun g ↦ ?_, fun k hk g ↦ ?_⟩
  · have h := congrArg conj (h1 g)
    rw [Complex.conj_conj, map_sub, map_sum, map_sum] at h
    simpa only [Complex.conj_conj] using h
  · have h := congrArg conj (h2 k hk g)
    rw [map_sub, map_sum, map_sum, map_zero] at h
    simpa only [Complex.conj_conj] using h

end ERH.Colmez
