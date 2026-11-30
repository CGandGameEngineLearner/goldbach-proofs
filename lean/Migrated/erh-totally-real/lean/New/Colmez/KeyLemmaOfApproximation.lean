
import New.Colmez.KeyLemmaTwisted

/-!
# Lemma 6.1 of Yuan–Zhang, given the approximation (6.2.1) of each term

Source: X. Yuan, S. Zhang, *On the averaged Colmez conjecture*, Ann. of Math. 187 (2018), Lemma 6.1
(§6.3): if a finite sum `f = ∑ ℓ, A_ℓ` of non-singular pseudo-theta series is automorphic, then

(1) `f = ∑_{ℓ ∈ L_{0,1}} θ_{A_ℓ,1}` and (2) `∑_{ℓ ∈ L_{k,1}} θ_{A_ℓ,1} - ∑_{ℓ ∈ L_{k,0}} θ_{A_ℓ,0} = 0`
for `k > 0`.

`keyLemma_of_approximation` proves this on `GL₂(𝔸_K)`, `K` totally real, for abstract data:
functions `A ℓ`, automorphic (continuous, left `GL₂(K)`-invariant) functions `θ₁ ℓ`, `θ₀ ℓ`,
exponents `k₁ ℓ`, `k₀ ℓ` (the numbers `(dim V - dim V₁)/2`, `(dim V - dim V₀)/2`), and the
approximation

  `A ℓ g = (ρ∞δ)(g)^(k₁ ℓ) c_{k₁ ℓ}(g) θ₁ ℓ g - (ρ∞δ)(g)^(k₀ ℓ) c_{k₀ ℓ}(g) θ₀ ℓ g`

for `g` with components in `U v` at `v ∈ S` — the identity (6.2.1), with the sign functions `c_k`
(nowhere zero, right `GL₂(O_v)`-invariant, `c₀ = 1`) that account for the quadratic characters
of the quadratic spaces (see `KeyLemmaTwisted.lean`); the sign is assumed to depend only on the
exponent, as in the application of the source. The conclusion at `k = 0` contains the inner theta
series with `k₀ ℓ = 0` (none in the source, where `V₀ ≠ V`).

So the whole of Lemma 6.1 is reduced to (6.2.1) for each pseudo-theta series, which is the
statement about the Weil representation that is not yet built.
-/

noncomputable section

namespace ERH.Colmez

open NumberField IsDedekindDomain Topology Matrix Complex

variable (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-- **Lemma 6.1 of Yuan–Zhang, given (6.2.1) for each term.** -/
theorem keyLemma_of_approximation (S : Finset (HeightOneSpectrum (𝓞 K)))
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
    (hc_inv : ∀ k (g κ : GL (Fin 2) (AdeleRing (𝓞 K) K)),
      (∀ v : HeightOneSpectrum (𝓞 K), IsIntegralGL (evalFiniteGL K v κ)) → c k (g * κ) = c k g)
    (hsum : ∀ g, f g = ∑ ℓ, A ℓ g)
    (happrox : ∀ ℓ (g : GL (Fin 2) (AdeleRing (𝓞 K) K)), (∀ v ∈ S, evalFiniteGL K v g ∈ U v) →
      A ℓ g = adelicRhoDelta K g ^ (k₁ ℓ : ℕ) * (c (k₁ ℓ) g * θ₁ ℓ g) -
        adelicRhoDelta K g ^ (k₀ ℓ : ℕ) * (c (k₀ ℓ) g * θ₀ ℓ g)) :
    (∀ g, f g = ∑ ℓ with k₁ ℓ = 0, θ₁ ℓ g - ∑ ℓ with k₀ ℓ = 0, θ₀ ℓ g) ∧
      ∀ k : Fin (n + 1), k ≠ 0 → ∀ g,
        ∑ ℓ with k₁ ℓ = k, θ₁ ℓ g - ∑ ℓ with k₀ ℓ = k, θ₀ ℓ g = 0 := by
  classical
  -- the automorphic forms `f_k` of (6.3.1)
  set F : Fin (n + 1) → GL (Fin 2) (AdeleRing (𝓞 K) K) → ℂ := fun k g ↦
    (if k = 0 then f g else 0) -
      (∑ ℓ with k₁ ℓ = k, θ₁ ℓ g - ∑ ℓ with k₀ ℓ = k, θ₀ ℓ g) with hF
  have hF_cont : ∀ k, Continuous (F k) := by
    intro k
    refine Continuous.sub ?_ ((continuous_finsetSum _ fun ℓ _ ↦ hθ₁_cont ℓ).sub
      (continuous_finsetSum _ fun ℓ _ ↦ hθ₀_cont ℓ))
    by_cases hk : k = 0
    · simpa [hk] using hf_cont
    · simpa [hk] using continuous_const
  have hF_aut : ∀ k, ∀ γ ∈ rationalGL K (Fin 2), ∀ g, F k (γ * g) = F k g := by
    intro k γ hγ g
    simp only [hF, hf_aut γ hγ g, hθ₁_aut _ γ hγ g, hθ₀_aut _ γ hγ g]
  have hfiber (u : ℂ) (kk : ι → Fin (n + 1)) (θ : ι → ℂ) (cc : Fin (n + 1) → ℂ) :
      ∑ k : Fin (n + 1), u ^ (k : ℕ) * (cc k * ∑ ℓ with kk ℓ = k, θ ℓ) =
        ∑ ℓ, u ^ (kk ℓ : ℕ) * (cc (kk ℓ) * θ ℓ) := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset ι) kk
      (fun ℓ ↦ u ^ (kk ℓ : ℕ) * (cc (kk ℓ) * θ ℓ))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [(Finset.mem_filter.1 hℓ).2]
  have hrel : ∀ g : GL (Fin 2) (AdeleRing (𝓞 K) K), (∀ v ∈ S, evalFiniteGL K v g ∈ U v) →
      ∑ k : Fin (n + 1), adelicRhoDelta K g ^ (k : ℕ) * (c k g * F k g) = 0 := by
    intro g hg
    have h1 : ∑ k : Fin (n + 1), adelicRhoDelta K g ^ (k : ℕ) *
        (c k g * (if k = 0 then f g else 0)) = f g := by
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp [hc_zero g]
      · intro k _ hk
        simp [hk]
      · intro h0
        exact absurd (Finset.mem_univ _) h0
    have h2 := hfiber (adelicRhoDelta K g) k₁ (fun ℓ ↦ θ₁ ℓ g) (fun k ↦ c k g)
    have h3 := hfiber (adelicRhoDelta K g) k₀ (fun ℓ ↦ θ₀ ℓ g) (fun k ↦ c k g)
    have h4 : ∑ k : Fin (n + 1), adelicRhoDelta K g ^ (k : ℕ) * (c k g * F k g) =
        ∑ k : Fin (n + 1), adelicRhoDelta K g ^ (k : ℕ) * (c k g * (if k = 0 then f g else 0)) -
          (∑ k : Fin (n + 1), adelicRhoDelta K g ^ (k : ℕ) *
              (c k g * ∑ ℓ with k₁ ℓ = k, θ₁ ℓ g) -
            ∑ k : Fin (n + 1), adelicRhoDelta K g ^ (k : ℕ) *
              (c k g * ∑ ℓ with k₀ ℓ = k, θ₀ ℓ g)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [hF]
      ring
    rw [h4, h1, h2, h3, hsum g, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun ℓ _ ↦ by rw [happrox ℓ g hg, sub_self]
  have hzero := eq_zero_of_automorphic_of_adelic_twisted_relation K S U hU F c hF_cont hF_aut
    hc_ne hc_inv hrel
  refine ⟨fun g ↦ ?_, fun k hk g ↦ ?_⟩
  · have h := congrFun (hzero 0) g
    simp only [hF, ↓reduceIte, Pi.zero_apply] at h
    exact sub_eq_zero.1 h
  · have h := congrFun (hzero k) g
    simp only [hF, hk, ↓reduceIte, Pi.zero_apply, zero_sub, neg_eq_zero] at h
    exact h

end ERH.Colmez
