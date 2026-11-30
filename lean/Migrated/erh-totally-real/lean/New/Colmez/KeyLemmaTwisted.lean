
import New.Colmez.AdelicKeyLemma

/-!
# The key lemma from (6.3.1) on, with coefficient functions (quadratic characters)

Source: X. Yuan, S. Zhang, *On the averaged Colmez conjecture*, Ann. of Math. 187 (2018), §6.2–§6.3.

The local identity before (6.2.1) in the source reads, for the standard Schwartz function `φ_w` at
a non-archimedean place `w` and `x ∈ V₁(F_w)`:
`r_V(g) φ_w(x, u) = δ_w(g)^((d - d₁)/2) r_{V₁}(g) φ_w(x, u)`. Since
`r_V(m(a)) φ(x, u) = χ_V(a) |a|^(d/2) φ(a x, u)` with the quadratic character `χ_V` of the
quadratic space, the right-hand side has to carry the factor `(χ_V χ_{V₁})_w(a)`, `a` the upper
left entry of the Iwasawa decomposition of `g` (it is `1` only when `χ_V = χ_{V₁}`; for `V` a
quaternion algebra and `V₁ = E` it is `η_w(a)`, which is `-1` at `a` a uniformiser of an inert
place). At the real places this factor is what `ρ∞` records. Hence (6.3.1) holds in the form

  `∑ k, (ρ∞ δ)(g)ᵏ ∑_χ ε_χ(g) f_{k,χ}(g) = 0`,

with functions `ε_χ` on `GL₂(𝔸)` with values `±1` that are right invariant under `GL₂(O_v)` at
the finite places. This file proves the conclusion of the proof for one such coefficient function
for each `k` (the case that occurs in the source's application, where for each `k` all terms
carry the same character):

* `eq_zero_of_automorphic_of_twisted_relation`: the abstract form;
* `eq_zero_of_automorphic_of_adelic_twisted_relation`: on `GL₂(𝔸_K)`, `K` totally real: if
  `∑ k, (ρ∞ δ)(g)ᵏ c_k(g) f_k(g) = 0` on `{g | g_v ∈ U v, v ∈ S}` with `c_k` nowhere zero and right
  invariant under the elements that are in `GL₂(O_v)` at every finite place, and the `f_k` are
  continuous and left `GL₂(K)`-invariant, then every `f_k` vanishes.
-/

noncomputable section

namespace ERH.Colmez

open NumberField IsDedekindDomain Topology Matrix Complex

/-- The abstract form of Lemma 6.1 from (6.3.1) on, with coefficient functions `c k` in the
relation which are not zero on `D` and take the same value at `γ g₀` as at `g₀` for the `γ` used. -/
theorem eq_zero_of_automorphic_of_twisted_relation {G : Type*} [Group G] [TopologicalSpace G]
    (Γ : Subgroup G) {n d : ℕ} (hd : 0 < d) (f c : Fin (n + 1) → G → ℂ)
    (hf_cont : ∀ k, Continuous (f k))
    (hf_aut : ∀ k, ∀ γ ∈ Γ, ∀ g, f k (γ * g) = f k g)
    (u : G → ℂ) (U : Set G)
    (hrel : ∀ g ∈ U, ∑ k : Fin (n + 1), u g ^ (k : ℕ) * (c k g * f k g) = 0)
    (D : Set G) (hD : Dense {g : G | ∃ γ ∈ Γ, ∃ g₀ ∈ D, g = γ * g₀})
    (hgN : ∀ g₀ ∈ D, ∃ (t : ℂ) (M : ℕ), t ≠ 0 ∧ 0 < M ∧ ∀ N : ℕ, M ∣ N →
      ∃ γ ∈ Γ, γ * g₀ ∈ U ∧ u (γ * g₀) = ((1 + (N : ℂ) * I)⁻¹) ^ d * t ∧
        ∀ k, c k (γ * g₀) = c k g₀)
    (hc : ∀ g₀ ∈ D, ∀ k, c k g₀ ≠ 0) :
    ∀ k, f k = 0 := by
  have hD0 : ∀ g₀ ∈ D, ∀ k, f k g₀ = 0 := by
    intro g₀ hg₀
    obtain ⟨t, M, ht, hM, hN⟩ := hgN g₀ hg₀
    have h0 := eq_zero_of_forall_sum_iwasawa_pow_mul_eq_zero hd hM ht
      (fun k ↦ c k g₀ * f k g₀) fun N hMN ↦ by
        obtain ⟨γ, hγ, hγU, hu, hcγ⟩ := hN N hMN
        have h := hrel (γ * g₀) hγU
        rw [hu] at h
        rw [← h]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hf_aut k γ hγ g₀, hcγ k, mul_pow]
    intro k
    have h1 : c k g₀ * f k g₀ = 0 := congrFun h0 k
    exact (mul_eq_zero.1 h1).resolve_left (hc g₀ hg₀ k)
  intro k
  refine Continuous.ext_on hD (hf_cont k) continuous_const ?_
  rintro g ⟨γ, hγ, g₀, hg₀, rfl⟩
  rw [hf_aut k γ hγ g₀, hD0 g₀ hg₀ k]
  rfl

variable (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-- **Lemma 6.1 of Yuan–Zhang from (6.3.1) to the end on `GL₂(𝔸_K)`, with coefficient functions.**
`K` totally real; `f₀, …, fₙ` continuous and left `GL₂(K)`-invariant; `c₀, …, cₙ` nowhere zero and
right invariant under every `κ` whose components at all finite places are in `GL₂(O_v)`; if
`∑ k, (ρ∞ δ)(g)ᵏ c_k(g) f_k(g) = 0` for all `g` with `g_v ∈ U v` (`v ∈ S`), then every `f_k`
vanishes. -/
theorem eq_zero_of_automorphic_of_adelic_twisted_relation
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (U : ∀ v : HeightOneSpectrum (𝓞 K), Set (GL (Fin 2) (v.adicCompletion K)))
    (hU : ∀ v ∈ S, U v ∈ 𝓝 1) {n : ℕ}
    (f c : Fin (n + 1) → GL (Fin 2) (AdeleRing (𝓞 K) K) → ℂ)
    (hf_cont : ∀ k, Continuous (f k))
    (hf_aut : ∀ k, ∀ γ ∈ rationalGL K (Fin 2), ∀ g, f k (γ * g) = f k g)
    (hc_ne : ∀ k g, c k g ≠ 0)
    (hc_inv : ∀ k (g κ : GL (Fin 2) (AdeleRing (𝓞 K) K)),
      (∀ v : HeightOneSpectrum (𝓞 K), IsIntegralGL (evalFiniteGL K v κ)) → c k (g * κ) = c k g)
    (hrel : ∀ g : GL (Fin 2) (AdeleRing (𝓞 K) K), (∀ v ∈ S, evalFiniteGL K v g ∈ U v) →
      ∑ k : Fin (n + 1), adelicRhoDelta K g ^ (k : ℕ) * (c k g * f k g) = 0) :
    ∀ k, f k = 0 := by
  have hd : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
  refine eq_zero_of_automorphic_of_twisted_relation (rationalGL K (Fin 2)) hd f c hf_cont hf_aut
    (adelicRhoDelta K) {g | ∀ v ∈ S, evalFiniteGL K v g ∈ U v} hrel (trivialAt K S (Fin 2))
    (dense_rationalGL_mul_trivialAt K S) ?_ (fun g₀ _ k ↦ hc_ne k g₀)
  intro g₀ hg₀
  obtain ⟨M, hM, hN⟩ := exists_forall_dvd_adelicRhoDelta K S U hU hg₀
  have ht : adelicDeltaFin K g₀ ≠ 0 :=
    finprod_ne_zero fun v ↦ (nonarchDelta_pos (evalFiniteGL K v g₀)).ne'
  refine ⟨(adelicDeltaFin K g₀ : ℂ), M, by exact_mod_cast ht, hM, fun N hMN ↦
    ⟨rationalLowerUnip K N, rationalLowerUnip_mem K N, (hN N hMN).1, (hN N hMN).2.2,
      fun k ↦ ?_⟩⟩
  have hconj : rationalLowerUnip K N * g₀ = g₀ * (g₀⁻¹ * rationalLowerUnip K N * g₀) := by
    group
  rw [hconj]
  exact hc_inv k g₀ _ (hN N hMN).2.1

end ERH.Colmez
