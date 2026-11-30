
import New.Colmez.AdelicIwasawa
import New.Colmez.KeyLemmaReduction

/-!
# The key lemma on pseudo-theta series, from (6.3.1) to the end, on `GL₂(𝔸_F)`

Source: X. Yuan, S. Zhang, *On the averaged Colmez conjecture*, Ann. of Math. 187 (2018), §6.3,
proof of Lemma 6.1, from the display (6.3.1) to the end of the proof.

Let `K` be a totally real number field, `𝔸 = NumberField.AdeleRing (𝓞 K) K`, `S` a finite set of
finite places and `U v` a neighbourhood of `1` in `GL₂(K_v)` for `v ∈ S` (so that
`{g | ∀ v ∈ S, g_v ∈ U v}` is contained in the set `K_S GL₂(A^S)` of the source for every open
subgroup `K_S`). `eq_zero_of_automorphic_of_adelic_relation`: if `f₀, …, fₙ` are continuous
functions on `GL₂(𝔸)`, invariant under left translation by `GL₂(K)`, with

  `∑ k, (ρ∞(g) δ(g))ᵏ fₖ(g) = 0` for all `g` with `g_v ∈ U v` (`v ∈ S`),

then `f₀ = ⋯ = fₙ = 0`. No hypothesis is left: the density of `GL₂(K) GL₂(𝔸_f^S)` is
`dense_rationalGL_mul_trivialAt`, the evaluation at `g_N g₀` is
`exists_forall_dvd_adelicRhoDelta`, the Vandermonde step is
`eq_zero_of_forall_sum_iwasawa_pow_mul_eq_zero`.

`finite_mulSupport_nonarchDelta` records that the product defining `δ_f(g)` has only finitely
many factors different from `1`, so that the `finprod` in `adelicDeltaFin` is the product of the
source.

What is NOT in this file: the first half of the proof of Lemma 6.1 (the identity (6.2.1) for
pseudo-theta series and the passage to (6.3.1)), which needs the Weil representation.
-/

noncomputable section

namespace ERH.Colmez

open NumberField IsDedekindDomain Topology Matrix Complex

variable (K : Type*) [Field K] [NumberField K]

/-- For `g ∈ GL₂(𝔸)`, `δ_v(g_v) = 1` for all but finitely many finite places `v`. -/
theorem finite_mulSupport_nonarchDelta (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) :
    {v : HeightOneSpectrum (𝓞 K) | nonarchDelta (finiteComponent K v g) ≠ 1}.Finite := by
  set B : Set (HeightOneSpectrum (𝓞 K)) :=
    (⋃ i : Fin 2, ⋃ j : Fin 2, {v | 1 < ‖evalFinite K v (g.val i j)‖}) ∪
      ⋃ i : Fin 2, ⋃ j : Fin 2,
        {v | 1 < ‖evalFinite K v ((g⁻¹ : GL (Fin 2) (AdeleRing (𝓞 K) K)).val i j)‖} with hB
  have hBfin : B.Finite :=
    (Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦
      finite_one_lt_norm_evalFinite K _).union
    (Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦ finite_one_lt_norm_evalFinite K _)
  refine hBfin.subset fun v hv ↦ ?_
  by_contra hvB
  apply hv
  set h : GL (Fin 2) (v.adicCompletion K) := evalFiniteGL K v g with hh
  have hint : ∀ i j, ‖h.val i j‖ ≤ 1 := by
    intro i j
    by_contra hcon
    exact hvB (Or.inl (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, not_le.1 hcon⟩⟩))
  have hint' : ∀ i j, ‖(h⁻¹ : GL (Fin 2) (v.adicCompletion K)).val i j‖ ≤ 1 := by
    intro i j
    by_contra hcon
    refine hvB (Or.inr (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, ?_⟩⟩))
    have h1 : (h⁻¹ : GL (Fin 2) (v.adicCompletion K)) = evalFiniteGL K v g⁻¹ := by
      rw [hh, map_inv]
    rw [h1] at hcon
    exact not_le.1 hcon
  have hdet_le (A : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) (hA : ∀ i j, ‖A i j‖ ≤ 1) :
      ‖A.det‖ ≤ 1 := by
    rw [Matrix.det_fin_two, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_mul (hA 0 0) (hA 1 1) (norm_nonneg _) zero_le_one).trans (mul_one 1).le
    · rw [norm_neg, norm_mul]
      exact (mul_le_mul (hA 0 1) (hA 1 0) (norm_nonneg _) zero_le_one).trans (mul_one 1).le
  have hdet : ‖h.val.det‖ = 1 := by
    have h1 : h.val.det * (h⁻¹ : GL (Fin 2) (v.adicCompletion K)).val.det = 1 := by
      rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
    have h2 : ‖h.val.det‖ * ‖(h⁻¹ : GL (Fin 2) (v.adicCompletion K)).val.det‖ = 1 := by
      rw [← norm_mul, h1, norm_one]
    have h3 := hdet_le h.val hint
    have h4 := hdet_le _ hint'
    nlinarith [norm_nonneg h.val.det,
      norm_nonneg (h⁻¹ : GL (Fin 2) (v.adicCompletion K)).val.det]
  exact nonarchDelta_of_integral h.val hint hdet

variable [NumberField.IsTotallyReal K]

/-- **Lemma 6.1 of Yuan–Zhang, from (6.3.1) to the end, on `GL₂(𝔸_K)`** for a totally real number
field `K`. Continuous functions `f₀, …, fₙ` on `GL₂(𝔸)` that are left invariant under `GL₂(K)` and
satisfy `∑ k, (ρ∞ δ)(g)ᵏ fₖ(g) = 0` for all `g` whose components at the places of `S` lie in given
neighbourhoods `U v` of `1` vanish identically. -/
theorem eq_zero_of_automorphic_of_adelic_relation (S : Finset (HeightOneSpectrum (𝓞 K)))
    (U : ∀ v : HeightOneSpectrum (𝓞 K), Set (GL (Fin 2) (v.adicCompletion K)))
    (hU : ∀ v ∈ S, U v ∈ 𝓝 1) {n : ℕ}
    (f : Fin (n + 1) → GL (Fin 2) (AdeleRing (𝓞 K) K) → ℂ)
    (hf_cont : ∀ k, Continuous (f k))
    (hf_aut : ∀ k, ∀ γ ∈ rationalGL K (Fin 2), ∀ g, f k (γ * g) = f k g)
    (hrel : ∀ g : GL (Fin 2) (AdeleRing (𝓞 K) K), (∀ v ∈ S, evalFiniteGL K v g ∈ U v) →
      ∑ k : Fin (n + 1), adelicRhoDelta K g ^ (k : ℕ) * f k g = 0) :
    ∀ k, f k = 0 := by
  have hd : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
  refine eq_zero_of_automorphic_of_relation (rationalGL K (Fin 2)) hd f hf_cont hf_aut
    (adelicRhoDelta K) {g | ∀ v ∈ S, evalFiniteGL K v g ∈ U v} hrel (trivialAt K S (Fin 2))
    (dense_rationalGL_mul_trivialAt K S) ?_
  intro g₀ hg₀
  obtain ⟨M, hM, hN⟩ := exists_forall_dvd_adelicRhoDelta K S U hU hg₀
  refine ⟨(adelicDeltaFin K g₀ : ℂ), M, ?_, hM, fun N hMN ↦
    ⟨rationalLowerUnip K N, rationalLowerUnip_mem K N, (hN N hMN).1, (hN N hMN).2.2⟩⟩
  have ht : adelicDeltaFin K g₀ ≠ 0 :=
    finprod_ne_zero fun v ↦ (nonarchDelta_pos (evalFiniteGL K v g₀)).ne'
  exact_mod_cast ht

end ERH.Colmez
