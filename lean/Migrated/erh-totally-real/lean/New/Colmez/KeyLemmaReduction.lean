import Mathlib.Topology.Algebra.Group.Basic
import New.Colmez.PseudoThetaKeyLemma

/-!
# The key lemma on pseudo-theta series: from the relation (6.3.1) to the vanishing

Source: X. Yuan, S. Zhang, *On the averaged Colmez conjecture*, Ann. of Math. 187 (2018), §6.3,
proof of Lemma 6.1, from the display (6.3.1) to the end.

The proof of Lemma 6.1 reaches a relation `∑ k ≤ n, ρ∞(g)ᵏ δ(g)ᵏ fₖ(g) = 0` (6.3.1) for `g` in an
open set `K_S GL₂(A^S)`, between automorphic forms `f₀, …, fₙ` on `GL₂(A)`, and deduces
`f₀ = ⋯ = fₙ = 0` in three steps: (i) `GL₂(F) GL₂(A_f^S)` is dense in `GL₂(A)`; (ii) for
`g₀ ∈ GL₂(A_f^S)` and `g = g_N = (1 0; N 1) ∈ GL₂(F)` with `N` divisible enough, `g g₀` lies in the
set where (6.3.1) holds and `ρ∞(g g₀) δ(g g₀) = (1 + i N)⁻ᵈ δ_f(g₀)`, `d = [F : ℚ]`; (iii) the
Vandermonde determinant.

`ERH.Colmez.eq_zero_of_automorphic_of_relation` is this deduction for an arbitrary topological
group `G` with a subgroup `Γ` (the rational points): the facts (i) and (ii) about `GL₂(A)` are its
hypotheses `hD` and `hgN`, the relation (6.3.1) is `hrel` with `u = ρ∞ δ`, and step (iii) is
`ERH.Colmez.eq_zero_of_forall_sum_iwasawa_pow_mul_eq_zero`. The hypotheses are the two facts about
the adelic group that the source uses at this point (strong approximation, and the explicit value of
`ρ∞ δ` at `g_N`, proved for one real place in `realRho_mul_realDelta_lowerUnipotent`); none of them
is the conclusion.
-/

noncomputable section

namespace ERH.Colmez

open Complex

/-- **Lemma 6.1, from (6.3.1) to the vanishing** (Yuan–Zhang §6.3). Let `f₀, …, fₙ` be continuous
functions on a topological group `G`, invariant under left translation by a subgroup `Γ`. Assume
the relation `∑ k, u(g)ᵏ fₖ(g) = 0` on a set `U`. Assume that the `Γ`-translates of a set `D` are
dense, and that for every `g₀ ∈ D` there are `t ≠ 0` and `M ≥ 1` such that for every multiple `N`
of `M` some `γ ∈ Γ` has `γ g₀ ∈ U` and `u(γ g₀) = (1 + i N)⁻ᵈ t`, where `d ≥ 1`. Then every `fₖ`
is zero. -/
theorem eq_zero_of_automorphic_of_relation {G : Type*} [Group G] [TopologicalSpace G]
    (Γ : Subgroup G) {n d : ℕ} (hd : 0 < d) (f : Fin (n + 1) → G → ℂ)
    (hf_cont : ∀ k, Continuous (f k))
    (hf_aut : ∀ k, ∀ γ ∈ Γ, ∀ g, f k (γ * g) = f k g)
    (u : G → ℂ) (U : Set G)
    (hrel : ∀ g ∈ U, ∑ k : Fin (n + 1), u g ^ (k : ℕ) * f k g = 0)
    (D : Set G) (hD : Dense {g : G | ∃ γ ∈ Γ, ∃ g₀ ∈ D, g = γ * g₀})
    (hgN : ∀ g₀ ∈ D, ∃ (t : ℂ) (M : ℕ), t ≠ 0 ∧ 0 < M ∧ ∀ N : ℕ, M ∣ N →
      ∃ γ ∈ Γ, γ * g₀ ∈ U ∧ u (γ * g₀) = ((1 + (N : ℂ) * I)⁻¹) ^ d * t) :
    ∀ k, f k = 0 := by
  -- Step 1: the vanishing at the points of `D`.
  have hD0 : ∀ g₀ ∈ D, ∀ k, f k g₀ = 0 := by
    intro g₀ hg₀
    obtain ⟨t, M, ht, hM, hN⟩ := hgN g₀ hg₀
    have h0 := eq_zero_of_forall_sum_iwasawa_pow_mul_eq_zero hd hM ht (fun k ↦ f k g₀) fun N hMN ↦ by
      obtain ⟨γ, hγ, hγU, hu⟩ := hN N hMN
      have h := hrel (γ * g₀) hγU
      rw [hu] at h
      rw [← h]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hf_aut k γ hγ g₀, mul_pow]
    exact fun k ↦ congrFun h0 k
  -- Step 2: invariance and density.
  intro k
  refine Continuous.ext_on hD (hf_cont k) continuous_const ?_
  rintro g ⟨γ, hγ, g₀, hg₀, rfl⟩
  rw [hf_aut k γ hγ g₀, hD0 g₀ hg₀ k]
  rfl

end ERH.Colmez
