import Mathlib
import Conjectures.Erdos.DissociatedRankDescent.Strong

/-!
# Compression of dissociated sets with all image classes retained

For the floor question in Erdős 963, specializing to four coordinates
gives strict descent for a minimal obstruction of rational rank at least five.
The original question is https://www.erdosproblems.com/963 .

The projective viewpoint and normalization are informed by Kroeker and
Lund, Ordinary lines, point degrees, and matroid density, Theorem 1.3
and Section 3, https://arxiv.org/abs/2610.21415v1 . Their simple point
result does not account for the distinct multiples along each direction.

Independent and Retain handle dissociation and preservation of all
nonzero sign classes. Small controls multiplicities by elementary
parity estimates. Frame, Quotient and Loss produce weighted directional
bounds. Mixed and Weighted compare line charges, Tangent specializes
the comparison and Strong iterates it. All of the required estimates
are proved here with Mathlib.
-/

open RankDescent

/-- Different presentations of the same filter agree extensionally,
regardless of which decision procedure was chosen. -/
theorem RankDescent.explicit_dim (G : Type) [AddCommGroup G] (X : Finset G) :
    (by
      classical
      exact (X.powerset.filter (fun D =>
        ∀ U ⊆ D, ∀ V ⊆ D, U.sum id = V.sum id → U = V)).sup Finset.card) = dim X := by
  classical
  unfold dim
  congr 1
  ext D
  simp only [Finset.mem_filter, RankDescentLift.Independent]

theorem Conjectures.Erdos.DissociatedRankDescent : (by
  classical
  exact
    let d (G : Type) [AddCommGroup G] (X : Finset G) : ℕ :=
      (X.powerset.filter (fun D =>
        ∀ U ⊆ D, ∀ V ⊆ D, U.sum id = V.sum id → U = V)).sup Finset.card
    ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
      (t k : ℕ) (A : Finset E), Module.finrank ℝ E = t → 4 ≤ k → k ≤ t →
      Submodule.span ℝ (A : Set E) = ⊤ →
      (∀ a ∈ A, a ≠ 0) → (∀ a ∈ A, ∀ b ∈ A, a ≠ -b) →
      ∃ (f : E →ₗ[ℝ] (Fin k → ℝ)) (B : Finset (Fin k → ℝ)),
        Submodule.span ℝ (B : Set (Fin k → ℝ)) = ⊤ ∧
        (∀ b ∈ B, b ≠ 0) ∧ (∀ b ∈ B, ∀ c ∈ B, b ≠ -c) ∧
        (∀ b ∈ B, ∃ a ∈ A, f a = b) ∧ (∀ a ∈ A, f a ≠ 0 → f a ∈ B ∨ -f a ∈ B) ∧
        d (Fin k → ℝ) B + t ≤ d E A + k ∧
        2^(t + d (Fin k → ℝ) B) * A.card * (k-1) * (k-2) ≤
          2^(k + d E A) * B.card * (t-1) * (t-2) ∧
        (k < t → 2^(t + d (Fin k → ℝ) B) * A.card * (k-1) * (k-2) <
          2^(k + d E A) * B.card * (t-1) * (t-2))) := by
  classical
  dsimp only
  intro E _ _ _ t k A ht hk hkt hs hv hp
  obtain ⟨f,B,hB,hb,hn,hy,hx,hd,hq,hlt⟩ := compression_four k t hk hkt ht A hs hv hp
  refine ⟨f,B,hB,hb,hn,hy,hx,?_⟩
  rw [explicit_dim E A, explicit_dim (Fin k → ℝ) B]
  exact ⟨hd,balance_arithmetic hk hkt hq,
    fun h => balance_strict hk hkt (hlt h)⟩
