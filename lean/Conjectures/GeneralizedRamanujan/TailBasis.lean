import Mathlib

/-!
Manuscript correspondence (Volume 4, step B4, book 04-temperedness):

EDGE-Public, `papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md`
(fixed commit 9eae387a1d9a97f76bf88f0f92381f17e39277b2, line 178).

Tail bound for a finite expansion in an orthonormal family truncated at
dimension `n`: if every tail vector `v i` satisfies `‖v i‖ ≤ B`, then the
truncated remainder `∑ i, a i • v i` has norm at most
`B * √n * √(∑ i, ‖a i‖²)`.

Proof: triangle inequality (`norm_sum_le`) + the bound on each vector,
then the finite Cauchy–Schwarz inequality (`Real.sum_mul_le_sqrt_mul_sqrt`)
applied to `f = 1` and `g = ‖a ·‖`, using `∑_{i : Fin n} 1 = n`.
-/

theorem Conjectures.GeneralizedRamanujan.TailBasis : (by
  classical
  exact ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (n : ℕ) (v : Fin n → V) (a : Fin n → ℂ) (B : ℝ), 0 ≤ B → (∀ i, ‖v i‖ ≤ B) → ‖∑ i, a i • v i‖ ≤ B * Real.sqrt n * Real.sqrt (∑ i, ‖a i‖^2)) := by
  classical
  intro V _ _ n v a B hB hv
  -- Step 1: triangle inequality followed by the uniform bound `‖v i‖ ≤ B`.
  have h1 : ‖∑ i, a i • v i‖ ≤ B * ∑ i, ‖a i‖ := by
    calc ‖∑ i, a i • v i‖ ≤ ∑ i, ‖a i • v i‖ := norm_sum_le _ _
      _ = ∑ i, ‖a i‖ * ‖v i‖ := by simp [norm_smul]
      _ ≤ ∑ i, ‖a i‖ * B :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _)
      _ = B * ∑ i, ‖a i‖ := by rw [← Finset.sum_mul]; ring
  -- Step 2: finite Cauchy–Schwarz with `f = 1`, `g i = ‖a i‖`.
  have hcs : ∑ i, ‖a i‖ ≤ Real.sqrt n * Real.sqrt (∑ i, ‖a i‖ ^ 2) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
      (fun _ : Fin n => (1 : ℝ)) (fun i : Fin n => ‖a i‖)
    simpa [Finset.sum_const, Finset.card_univ] using h
  calc ‖∑ i, a i • v i‖ ≤ B * ∑ i, ‖a i‖ := h1
    _ ≤ B * (Real.sqrt n * Real.sqrt (∑ i, ‖a i‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hB
    _ = B * Real.sqrt n * Real.sqrt (∑ i, ‖a i‖ ^ 2) := by ring
