import Mathlib

theorem Conjectures.EdgePublic.TypeiiActiveEdgeGrowth : (by
  classical
  exact (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (n : ℕ) (N : Fin n → E) (w : Fin n → ℝ)
  (f : Fin n → ℝ → ℝ) (d : ℝ → ℝ) (t D : ℝ) (u v : E),
  (∀ i, 0 ≤ w i) → 0 < ∑ i, w i →
  u = ∑ i, w i • N i → (∀ i, 1 / 2 ≤ inner ℝ (N i) v) →
  HasDerivAt d D t →
  (∀ i, HasDerivAt (f i) (inner ℝ (N i) u) t ∧
    (∀ s, d s ≤ f i s) ∧ (0 < w i → f i t = d t)) →
  D * (∑ i, w i) = ‖u‖ ^ 2 ∧ (∑ i, w i) ≤ 4 * D * ‖v‖ ^ 2)) := by
  intro E _ _ n N w f d t D u v hw hW hu hv hd hf
  have pair (x : E) : inner ℝ u x = ∑ i, w i * inner ℝ (N i) x := by
    rw [hu, sum_inner]
    simp only [real_inner_smul_left]
  have he : D * (∑ i, w i) = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, pair, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (hw i).eq_or_lt with hi | hi
    · rw [← hi, mul_zero, zero_mul]
    obtain ⟨hfi, hle, ht⟩ := hf i
    have hm : IsLocalMin (fun s => f i s - d s) t := by
      apply Filter.Eventually.of_forall
      intro s
      change f i t - d t ≤ f i s - d s
      rw [ht hi, sub_self]
      exact sub_nonneg.mpr (hle s)
    have heq := sub_eq_zero.mp (hm.hasDerivAt_eq_zero (hfi.sub hd))
    rw [heq, mul_comm]
  refine ⟨he, ?_⟩
  have hb : (∑ i, w i) * (1 / 2) ≤ ‖u‖ * ‖v‖ := by
    apply le_trans _ (real_inner_le_norm u v)
    rw [pair, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (hw i)
  have hs := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow ‖u‖, ← he] at hs
  apply le_of_mul_le_mul_right _ hW
  linarith only [hs]
