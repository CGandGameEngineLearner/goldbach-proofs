import Mathlib

theorem Conjectures.GeneralizedRamanujan.RayFiniteSum : (by
  classical
  exact ∀ (I : Type) [Fintype I] (v : I → ℕ → ℂ), (∀ i, Summable (fun n => ‖v i n‖^2)) → Summable (fun n => ‖∑ i, v i n‖^2)) := by
  classical
  intro I _ v hv
  let g : ℕ → ℝ := fun n => (Fintype.card I : ℝ) * ∑ i : I, ‖v i n‖ ^ 2
  have hsum : Summable (fun n : ℕ => ∑ i : I, ‖v i n‖ ^ 2) := by
    exact summable_sum (s := Finset.univ) (fun i _ => hv i)
  have hg : Summable g := by
    simpa [g] using hsum.mul_left (Fintype.card I : ℝ)
  refine hg.of_nonneg_of_le ?_ ?_
  · intro n
    positivity
  · intro n
    have h1 : ‖∑ i : I, v i n‖ ≤ ∑ i : I, ‖v i n‖ := norm_sum_le _ _
    have h2 : (∑ i : I, ‖v i n‖) ^ 2 ≤
        (Fintype.card I : ℝ) * ∑ i : I, ‖v i n‖ ^ 2 := by
      simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i : I => ‖v i n‖))
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
