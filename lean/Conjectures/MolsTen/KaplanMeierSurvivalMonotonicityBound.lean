import Mathlib

theorem Conjectures.MolsTen.KaplanMeierSurvivalMonotonicityBound : ∀ (n : ℕ) (S p : ℕ → ℝ), S 0 = 1 → (∀ i, S (i + 1) = S i * p i) → (∀ i, 0 ≤ p i) → (∀ i, p i ≤ 1) → 0 ≤ S n ∧ S n ≤ 1 ∧ ∀ i, S (i + 1) ≤ S i := by
  intro n S p hS0 hstep hp0 hp1
  have key : ∀ k, 0 ≤ S k ∧ S k ≤ 1 := by
    intro k
    induction k with
    | zero => rw [hS0]; norm_num
    | succ k ih =>
        rw [hstep k]
        refine ⟨mul_nonneg ih.1 (hp0 k), ?_⟩
        have h := mul_le_mul ih.2 (hp1 k) (hp0 k) (by norm_num)
        simpa using h
  refine ⟨(key n).1, (key n).2, fun i => ?_⟩
  rw [hstep i]
  have h := mul_nonneg (key i).1 (sub_nonneg.mpr (hp1 i))
  nlinarith
