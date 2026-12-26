import Mathlib

theorem Conjectures.Goldbach.SurplusAffineRectangle : (by
  classical
  exact
    ∀ (N : ℕ) (A : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (C : ℝ), 0 ≤ C → Monotone w →
      (∀ i ∈ Finset.Icc 1 N, 0 ≤ w i ∧ w i ≤ 1/2) →
      (∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N,
        -C ≤ ∑ u ∈ Finset.Icc i N, ∑ v ∈ Finset.Icc j N, A u v) →
      -C/4 ≤ ∑ u ∈ Finset.Icc 1 N, ∑ v ∈ Finset.Icc 1 N, A u v * w u * w v) := by
  intro N A w C hC hw hw' hA
  by_cases hN : 1 ≤ N
  · have one : ∀ (f : ℕ → ℝ) (D : ℝ), 0 ≤ D →
        (∀ i ∈ Finset.Icc 1 N, -D ≤ ∑ u ∈ Finset.Icc i N, f u) →
        -D / 2 ≤ ∑ u ∈ Finset.Icc 1 N, f u * w u := by
      intro f D hD hf
      have step : ∀ k i : ℕ, 1 ≤ i → i + k = N →
          (∑ u ∈ Finset.Icc i N, f u) * w i - D * (w N - w i) ≤
          ∑ u ∈ Finset.Icc i N, f u * w u := by
        intro k
        induction k with
        | zero =>
          intro i _ h
          have e : i = N := by omega
          simp [e]
        | succ k ih =>
          intro i hi hik
          have hb := ih (i + 1) (by omega) (by omega)
          have hc := mul_le_mul_of_nonneg_right
            (hf (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
            (sub_nonneg.mpr (hw (Nat.le_succ i)))
          have he : Finset.Icc i N = insert i (Finset.Icc (i + 1) N) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hn : i ∉ Finset.Icc (i + 1) N := by simp
          rw [he, Finset.sum_insert hn, Finset.sum_insert hn]
          linarith only [hb, hc]
      have hb := step (N - 1) 1 le_rfl (by omega)
      have hc := mul_le_mul_of_nonneg_right (hf 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))
        (hw' 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)).1
      have hd := mul_le_mul_of_nonneg_left
        (hw' N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)).2 hD
      linarith only [hb, hc, hd]
    have hv : ∀ i ∈ Finset.Icc 1 N, -(C / 2) ≤
        ∑ u ∈ Finset.Icc i N, ∑ v ∈ Finset.Icc 1 N, A u v * w v := by
      intro i hi
      have ht := one (fun v => ∑ u ∈ Finset.Icc i N, A u v) C hC (by
        intro j hj
        rw [Finset.sum_comm]
        exact hA i hi j hj)
      rw [Finset.sum_comm]
      simpa only [neg_div, Finset.sum_mul] using ht
    have ht := one (fun u => ∑ v ∈ Finset.Icc 1 N, A u v * w v) (C / 2)
      (by positivity) hv
    simp only [Finset.sum_mul] at ht
    have he (u v : ℕ) : A u v * w v * w u = A u v * w u * w v := mul_right_comm _ _ _
    simp_rw [he] at ht
    linarith only [ht]
  · have e : N = 0 := by omega
    subst N
    simp
    <;> linarith
