import Mathlib

theorem Conjectures.MolsTen.ShortestPathCertificate : ∀ (n k l : ℕ) (w : Fin n → Fin n → ℝ) (d : Fin n → ℝ) (s t : Fin n) (x y : ℕ → Fin n), d s = 0 → (∀ i j, d j ≤ d i + w i j) → x 0 = s → x k = t → (∀ i < k, d (x (i + 1)) = d (x i) + w (x i) (x (i + 1))) → y 0 = s → y l = t → d t = ∑ i ∈ Finset.range k, w (x i) (x (i + 1)) ∧ d t ≤ ∑ i ∈ Finset.range l, w (y i) (y (i + 1)) := by
  intro n k l w d s t x y hds hfeas hx0 hxk htight hy0 hyl
  constructor
  · have hterm : ∀ i ∈ Finset.range k, w (x i) (x (i + 1))
        = d (x (i + 1)) - d (x i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      linarith [htight i hi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun i => d (x i)) k,
      hxk, hx0, hds, sub_zero]
  · have hle : ∑ i ∈ Finset.range l, (d (y (i + 1)) - d (y i))
        ≤ ∑ i ∈ Finset.range l, w (y i) (y (i + 1)) := by
      apply Finset.sum_le_sum
      intro i _
      have h := hfeas (y i) (y (i + 1))
      linarith
    rw [Finset.sum_range_sub (fun i => d (y i)) l, hyl, hy0, hds, sub_zero] at hle
    exact hle
