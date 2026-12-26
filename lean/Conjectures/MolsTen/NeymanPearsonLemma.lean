import Mathlib

theorem Conjectures.MolsTen.NeymanPearsonLemma : ∀ (ι : Type) (s : Finset ι) (p q φ : ι → ℝ) (k : ℝ), (∀ i ∈ s, 0 ≤ φ i) → (∀ i ∈ s, φ i ≤ 1) → ∑ i ∈ s, φ i * q i - k * ∑ i ∈ s, φ i * p i ≤ ∑ i ∈ s, (if k * p i < q i then q i else 0) - k * ∑ i ∈ s, (if k * p i < q i then p i else 0) := by
  intro ι s p q φ k hφ0 hφ1
  have hterm : ∀ i ∈ s, φ i * q i - k * (φ i * p i) ≤
      (if k * p i < q i then q i else 0) - k * (if k * p i < q i then p i else 0) := by
    intro i hi
    by_cases h : k * p i < q i
    · rw [if_pos h, if_pos h]
      have hpos : 0 ≤ q i - k * p i := by linarith
      have hmul := mul_nonneg (sub_nonneg.mpr (hφ1 i hi)) hpos
      nlinarith [hmul]
    · rw [if_neg h, if_neg h]
      push_neg at h
      have hmul : φ i * (q i - k * p i) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hφ0 i hi) (by linarith)
      nlinarith [hmul]
  calc ∑ i ∈ s, φ i * q i - k * ∑ i ∈ s, φ i * p i
      = ∑ i ∈ s, (φ i * q i - k * (φ i * p i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ s, ((if k * p i < q i then q i else 0) -
          k * (if k * p i < q i then p i else 0)) :=
        Finset.sum_le_sum hterm
    _ = ∑ i ∈ s, (if k * p i < q i then q i else 0) -
          k * ∑ i ∈ s, (if k * p i < q i then p i else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
