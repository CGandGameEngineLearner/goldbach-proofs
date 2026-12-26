import Mathlib

theorem Conjectures.MolsTen.InfluenceSpreadSubmodularity : ∀ (n m : ℕ) (w : Fin m → ℝ) (A : Fin m → Finset (Fin n)) (S T : Finset (Fin n)), (∀ ω, 0 ≤ w ω) → (∑ ω, w ω * (if ∃ i, i ∈ S ∧ i ∈ A ω then 1 else 0)) + (∑ ω, w ω * (if ∃ i, i ∈ T ∧ i ∈ A ω then 1 else 0)) ≥ (∑ ω, w ω * (if ∃ i, i ∈ S ∪ T ∧ i ∈ A ω then 1 else 0)) + (∑ ω, w ω * (if ∃ i, i ∈ S ∩ T ∧ i ∈ A ω then 1 else 0)) := by
  intro n m w A S T hw
  have hterm : ∀ ω, w ω * (if ∃ i, i ∈ S ∪ T ∧ i ∈ A ω then (1 : ℝ) else 0)
        + w ω * (if ∃ i, i ∈ S ∩ T ∧ i ∈ A ω then (1 : ℝ) else 0)
      ≤ w ω * (if ∃ i, i ∈ S ∧ i ∈ A ω then (1 : ℝ) else 0)
        + w ω * (if ∃ i, i ∈ T ∧ i ∈ A ω then (1 : ℝ) else 0) := by
    intro ω
    have hind : (if ∃ i, i ∈ S ∪ T ∧ i ∈ A ω then (1 : ℝ) else 0)
          + (if ∃ i, i ∈ S ∩ T ∧ i ∈ A ω then (1 : ℝ) else 0)
        ≤ (if ∃ i, i ∈ S ∧ i ∈ A ω then (1 : ℝ) else 0)
          + (if ∃ i, i ∈ T ∧ i ∈ A ω then (1 : ℝ) else 0) := by
      by_cases hS : ∃ i, i ∈ S ∧ i ∈ A ω
      · by_cases hT : ∃ i, i ∈ T ∧ i ∈ A ω
        · rw [if_pos hS, if_pos hT]
          have h1 : (if ∃ i, i ∈ S ∪ T ∧ i ∈ A ω then (1 : ℝ) else 0) ≤ 1 := by
            split_ifs <;> norm_num
          have h2 : (if ∃ i, i ∈ S ∩ T ∧ i ∈ A ω then (1 : ℝ) else 0) ≤ 1 := by
            split_ifs <;> norm_num
          linarith
        · have hunion : ∃ i, i ∈ S ∪ T ∧ i ∈ A ω := by
            obtain ⟨i, hiS, hiA⟩ := hS
            exact ⟨i, Finset.mem_union_left T hiS, hiA⟩
          have hinter : ¬ ∃ i, i ∈ S ∩ T ∧ i ∈ A ω := by
            rintro ⟨i, hi, hiA⟩
            exact hT ⟨i, (Finset.mem_inter.mp hi).2, hiA⟩
          rw [if_pos hS, if_neg hT, if_pos hunion, if_neg hinter]
      · by_cases hT : ∃ i, i ∈ T ∧ i ∈ A ω
        · have hunion : ∃ i, i ∈ S ∪ T ∧ i ∈ A ω := by
            obtain ⟨i, hiT, hiA⟩ := hT
            exact ⟨i, Finset.mem_union_right S hiT, hiA⟩
          have hinter : ¬ ∃ i, i ∈ S ∩ T ∧ i ∈ A ω := by
            rintro ⟨i, hi, hiA⟩
            exact hS ⟨i, (Finset.mem_inter.mp hi).1, hiA⟩
          rw [if_neg hS, if_pos hT, if_pos hunion, if_neg hinter]
          norm_num
        · have hunion : ¬ ∃ i, i ∈ S ∪ T ∧ i ∈ A ω := by
            rintro ⟨i, hi, hiA⟩
            rcases Finset.mem_union.mp hi with hiS | hiT
            · exact hS ⟨i, hiS, hiA⟩
            · exact hT ⟨i, hiT, hiA⟩
          have hinter : ¬ ∃ i, i ∈ S ∩ T ∧ i ∈ A ω := by
            rintro ⟨i, hi, hiA⟩
            exact hS ⟨i, (Finset.mem_inter.mp hi).1, hiA⟩
          rw [if_neg hS, if_neg hT, if_neg hunion, if_neg hinter]
    have h := mul_le_mul_of_nonneg_left hind (hw ω)
    have hexpand : w ω * ((if ∃ i, i ∈ S ∪ T ∧ i ∈ A ω then (1 : ℝ) else 0)
          + (if ∃ i, i ∈ S ∩ T ∧ i ∈ A ω then (1 : ℝ) else 0))
        = w ω * (if ∃ i, i ∈ S ∪ T ∧ i ∈ A ω then (1 : ℝ) else 0)
          + w ω * (if ∃ i, i ∈ S ∩ T ∧ i ∈ A ω then (1 : ℝ) else 0) := by ring
    have hexpand2 : w ω * ((if ∃ i, i ∈ S ∧ i ∈ A ω then (1 : ℝ) else 0)
          + (if ∃ i, i ∈ T ∧ i ∈ A ω then (1 : ℝ) else 0))
        = w ω * (if ∃ i, i ∈ S ∧ i ∈ A ω then (1 : ℝ) else 0)
          + w ω * (if ∃ i, i ∈ T ∧ i ∈ A ω then (1 : ℝ) else 0) := by ring
    rw [hexpand, hexpand2] at h
    exact h
  have hsum : (∑ ω, (w ω * (if ∃ i, i ∈ S ∪ T ∧ i ∈ A ω then (1 : ℝ) else 0)
        + w ω * (if ∃ i, i ∈ S ∩ T ∧ i ∈ A ω then (1 : ℝ) else 0)))
      ≤ ∑ ω, (w ω * (if ∃ i, i ∈ S ∧ i ∈ A ω then (1 : ℝ) else 0)
        + w ω * (if ∃ i, i ∈ T ∧ i ∈ A ω then (1 : ℝ) else 0)) :=
    Finset.sum_le_sum fun ω _ => hterm ω
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  linarith [hsum]
