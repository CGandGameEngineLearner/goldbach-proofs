import Mathlib

theorem Conjectures.Goldbach.PacketCappedKernelLevelSplit : (∀ (L : ℕ) (t : ℝ), 1 ≤ L →
  -1 ≤ (∑ j ∈ Finset.range L,
      Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L : ℝ) ∧
  (∑ j ∈ Finset.range L,
      Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L : ℝ) ≤ 1 ∧
  min ((∑ j ∈ Finset.range L,
      Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L : ℝ)) (1 / 2) ≤
    1 / 2 ∧
  -1 ≤ min ((∑ j ∈ Finset.range L,
      Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L : ℝ)) (1 / 2) ∧
  min ((∑ j ∈ Finset.range L,
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L : ℝ)) (1 / 2) =
    (∑ j ∈ Finset.range L,
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L : ℝ) -
      max ((∑ j ∈ Finset.range L,
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L : ℝ) - 1 / 2) 0 ∧
  ((∑ j ∈ Finset.range L,
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L : ℝ) ≤ 1 / 2 →
    min ((∑ j ∈ Finset.range L,
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L : ℝ)) (1 / 2) =
      (∑ j ∈ Finset.range L,
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L : ℝ)) ∧
  (1 / 2 < (∑ j ∈ Finset.range L,
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L : ℝ) →
    min ((∑ j ∈ Finset.range L,
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L : ℝ)) (1 / 2) =
      1 / 2 ∧
    ∃ j ∈ Finset.range L,
      1 / 2 < Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t))) := by
  intro L t hL
  set S : ℝ := ∑ j ∈ Finset.range L,
      Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t) with hS
  set K : ℝ := S / (L : ℝ) with hK
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hSup : S ≤ (L : ℝ) := by
    calc S ≤ ∑ _j ∈ Finset.range L, (1 : ℝ) :=
          Finset.sum_le_sum (fun j _ => Real.cos_le_one _)
      _ = (L : ℝ) := by simp
  have hSlo : -(L : ℝ) ≤ S := by
    calc -(L : ℝ) = ∑ _j ∈ Finset.range L, (-1 : ℝ) := by simp
      _ ≤ S := Finset.sum_le_sum (fun j _ => Real.neg_one_le_cos _)
  have hKlo : -1 ≤ K := by
    rw [hK, le_div_iff₀ hLr]
    linarith
  have hKhi : K ≤ 1 := by
    rw [hK, div_le_one hLr]
    exact hSup
  refine ⟨hKlo, hKhi, min_le_right K (1 / 2), le_min hKlo (by norm_num), ?_, ?_, ?_⟩
  · by_cases h : K ≤ 1 / 2
    · rw [min_eq_left h, max_eq_right (by linarith : K - 1 / 2 ≤ 0), sub_zero]
    · push_neg at h
      rw [min_eq_right (le_of_lt h), max_eq_left (by linarith : (0 : ℝ) ≤ K - 1 / 2)]
      ring
  · intro h
    exact min_eq_left h
  · intro h
    refine ⟨min_eq_right (le_of_lt h), ?_⟩
    by_contra hcon
    push_neg at hcon
    have hsum : S ≤ (L : ℝ) * (1 / 2) := by
      calc S ≤ ∑ _j ∈ Finset.range L, (1 / 2 : ℝ) :=
            Finset.sum_le_sum (fun j hj => hcon j hj)
        _ = (L : ℝ) * (1 / 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hgt : (L : ℝ) * (1 / 2) < S := by
      have h' : (1 / 2 : ℝ) < S / (L : ℝ) := h
      rw [lt_div_iff₀ hLr] at h'
      linarith
    linarith
