import Mathlib

/-!
# EDGE-Public IV, B5 — uniform margin for a finite spectral family

For a finite family of slopes `a i < R` (with arbitrary intercepts `b i`) there is one
positive margin `δ` and one natural threshold `M` such that for all `m ≥ M` and all
`i ∈ s`, `m * a i + b i ≤ m * (R - δ)`.  The empty family is covered by `δ = 1`, `M = 0`.

Mapping to B5: the slope bound `a i < R` is the temperedness input; `δ = (R - max a)/2`
is the uniform gap; `M` is chosen from `max b / δ`.
-/

theorem Conjectures.GeneralizedRamanujan.FamilyMargin : (by
  classical
  exact ∀ (s : Finset ℕ) (a b : ℕ → ℝ) (R : ℝ), (∀ i ∈ s, a i < R) → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∀ m ≥ M, ∀ i ∈ s, (m : ℝ) * a i + b i ≤ m * (R - δ)) := by
  classical
  intro s a b R h
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine ⟨1, one_pos, 0, ?_⟩
    intro m hm i hi
    simp at hi
  · obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image s a hs
    obtain ⟨j0, hj0, hbmax⟩ := Finset.exists_max_image s b hs
    refine ⟨(R - a i0) / 2, ?_, ?_⟩
    · have h0 : a i0 < R := h i0 hi0
      linarith
    · obtain ⟨N, hN⟩ := exists_nat_ge (b j0 / ((R - a i0) / 2))
      refine ⟨N, ?_⟩
      intro m hm i hi
      have hδpos : 0 < (R - a i0) / 2 := by
        have h0 : a i0 < R := h i0 hi0
        linarith
      have hle : a i ≤ a i0 := hmax i hi
      have hm' : b j0 / ((R - a i0) / 2) ≤ (m : ℝ) :=
        le_trans hN (by exact_mod_cast hm)
      have hb : b i ≤ b j0 := hbmax i hi
      have hmul : b j0 ≤ (m : ℝ) * ((R - a i0) / 2) := by
        rw [div_le_iff₀ hδpos] at hm'
        nlinarith [hm']
      have hstep : b i ≤ (m : ℝ) * ((R - a i0) / 2) := le_trans hb hmul
      have hgap : (R - a i0) / 2 ≤ R - a i - (R - a i0) / 2 := by linarith
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hmul2 : (m : ℝ) * ((R - a i0) / 2) ≤
          (m : ℝ) * (R - a i - (R - a i0) / 2) :=
        mul_le_mul_of_nonneg_left hgap hm0
      have hid : (m : ℝ) * (R - a i - (R - a i0) / 2) =
          (m : ℝ) * (R - (R - a i0) / 2) - (m : ℝ) * a i := by ring
      linarith
