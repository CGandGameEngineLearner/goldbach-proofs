import Mathlib

theorem Conjectures.GeneralizedRamanujan.PositiveChamberBound : (by
  classical
  exact ∀ (I : Type) [Fintype I] [Nonempty I] (b : I → ℝ) (d : I → ℕ) (δ Q : ℝ), 1 < Q → 0 < δ → (∀ i, δ ≤ b i) → (∀ i, 0 < d i) → Real.rpow Q (-(∑ i, b i*d i)) ≤ Real.rpow Q (-δ) ∧ Real.rpow Q (-δ) < 1) := by
  intro I _ _ b d δ Q hQ hδ hb hd
  have hexp : δ ≤ ∑ i, b i * (d i : ℝ) := by
    obtain ⟨i0⟩ := (inferInstance : Nonempty I)
    have hd1 : (1 : ℝ) ≤ (d i0 : ℝ) := by exact_mod_cast hd i0
    have hb0 : δ ≤ b i0 := hb i0
    have hbpos : 0 ≤ b i0 := le_trans (le_of_lt hδ) hb0
    have hprod : δ ≤ b i0 * (d i0 : ℝ) := by
      calc δ ≤ b i0 := hb0
        _ = b i0 * 1 := (mul_one _).symm
        _ ≤ b i0 * (d i0 : ℝ) := mul_le_mul_of_nonneg_left hd1 hbpos
    have hle : b i0 * (d i0 : ℝ) ≤ ∑ i, b i * (d i : ℝ) := by
      refine Finset.single_le_sum (s := Finset.univ) (f := fun i => b i * (d i : ℝ)) ?_ (Finset.mem_univ i0)
      intro i _
      exact mul_nonneg (le_trans (le_of_lt hδ) (hb i)) (Nat.cast_nonneg _)
    linarith
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le (le_of_lt hQ)
    linarith
  · exact Real.rpow_lt_one_of_one_lt_of_neg hQ (by linarith)
