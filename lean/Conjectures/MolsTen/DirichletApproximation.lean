import Mathlib

theorem Conjectures.MolsTen.DirichletApproximation : ∀ (α : ℝ) (N : ℕ), 0 < N → ∃ q : ℕ, ∃ p : ℤ, 1 ≤ q ∧ q ≤ N ∧ |(q : ℝ) * α - (p : ℝ)| < 1 / (N : ℝ) := by
  intro α N hN
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlt : (Finset.range N).card < (Finset.range (N + 1)).card := by
    rw [Finset.card_range, Finset.card_range]
    omega
  obtain ⟨i, hi, j, hj, hij, hcoll⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
      (f := fun k : ℕ => ⌊(N : ℝ) * Int.fract ((k : ℝ) * α)⌋₊)
      (by
        intro k _
        show ⌊(N : ℝ) * Int.fract ((k : ℝ) * α)⌋₊ ∈ Finset.range N
        rw [Finset.mem_range, Nat.floor_lt (by positivity)]
        have h1 : Int.fract ((k : ℝ) * α) < 1 := Int.fract_lt_one _
        have h2 : (0 : ℝ) ≤ (N : ℝ) := hNreal.le
        calc (N : ℝ) * Int.fract ((k : ℝ) * α) < (N : ℝ) * 1 :=
              mul_lt_mul_of_pos_left h1 hNreal
          _ = (N : ℝ) := mul_one _)
  rw [Finset.mem_range] at hi hj
  have key : ∀ i j : ℕ, i < j → j ≤ N →
      ⌊(N : ℝ) * Int.fract ((i : ℝ) * α)⌋₊ = ⌊(N : ℝ) * Int.fract ((j : ℝ) * α)⌋₊ →
      ∃ q : ℕ, ∃ p : ℤ, 1 ≤ q ∧ q ≤ N ∧ |(q : ℝ) * α - (p : ℝ)| < 1 / (N : ℝ) := by
    intro i j hlt_ij hj hcoll
    refine ⟨j - i, ⌊(j : ℝ) * α⌋ - ⌊(i : ℝ) * α⌋, by omega, by omega, ?_⟩
    have hbucket : ⌊(N : ℝ) * Int.fract ((i : ℝ) * α)⌋₊
        = ⌊(N : ℝ) * Int.fract ((j : ℝ) * α)⌋₊ := hcoll
    have hfi_nonneg : 0 ≤ (N : ℝ) * Int.fract ((i : ℝ) * α) :=
      mul_nonneg hNreal.le (Int.fract_nonneg _)
    have hfj_nonneg : 0 ≤ (N : ℝ) * Int.fract ((j : ℝ) * α) :=
      mul_nonneg hNreal.le (Int.fract_nonneg _)
    have hi_lo : (⌊(N : ℝ) * Int.fract ((i : ℝ) * α)⌋₊ : ℝ)
        ≤ (N : ℝ) * Int.fract ((i : ℝ) * α) := Nat.floor_le hfi_nonneg
    have hi_hi : (N : ℝ) * Int.fract ((i : ℝ) * α)
        < (⌊(N : ℝ) * Int.fract ((i : ℝ) * α)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hj_lo : (⌊(N : ℝ) * Int.fract ((j : ℝ) * α)⌋₊ : ℝ)
        ≤ (N : ℝ) * Int.fract ((j : ℝ) * α) := Nat.floor_le hfj_nonneg
    have hj_hi : (N : ℝ) * Int.fract ((j : ℝ) * α)
        < (⌊(N : ℝ) * Int.fract ((j : ℝ) * α)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hbucket] at hi_lo hi_hi
    have hdiff : |(N : ℝ) * (Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α))| < 1 := by
      rw [mul_sub, abs_lt]
      constructor <;> linarith [hi_lo, hi_hi, hj_lo, hj_hi]
    have hfrac_diff : |Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α)| < 1 / (N : ℝ) := by
      rw [abs_mul, abs_of_pos hNreal] at hdiff
      rw [lt_div_iff₀ hNreal]
      calc |Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α)| * (N : ℝ)
          = (N : ℝ) * |Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α)| := by ring
        _ < 1 := hdiff
    have heq : ((j - i : ℕ) : ℝ) * α - ((⌊(j : ℝ) * α⌋ - ⌊(i : ℝ) * α⌋ : ℤ) : ℝ)
        = Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α) := by
      have hcast : ((j - i : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := by
        rw [Nat.cast_sub hlt_ij.le]
      rw [hcast]
      push_cast
      have h1 : (j : ℝ) * α = Int.fract ((j : ℝ) * α) + (⌊(j : ℝ) * α⌋ : ℝ) := by
        rw [Int.fract_add_floor]
      have h2 : (i : ℝ) * α = Int.fract ((i : ℝ) * α) + (⌊(i : ℝ) * α⌋ : ℝ) := by
        rw [Int.fract_add_floor]
      linarith [h1, h2]
    rw [heq]
    exact hfrac_diff
  rcases lt_trichotomy i j with h | h | h
  · exact key i j h (by omega) hcoll
  · exact absurd h hij
  · exact key j i h (by omega) hcoll.symm
