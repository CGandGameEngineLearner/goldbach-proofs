import Mathlib

theorem Conjectures.Cuts.Task29b8bb2aa376cb5aa234a647 : (∀ (x1 : ℕ) (x2 : ℕ → Bool), {x3 ∈ Finset.Icc (1 : ℕ) x1 | x2 (x3 ^ (2 : ℕ)) = Bool.true}.card = {x3 ∈ Finset.Icc (1 : ℕ) (x1 ^ (2 : ℕ)) | x3.sqrt ^ (2 : ℕ) = x3 ∧ x2 x3 = Bool.true}.card) := by
  intro x1 x2
  -- 两侧都按 `k ↦ k ^ 2` 计数：左边是 `[1, x1]` 中的 `k`，右边是 `[1, x1 ^ 2]` 中的平方数 `s`。
  refine Finset.card_bij (fun k _ => k ^ 2) ?_ ?_ ?_
  · -- `k ∈ [1, x1]` 的平方落在 `[1, x1 ^ 2]`，且仍是平方数。
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hk2⟩, hkx⟩ := hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, hkx⟩
    · exact Nat.one_le_pow 2 k (by omega)
    · exact Nat.pow_le_pow_left hk2 2
    · rw [Nat.sqrt_eq']
  · -- 平方在 `ℕ` 上单射。
    intro a _ b _ hab
    exact Nat.mul_self_inj.mp (by simpa [pow_two] using hab)
  · -- 每个平方数都是某个 `k ∈ [1, x1]` 的平方。
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    obtain ⟨⟨hs1, hs2⟩, hssq, hsx⟩ := hs
    have hle : s.sqrt ≤ x1 := by
      calc s.sqrt ≤ (x1 ^ 2).sqrt := Nat.sqrt_le_sqrt hs2
        _ = x1 := Nat.sqrt_eq' x1
    have hne : s.sqrt ≠ 0 := by
      intro h0
      rw [h0] at hssq
      simp at hssq
      omega
    refine ⟨s.sqrt, ?_, hssq⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, by rw [hssq]; exact hsx⟩
