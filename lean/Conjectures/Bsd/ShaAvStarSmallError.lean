import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular

theorem Conjectures.Bsd.ShaAvStarSmallError : ((∀ k : ℕ, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Small k 0) ∧ (∀ k : ℕ, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Small k 1) ∧ (∀ (k : ℕ) (x : ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Small k x → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Small k (-x)) ∧ (∀ (k : ℕ) (x y : ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Small k x → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Small k y → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Small (k + 1) (x + y)) ∧ (∀ (k k' : ℕ) (x y : ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Small k x → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Small k' y → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Small (k + k') (x * y)) ∧ (∀ {k k' : ℕ}, k ≤ k' → ∀ (x : ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Small k x → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Small k' x) ∧ (∀ b : ℕ, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Error b 0) ∧ (∀ (b : ℕ) (e : ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Error b e → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Error b (-e)) ∧ (∀ {b b' : ℕ}, b' ≤ b → ∀ (e : ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Error b e → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Error b' e) ∧ (∀ (b : ℕ) (e e' : ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Error (b + 1) e → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Error (b + 1) e' → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Error b (e + e')) ∧ (∀ (b : ℕ) (e ε : ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Error b e → ε = 0 ∨ ε = 1 ∨ ε = -1 → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Error b (e * ε))) := by
  have hsmall_zero : ∀ k : ℕ, Small k 0 := by
    intro k
    refine ⟨by simp only [abs_zero]; positivity, 0, by simp⟩
  have hsmall_one : ∀ k : ℕ, Small k 1 := by
    intro k
    refine ⟨?_, 2 ^ k, by push_cast; ring⟩
    rw [abs_one]
    exact one_le_pow₀ (by norm_num)
  have hsmall_neg : ∀ (k : ℕ) (x : ℚ), Small k x → Small k (-x) := by
    intro k x h
    obtain ⟨habs, a, ha⟩ := h
    refine ⟨by rwa [abs_neg], -a, ?_⟩
    have : (-x) * 2 ^ k = -(x * 2 ^ k) := by ring
    rw [this, ha]
    push_cast
    ring
  have hsmall_add : ∀ (k : ℕ) (x y : ℚ), Small k x → Small k y →
      Small (k + 1) (x + y) := by
    intro k x y hx hy
    obtain ⟨habsx, a, ha⟩ := hx
    obtain ⟨habsy, b, hb⟩ := hy
    refine ⟨?_, 2 * (a + b), ?_⟩
    · have h := abs_add_le x y
      rw [pow_succ]
      linarith
    · calc (x + y) * 2 ^ (k + 1) = 2 * (x * 2 ^ k + y * 2 ^ k) := by
            rw [pow_succ]; ring
        _ = ((2 * (a + b) : ℤ) : ℚ) := by
            rw [ha, hb]; push_cast; ring
  have hsmall_mul : ∀ (k k' : ℕ) (x y : ℚ), Small k x → Small k' y →
      Small (k + k') (x * y) := by
    intro k k' x y hx hy
    obtain ⟨habsx, a, ha⟩ := hx
    obtain ⟨habsy, b, hb⟩ := hy
    refine ⟨?_, a * b, ?_⟩
    · rw [abs_mul, pow_add]
      exact mul_le_mul habsx habsy (abs_nonneg _)
        (pow_nonneg (by norm_num) k)
    · calc (x * y) * 2 ^ (k + k') = (x * 2 ^ k) * (y * 2 ^ k') := by
            rw [pow_add]; ring
        _ = ((a * b : ℤ) : ℚ) := by
            rw [ha, hb]; push_cast; ring
  have hsmall_mono : ∀ {k k' : ℕ}, k ≤ k' → ∀ (x : ℚ),
      Small k x → Small k' x := by
    intro k k' hk x h
    obtain ⟨habs, a, ha⟩ := h
    refine ⟨habs.trans (pow_le_pow_right₀ (by norm_num) hk),
      a * 2 ^ (k' - k), ?_⟩
    have hpow : (2 : ℚ) ^ k' = (2 : ℚ) ^ k * (2 : ℚ) ^ (k' - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    calc x * 2 ^ k' = (x * 2 ^ k) * (2 : ℚ) ^ (k' - k) := by
          rw [hpow]; ring
      _ = ((a * 2 ^ (k' - k) : ℤ) : ℚ) := by
          rw [ha]; push_cast; ring
  have herror_zero : ∀ b : ℕ, Error b 0 := by
    intro b
    refine ⟨0, ?_⟩
    simp only [Int.cast_zero, mul_zero, sub_zero, abs_zero]
    positivity
  have herror_neg : ∀ (b : ℕ) (e : ℚ), Error b e → Error b (-e) := by
    intro b e h
    obtain ⟨z, hz⟩ := h
    refine ⟨-z, ?_⟩
    have heq : (-e : ℚ) - 2 ^ b * ((-z : ℤ) : ℚ) =
        -(e - 2 ^ b * (z : ℚ)) := by
      push_cast
      ring
    rw [heq, abs_neg]
    exact hz
  have herror_mono : ∀ {b b' : ℕ}, b' ≤ b → ∀ (e : ℚ),
      Error b e → Error b' e := by
    intro b b' hb e h
    obtain ⟨z, hz⟩ := h
    refine ⟨z * 2 ^ (b - b'), ?_⟩
    have hpow : (2 : ℚ) ^ b = (2 : ℚ) ^ b' * (2 : ℚ) ^ (b - b') := by
      rw [← pow_add, Nat.add_sub_cancel' hb]
    calc |(e : ℚ) - 2 ^ b' * ((z * 2 ^ (b - b') : ℤ) : ℚ)|
        = |(e : ℚ) - 2 ^ b * (z : ℚ)| := by
          congr 1
          push_cast
          rw [hpow]
          ring
      _ ≤ ((2 : ℚ) ^ b)⁻¹ := hz
      _ ≤ ((2 : ℚ) ^ b')⁻¹ :=
          inv_anti₀ (by positivity)
            (pow_le_pow_right₀ (by norm_num) hb)
  have herror_add : ∀ (b : ℕ) (e e' : ℚ), Error (b + 1) e →
      Error (b + 1) e' → Error b (e + e') := by
    intro b e e' h h'
    obtain ⟨z, hz⟩ := h
    obtain ⟨z', hz'⟩ := h'
    refine ⟨2 * (z + z'), ?_⟩
    have hbound : 2 * ((2 : ℚ) ^ (b + 1))⁻¹ = ((2 : ℚ) ^ b)⁻¹ := by
      rw [pow_succ', mul_inv_rev, mul_comm ((2 : ℚ) ^ b)⁻¹ (2 : ℚ)⁻¹,
        ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), one_mul]
    have htri : |(e + e' : ℚ) - 2 ^ (b + 1) * ((z + z' : ℤ) : ℚ)|
        ≤ |(e : ℚ) - 2 ^ (b + 1) * (z : ℚ)| +
          |(e' : ℚ) - 2 ^ (b + 1) * (z' : ℚ)| := by
      have heq : (e + e' : ℚ) - 2 ^ (b + 1) * ((z + z' : ℤ) : ℚ) =
          ((e : ℚ) - 2 ^ (b + 1) * (z : ℚ)) +
            ((e' : ℚ) - 2 ^ (b + 1) * (z' : ℚ)) := by
        push_cast
        ring
      rw [heq]
      exact abs_add_le _ _
    have hpow : (2 : ℚ) ^ (b + 1) = 2 * (2 : ℚ) ^ b := by
      rw [pow_succ']
    calc |(e + e' : ℚ) - 2 ^ b * ((2 * (z + z') : ℤ) : ℚ)|
        = |(e + e' : ℚ) - 2 ^ (b + 1) * ((z + z' : ℤ) : ℚ)| := by
          congr 1
          push_cast
          rw [hpow]
          ring
      _ ≤ ((2 : ℚ) ^ (b + 1))⁻¹ + ((2 : ℚ) ^ (b + 1))⁻¹ :=
          htri.trans (add_le_add hz hz')
      _ = ((2 : ℚ) ^ b)⁻¹ := by
          rw [← two_mul, hbound]
  have herror_sign : ∀ (b : ℕ) (e ε : ℚ), Error b e →
      ε = 0 ∨ ε = 1 ∨ ε = -1 → Error b (e * ε) := by
    intro b e ε h hε
    rcases hε with rfl | rfl | rfl
    · simpa using herror_zero b
    · simpa using h
    · have : e * (-1 : ℚ) = -e := by ring
      rw [this]
      exact herror_neg b e h
  exact ⟨hsmall_zero, hsmall_one, hsmall_neg, hsmall_add, hsmall_mul,
    hsmall_mono, herror_zero, herror_neg, herror_mono, herror_add,
    herror_sign⟩
