import Mathlib

/-- Restores the registered lemma `L-log-rank-hadamard-parameters`. -/

theorem Conjectures.LogRank.HadamardParameters :
    ∀ t : ℕ, 3 ≤ t → let n := 2^t-1; let k := 2^(t-1)-1; n^2*(n-1) < 8*k*(n-k)*(n-2) := by
  intro t ht
  dsimp only
  have h2t : 2 ^ t = 2 * 2 ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega]
    rw [pow_succ]
    ring
  generalize hr : 2 ^ (t - 1) = r at h2t ⊢
  have hr4 : 4 ≤ r := by
    rw [← hr]
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [h2t]
  have e1 : 2 * r - 1 - 1 = 2 * r - 2 := by omega
  have e2 : 2 * r - 1 - (r - 1) = r := by omega
  have e3 : 2 * r - 1 - 2 = 2 * r - 3 := by omega
  rw [e1, e2, e3]
  zify
  have c1 : ((2 * r - 1 : ℕ) : ℤ) = 2 * (r : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
    push_cast
    ring
  have c2 : ((2 * r - 2 : ℕ) : ℤ) = 2 * (r : ℤ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * r)]
    push_cast
    ring
  have c3 : ((2 * r - 3 : ℕ) : ℤ) = 2 * (r : ℤ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 2 * r)]
    push_cast
    ring
  have c4 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r)]
    push_cast
    ring
  rw [c1, c2, c3, c4]
  have hrZ : (4 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr4
  nlinarith [sq_nonneg ((r : ℤ) - 3)]
