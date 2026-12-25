import Mathlib

/-!
Elementary facts used by the digit-length assembly:
the digit count of a positive integer, a discrete crossing lemma, and
polynomial growth against powers of two.
-/

namespace SurfaceDigitLength

/-- Number of base `b` digits of `|z|`, with zero digits for `0` (as in the task). -/
def dig (b : ℕ) (z : ℤ) : ℕ := if z = 0 then 0 else Nat.log b z.natAbs + 1

lemma dig_of_pos {b : ℕ} {z : ℤ} (hz : 0 < z) : dig b z = Nat.log b z.toNat + 1 := by
  have h1 : z ≠ 0 := hz.ne'
  have h2 : z.natAbs = z.toNat := by omega
  simp [dig, h1, h2]

/-- `z < b ^ dig b z` for positive `z`. -/
lemma lt_pow_dig {b : ℕ} (hb : 2 ≤ b) {z : ℤ} (hz : 0 < z) : z < (b : ℤ) ^ dig b z := by
  rw [dig_of_pos hz]
  have h := Nat.lt_pow_succ_log_self (by omega : 1 < b) z.toNat
  have h2 : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz.le
  rw [← h2]
  exact_mod_cast h

/-- `b ^ (dig b z - 1) ≤ z` for positive `z`. -/
lemma pow_dig_le {b : ℕ} {z : ℤ} (hz : 0 < z) : (b : ℤ) ^ (dig b z - 1) ≤ z := by
  rw [dig_of_pos hz]
  have hne : z.toNat ≠ 0 := by omega
  have h := Nat.pow_log_le_self b hne
  have h2 : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz.le
  rw [← h2, Nat.add_sub_cancel]
  exact_mod_cast h

lemma dig_mono {b : ℕ} {z w : ℤ} (hz : 0 < z) (hzw : z ≤ w) : dig b z ≤ dig b w := by
  rw [dig_of_pos hz, dig_of_pos (lt_of_lt_of_le hz hzw)]
  have : z.toNat ≤ w.toNat := by omega
  exact Nat.add_le_add_right (Nat.log_mono_right this) 1

/-- If `z < b ^ s` with `z > 0`, then `dig b z ≤ s`. -/
lemma dig_le_of_lt_pow {b : ℕ} {z : ℤ} (hz : 0 < z) {s : ℕ} (h : z < (b : ℤ) ^ s) :
    dig b z ≤ s := by
  rw [dig_of_pos hz]
  have hne : z.toNat ≠ 0 := by omega
  have h2 : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz.le
  have h3 : z.toNat < b ^ s := by
    have : (z.toNat : ℤ) < ((b ^ s : ℕ) : ℤ) := by rw [h2]; exact_mod_cast h
    exact_mod_cast this
  have := Nat.log_lt_of_lt_pow hne h3
  omega

/-- Discrete crossing: a monotone function starting positive and eventually below the
identity has a fixed point. -/
lemma crossing (g : ℕ → ℕ) (hmono : ∀ s, g s ≤ g (s + 1)) (h0 : 0 < g 0)
    (hev : ∃ s, g s < s) : ∃ s, g s = s := by
  classical
  let s0 := Nat.find hev
  have hs0 : g s0 < s0 := Nat.find_spec hev
  have hne : s0 ≠ 0 := by
    intro h
    rw [h] at hs0
    omega
  obtain ⟨s', hs'⟩ : ∃ s', s0 = s' + 1 := ⟨s0 - 1, by omega⟩
  have hmin : ¬ g s' < s' := Nat.find_min hev (by omega)
  have h1 := hmono s'
  rw [← hs'] at h1
  exact ⟨s', by omega⟩

/-- Polynomial growth loses against powers of two. -/
lemma exists_mul_pow_lt_two_pow (A j : ℕ) : ∃ n : ℕ, 2 ≤ n ∧ A * n ^ j < 2 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt j (by norm_num : (1 : ℝ) < 2)
  have hpos : (0 : ℝ) < 1 / ((A : ℝ) + 1) := by positivity
  have hev := (h.eventually (gt_mem_nhds hpos)).and (Filter.eventually_ge_atTop 2)
  obtain ⟨n, hn, hn2⟩ := hev.exists
  refine ⟨n, hn2, ?_⟩
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hA : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ h2n hA, one_mul] at hn
  have key : (A : ℝ) * (n : ℝ) ^ j < 2 ^ n := by
    have : (0 : ℝ) ≤ (n : ℝ) ^ j := by positivity
    nlinarith
  exact_mod_cast key

end SurfaceDigitLength
