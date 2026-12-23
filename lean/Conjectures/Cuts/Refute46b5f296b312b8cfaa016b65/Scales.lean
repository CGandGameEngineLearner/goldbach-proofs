import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Layout
-- SPDX-License-Identifier: Apache-2.0

/-!
# Integer scales for the double product problem
Take y to be the integral hundredth root of the number n of pairs.
The working sizes for the inner and outer matrix products are y^198
and y^80, respectively.
-/

namespace DoubleProduct

open Real

theorem root_scale (n b : ℕ) (hb : 2^100 ≤ b) (hn : b^100 ≤ n) :
    ∃ y : ℕ, b ≤ y ∧ y^100 ≤ n ∧ n ≤ y^101 := by
  have e : ∃ t : ℕ, n < t^100 := ⟨n+1, lt_of_lt_of_le (Nat.lt_succ_self n)
    (Nat.le_self_pow (by decide) _)⟩
  have h := Nat.find_spec e
  have hlt : b < Nat.find e := by
    by_contra! h'
    exact (not_lt_of_ge ((Nat.pow_le_pow_left h' 100).trans hn)) h
  let y := Nat.find e - 1
  have hy : b ≤ y := by unfold y; omega
  have h1 : y+1 = Nat.find e := by unfold y; omega
  refine ⟨y, hy, le_of_not_gt (Nat.find_min e (by omega)), ?_⟩
  calc
    n ≤ (y+1)^100 := by rw [h1]; exact h.le
    _ ≤ (2*y)^100 := Nat.pow_le_pow_left (by omega) 100
    _ = 2^100 * y^100 := mul_pow _ _ _
    _ ≤ y * y^100 := Nat.mul_le_mul_right _ (hb.trans hy)
    _ = y^101 := by rw [pow_succ y 100, mul_comm y]

theorem upper_size {n y k : ℕ} (hy : 2 ≤ y) (hn : n ≤ y^101)
    (hk : (k:ℝ) ≤ (n:ℝ)^((2:ℝ)+1/100)) : k ≤ y^205 := by
  have h : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have h' : (k:ℝ) ≤ (y:ℝ)^205 := by
    calc
      _ ≤ _ := hk
      _ ≤ ((y:ℝ)^101)^((2:ℝ)+1/100) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by norm_num)
      _ = (y:ℝ)^((101:ℕ)*(2+1/100:ℝ)) :=
        (Real.rpow_natCast_mul (by positivity) _ _).symm
      _ ≤ (y:ℝ)^((205:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
      _ = _ := Real.rpow_natCast _ _
  exact_mod_cast h'

theorem lower_size {n y u v : ℕ} (hn : y^100 ≤ n)
    (hk : (n:ℝ)^((2:ℝ)-1/100) ≤ (u:ℝ)*v) : y^199 ≤ u*v := by
  have h : (y:ℝ)^199 ≤ (u:ℝ)*v := by
    calc
      _ = (y:ℝ)^((199:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
      _ = (y:ℝ)^((100:ℕ)*(2-1/100:ℝ)) := by norm_num
      _ = ((y:ℝ)^100)^((2:ℝ)-1/100) := Real.rpow_natCast_mul (by positivity) _ _
      _ ≤ (n:ℝ)^((2:ℝ)-1/100) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by norm_num)
      _ ≤ _ := hk
  exact_mod_cast h

theorem enough_rows (y : ℕ) (hy : 2 ≤ y) (hlog : 100 ≤ Real.log y) :
    y^193 ≤ y^99 * rothNumberNat (y^99) := by
  have hp : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  have h : 4 * Real.sqrt (Real.log (((y^99:ℕ):ℝ))) ≤ 5 * Real.log y := by
    rw [Nat.cast_pow, Real.log_pow]
    have hh := Real.sq_sqrt (show 0 ≤ ((99:ℕ):ℝ)*Real.log y by positivity)
    by_contra! he
    have ht := mul_self_lt_mul_self (show 0 ≤ 5 * log (y:ℝ) by linarith) he
    norm_num at hh ht
    linarith only [ht, hh, hlog, mul_le_mul_of_nonneg_left hlog (show 0 ≤ log (y:ℝ) by linarith)]
  have hs : (y:ℝ)^94 ≤ (rothNumberNat (y^99) : ℝ) := by
    refine le_trans ?_ (Behrend.roth_lower_bound (N := y^99))
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_pow]
    rw [Nat.cast_pow, Real.log_pow] at h
    norm_num at h ⊢
    linarith
  rw [show y^193 = y^99 * y^94 by rw [← pow_add]]
  exact Nat.mul_le_mul_left _ (by exact_mod_cast hs)

end DoubleProduct
