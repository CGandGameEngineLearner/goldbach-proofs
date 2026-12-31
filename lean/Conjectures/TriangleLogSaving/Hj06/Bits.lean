import Conjectures.TriangleLogSaving.Hj06.Rank
import Mathlib.Data.Nat.Bitwise

namespace H6

theorem low_choice (x : ℕ) (hx : x ≠ 0) :
    ∃ j : ℕ, x.testBit j = true ∧ low x = 2^j := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases he : x % 2 = 1
    · refine ⟨0, Nat.mod_two_eq_one_iff_testBit_zero.mp he, ?_⟩
      change x ^^^ (x &&& (x - 1)) = 1
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_xor, Nat.testBit_and]
      cases j with
      | zero =>
        rw [Nat.mod_two_eq_one_iff_testBit_zero.mp he,
          Nat.mod_two_eq_zero_iff_testBit_zero.mp (by omega : (x-1) % 2 = 0)]
        rfl
      | succ j =>
        rw [Nat.testBit_add_one, Nat.testBit_add_one, show (x-1)/2 = x/2 by omega,
          Nat.testBit_add_one, show (1:ℕ)/2 = 0 by rfl, Nat.zero_testBit]
        cases (x/2).testBit j <;> rfl
    · obtain ⟨j,hj,hlo⟩ := ih (x/2) (Nat.div_lt_self (by omega) (by decide)) (by omega)
      refine ⟨j+1, by rw [Nat.testBit_add_one]; exact hj, ?_⟩
      change x ^^^ (x &&& (x-1)) = 2^(j+1)
      apply Nat.eq_of_testBit_eq
      intro u
      rw [Nat.testBit_xor, Nat.testBit_and]
      cases u with
      | zero =>
        rw [Nat.mod_two_eq_zero_iff_testBit_zero.mp (by omega : x % 2 = 0),
          Nat.testBit_two_pow_of_ne (by omega : j+1 ≠ 0)]
        rfl
      | succ u =>
        rw [Nat.testBit_add_one, Nat.testBit_add_one, show (x-1)/2 = x/2-1 by omega,
          ← Nat.testBit_and, ← Nat.testBit_xor, Nat.testBit_two_pow]
        change (low (x/2)).testBit u = _
        rw [hlo, Nat.testBit_two_pow]
        simp

theorem stripe_hit (n i : ℕ) :
    (stripe n).testBit i = true ↔ ∃ j < n, i = 128*j := by
  induction n generalizing i with
  | zero => simp [stripe]
  | succ n ih =>
    change (((stripe n) <<< 128) ||| 1).testBit i = true ↔ _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, ih, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro (⟨hi,j,hj,e⟩ | rfl)
      · exact ⟨j+1,by omega,by omega⟩
      · exact ⟨0,by omega,by omega⟩
    · rintro ⟨j,hj,e⟩
      cases j with
      | zero => right; omega
      | succ j => exact .inl ⟨by omega,j,by omega,by omega⟩

private theorem sparse_split (x n : ℕ) :
    x &&& stripe (n+1) =
      2^128 * ((x / 2^128) &&& stripe n) + (x.testBit 0).toNat := by
  have ht : (x.testBit 0).toNat < 2^128 := by cases x.testBit 0 <;> decide
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_two_pow_mul_add _ ht, Nat.testBit_and]
  split
  · next hi =>
      rw [Nat.testBit_bool_toNat]
      by_cases he : i = 0
      · subst i
        rw [(stripe_hit _ _).mpr ⟨0,by omega,rfl⟩]
        simp
      · have hz : (stripe (n+1)).testBit i = false := by
          rw [Bool.eq_false_iff, Ne, stripe_hit]
          rintro ⟨j,_,hj⟩
          omega
        simp [hz,he]
  · next hi =>
      rw [Nat.testBit_and, Nat.testBit_div_two_pow, show i-128+128=i by omega]
      have eq : (stripe (n+1)).testBit i = (stripe n).testBit (i-128) := by
        rw [Bool.eq_iff_iff, stripe_hit, stripe_hit]
        constructor
        · rintro ⟨j,hj,e⟩
          exact ⟨j-1,by omega,by omega⟩
        · rintro ⟨j,hj,e⟩
          exact ⟨j+1,by omega,by omega⟩
      rw [eq]

theorem sparse_product (n x r j t : ℕ) (hr : r < 2^128) (hj : j < n) (ht : t < 128) :
    ((x &&& stripe n) * r).testBit (128*j+t) =
      (x.testBit (128*j) && r.testBit t) := by
  induction n generalizing j x with
  | zero => omega
  | succ n ih =>
    have ht' : (x.testBit 0).toNat * r < 2^128 := by
      cases x.testBit 0
      · simp
      · simpa using hr
    rw [sparse_split, Nat.add_mul, Nat.mul_assoc, Nat.testBit_two_pow_mul_add _ ht']
    cases j with
    | zero =>
      rw [ite_eq_left (by omega), Nat.mul_zero, Nat.zero_add]
      cases x.testBit 0 <;> simp
    | succ j =>
      rw [ite_eq_right (by omega), show 128*(j+1)+t-128 = 128*j+t by omega,
        ih (x/2^128) j (by omega), Nat.testBit_div_two_pow, show 128*j+128 = 128*(j+1) by omega]

theorem cut_value : cut = 2^128-1 := by decide

theorem hit_row {i x : ℕ} (h : hits i x ≠ 0) :
    ∃ j < 127, x.testBit (128*j+i) = true ∧
      ∀ t < 128, (pivot x (hits i x)).testBit t = x.testBit (128*j+t) := by
  obtain ⟨k,hk,hk'⟩ := low_choice _ h
  change ((x >>> i) &&& stripe 127).testBit k = true at hk
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true, stripe_hit] at hk
  obtain ⟨ha,j,hj,rfl⟩ := hk
  refine ⟨j,hj,by rwa [Nat.add_comm],?_⟩
  intro t ht
  change ((x / low (hits i x)) &&& cut).testBit t = _
  rw [hk', Nat.testBit_and, cut_value, Nat.testBit_two_pow_sub_one,
    decide_eq_true ht, Bool.and_true, Nat.testBit_div_two_pow, Nat.add_comm]

theorem step_bit (i x j t : ℕ) (hj : j < 127) (ht : t < 128) :
    (step i x).testBit (128*j+t) =
     (x.testBit (128*j+t) ^^ (x.testBit (128*j+i) && (pivot x (hits i x)).testBit t)) := by
  have hr : pivot x (hits i x) < 2^128 := Nat.and_lt_two_pow _ (by decide : cut < 2^128)
  change (x ^^^ (((x >>> i) &&& stripe 127) * pivot x (hits i x))).testBit _ = _
  rw [Nat.testBit_xor, sparse_product _ _ _ _ _ hr hj ht, Nat.testBit_shiftRight,
    Nat.add_comm i (128*j)]

end H6
