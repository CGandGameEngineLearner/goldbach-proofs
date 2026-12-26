import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Focus

namespace F.Cup
open Finset

def partials (v : ℕ → ℕ) (n : ℕ) := ∑ j ∈ range n, 2^(32*j) * v j
theorem parts_lt (v : ℕ → ℕ) (n : ℕ) (h : ∀ j < n, v j < 2^32) :
    partials v n < 2^(32*n) := by
  induction n with
  | zero => simp [partials]
  | succ n ih =>
    have h₁ := ih (fun j hj => h j (by omega))
    have h₂ := Nat.mul_le_mul_left (2^(32*n)) (Nat.succ_le_of_lt (h n (by omega)))
    rw [Nat.mul_succ] at h₂
    rw [partials,sum_range_succ,← partials,Nat.mul_succ 32 n,pow_add]
    omega

theorem parts_eq (x n : ℕ) : partials (byteAt x) n = x % 2^(32*n) := by
  induction n with
  | zero => simp [partials,Nat.mod_one]
  | succ n ih =>
    rw [partials,sum_range_succ,← partials,ih,Nat.mul_succ 32 n,pow_add,Nat.mod_mul,
        byteAt,Nat.shiftRight_eq_div_pow]

theorem digit_parts (v : ℕ → ℕ) (n : ℕ) (h : ∀ j < n, v j < 2^32) (i : ℕ) (hi : i < n) :
    byteAt (partials v n) i = v i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h₁ := fun j (hj : j < n) => h j (by omega)
    rw [partials,sum_range_succ,← partials]
    by_cases q : i < n
    · have dvd : 2^(32*i)*2^32 ∣ (2:ℕ)^(32*n) := by
        rw [← pow_add]
        exact pow_dvd_pow _ (by omega)
      rw [byteAt,Nat.shiftRight_eq_div_pow,← Nat.mod_mul_right_div_self,
        Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dvd _),add_zero,Nat.mod_mod,
        Nat.mod_mul_right_div_self,← Nat.shiftRight_eq_div_pow,← byteAt]
      exact ih h₁ q
    · have he : i = n := by omega
      subst i
      rw [byteAt,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (parts_lt v n h₁),zero_add,Nat.mod_eq_of_lt (h n (by omega))]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 35000000 in
theorem validCode : ∀ x ∈ List.range 171,
    east x < 2^1152 ∧ west x < 2^1152 ∧
    ∀ j ∈ axes, byteAt (east x) j + byteAt (west x) j = 16777216 := by decide +kernel

theorem assess (m : ℕ) {i : ℕ} (hi : i < 36) :
    byteAt (scan m) i = ∑ x ∈ D, byteAt (signed m x) i := by
  let v := fun j => ∑ x ∈ D, byteAt (signed m x) j
  have e : partials v 36 = scan m := by
    unfold partials v
    simp only [Finset.mul_sum]
    rw [sum_comm]
    have su : scan m = ∑ x ∈ D, signed m x := by
      rw [D,← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
      rfl
    rw [su]
    apply sum_congr rfl
    intro x hx
    have h := validCode x (List.mem_range.mpr (mem_range.mp hx))
    change partials (byteAt (signed m x)) 36 = signed m x
    rw [parts_eq]
    apply Nat.mod_eq_of_lt
    change signed m x < 2^1152
    unfold signed
    split
    · exact h.2.1
    · exact h.1
  rw [← e]
  apply digit_parts _ _ _ i hi
  intro j hj
  have t : v j ≤ D.card • (16777216 : ℕ) := by
    apply sum_le_card_nsmul
    intro x hx
    have hd := (validCode x (List.mem_range.mpr (mem_range.mp hx))).2.2 j (List.mem_range.mpr hj)
    unfold signed
    split <;> omega
  rw [D,card_range,smul_eq_mul] at t
  omega

theorem coeff_eq (m : ℕ) {j : ℕ} (hj : j < 36) :
    coeff m j = ∑ x ∈ D, if m.testBit x then -z j x else z j x := by
  have c : (mid : ℤ) = ∑ _x ∈ D, (8388608 : ℤ) := by
    rw [sum_const,D,card_range]
    decide +kernel
  rw [coeff,assess m hj,Nat.cast_sum,c,← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  have ht := (validCode x (List.mem_range.mpr (mem_range.mp hx))).2.2 j (List.mem_range.mpr hj)
  unfold signed z
  split <;> omega
end F.Cup
