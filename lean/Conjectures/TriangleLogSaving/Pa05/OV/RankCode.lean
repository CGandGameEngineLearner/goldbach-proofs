import Conjectures.TriangleLogSaving.Pa05.OV.Inv
import Conjectures.TriangleLogSaving.Pa05.OV.Incidence
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int

/- SPDX-License-Identifier: Apache-2.0
The packed signed measurements follow the OV01 modification of
lausegeorge's Nx01, goldbach-proofs commit
88b09b7f12c5d2683f88a6d290bc242fe1374961.
This proof uses base 2^48 to verify all 171 coordinates simultaneously. -/

namespace XFour.Digit
open Finset

def B : ℤ := 2^48

def code (S : Finset ℕ) : ℕ := ∑ x ∈ S, 2^(48*x)

def rowCode (i : ℕ) : ℤ := (code D : ℤ) - 2 * (code (r i) : ℤ)

def total (j : ℕ) : ℤ := ((List.range 181).map fun i => adj j i * rowCode i).sum

def target (j : ℕ) : ℤ :=
  if j < 171 then denominator * ((2^(48*j) : ℕ) : ℤ) else 0

def response (j x : ℕ) : ℤ := ∑ i ∈ I, if x ∈ r i then -adj j i else adj j i

theorem code_eq (S : Finset ℕ) : (code S : ℤ) = ∑ x ∈ S, B^x := by
  unfold code
  rw [Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,B,pow_mul]

theorem row_eq (i : ℕ) (hi : i ∈ I) :
    rowCode i = ∑ x ∈ D, if x ∈ r i then -(B^x) else B^x := by
  have hfilter : r i = D.filter (fun x => x ∈ r i) := by
    ext x
    rw [mem_filter]
    exact ⟨fun h => ⟨(rowOK i hi).1 h,h⟩,fun h => h.2⟩
  unfold rowCode
  rw [code_eq,code_eq,hfilter,sum_filter,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  by_cases h : x ∈ r i
  · simp [h,hx]; ring
  · simp [h]

theorem total_eq (j : ℕ) : total j = ∑ x ∈ D, response j x * B^x := by
  unfold total response
  have hc : (List.range 181).toFinset = I := by ext i; simp [I]
  rw [← List.sum_toFinset _ List.nodup_range,hc]
  simp only [sum_mul]
  rw [sum_comm (s := D)]
  refine sum_congr rfl fun i hi => ?_
  rw [row_eq i hi,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ r i <;> simp [h]

theorem target_eq (j : ℕ) :
    target j = ∑ x ∈ D, (if j = x then denominator else 0) * B^x := by
  unfold target
  by_cases hj : j < 171
  · rw [ite_eq_left hj,sum_eq_single_of_mem j (show j ∈ D from mem_range.mpr hj)]
    · rw [ite_eq_left rfl, Nat.cast_pow, Nat.cast_ofNat, B, pow_mul]
    · intro x _ hx
      rw [ite_eq_right (Ne.symm hx),zero_mul]
  · rw [ite_eq_right hj]
    refine (sum_eq_zero fun x hx => ?_).symm
    have hne : j ≠ x := fun e => hj (e.symm ▸ mem_range.mp hx)
    rw [ite_eq_right hne,zero_mul]

theorem coeff_bound (j i : ℕ) : |adj j i| ≤ 2147483648 := by
  have h := Nat.mod_lt ((packed.getD j 0) >>> (32 * i)) (by decide : 0 < 4294967296)
  rw [abs_le]
  unfold adj
  omega

theorem response_le (j x : ℕ) :
    |response j x| ≤ 181 * 2147483648 := by
  unfold response
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _i ∈ I, (2147483648:ℤ) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hx : x ∈ r i <;> simpa [hx] using coeff_bound j i
    _ = 181 * 2147483648 := by simp [I]

theorem separate (n : ℕ) (g : ℕ → ℤ)
    (hb : ∀ i ∈ range n, |g i| < B)
    (hz : (∑ i ∈ range n, g i * B^i) = 0) :
    ∀ i ∈ range n, g i = 0 := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    have hs : (∑ i ∈ range n, g (i+1) * B^(i+1)) =
        B * ∑ i ∈ range n, g (i+1) * B^i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [pow_succ]
      ring
    rw [sum_range_succ',hs,pow_zero,mul_one] at hz
    have hd : B ∣ g 0 := by
      refine ⟨-(∑ i ∈ range n, g (i+1) * B^i), ?_⟩
      rw [mul_neg]
      exact eq_neg_of_add_eq_zero_right hz
    have h0 := Int.eq_zero_of_abs_lt_dvd hd (hb 0 (mem_range.mpr (Nat.succ_pos _)))
    rw [h0,add_zero] at hz
    have hsum := (mul_eq_zero.mp hz).resolve_left (by decide)
    rintro (_|i) hi
    · exact h0
    · exact ih (fun j => g (j+1)) (fun j hj =>
        hb (j+1) (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hj)))) hsum i
          (mem_range.mpr (Nat.succ_lt_succ_iff.mp (mem_range.mp hi)))

theorem verified {j : ℕ} (h : total j = target j) {x : ℕ} (hx : x ∈ D) :
    (∑ i ∈ I, adj j i) - 2 * (∑ i ∈ pts x, adj j i) =
      if j = x then denominator else 0 := by
  let f (y : ℕ) := response j y - if j = y then denominator else 0
  have hn (y : ℕ) (_hy : y ∈ D) : |f y| < B := by
    have hm := response_le j y
    rw [abs_le] at hm
    rw [abs_lt]
    unfold f B denominator
    split <;> omega
  have hz : (∑ y ∈ D, f y * B^y) = 0 := by
    simp only [f,sub_mul,sum_sub_distrib]
    rw [←total_eq,←target_eq,h,sub_self]
  have hh := sub_eq_zero.mp (separate 171 f hn hz x hx)
  rw [←ptsOK x hx,sum_filter,mul_sum,←sum_sub_distrib,←hh]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : x ∈ r i
  · simp [h]; ring
  · simp [h]

end XFour.Digit

