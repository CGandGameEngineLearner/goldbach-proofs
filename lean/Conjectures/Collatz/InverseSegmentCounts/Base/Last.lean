import Conjectures.Collatz.InverseSegmentCounts.Base.Actual

/-! The innermost odd predecessor need only be integral. The discrepancy
from replacing its count by the length is alternating. After a second
predecessor step the two allowed classes cancel over every six slots. -/
namespace IEB
open Finset Branch26

def delta (k n z : ℕ) : ℤ := scaled (k+1) n z - MX.F k 1 n z

theorem delta_step (k n z : ℕ) :
    delta (k+1) n z = 3 * ∑ i ∈ range n,
      if MX.valid (i+1) z then delta k (n-(i+1)) (MX.nxt (i+1) z) else 0 := by
  rw [delta,scaled_step,MX.F,← mul_sub,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  split <;> simp [delta]

theorem delta_zero (n z : ℕ) (hz : z % 3 ≠ 0) :
    delta 0 n z = if n % 2 = 0 then 0 else if z % 3 = 2 then 1 else -1 := by
  simp only [delta,scaled,MX.F,Nat.choose_one_right,Nat.sub_self,pow_zero,mul_one]
  induction n generalizing z with
  | zero => simp [F,wz]
  | succ n ih =>
    specialize ih (2*z) (by omega)
    rw [exact_step]
    by_cases h : legal 0 1 z
    · rw [ite_eq_left h,even_count _ _ (by
        have he := (legal_one _ _).mp h
        simp only [MX.nxt,pow_one]
        omega)]
      have he := (legal_one _ _).mp h
      split_ifs at * <;> omega
    · rw [ite_eq_right h]
      have he := mt (legal_one _ _).mpr h
      simp only [lt_self_iff_false,IsEmpty.forall_iff,and_true] at he
      split_ifs at * <;> omega

def blip (r z i : ℕ) : ℤ :=
  if r = i % 2 then
    if 2^(i+1)*z % 9 = 7 then 1 else if 2^(i+1)*z % 9 = 4 then -1 else 0
  else 0

theorem delta_one (n z : ℕ) :
    delta 1 n z = 3 * ∑ i ∈ range n, blip (n % 2) (z % 9) i := by
  rw [delta_step]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  simp only [blip,Nat.mul_mod_mod]
  by_cases hv : MX.valid (i+1) z
  · rw [ite_eq_left hv,delta_zero]
    · simp only [MX.valid,mem_insert,mem_singleton] at hv
      unfold MX.nxt
      split_ifs <;> omega
    · simp only [MX.valid,mem_insert,mem_singleton] at hv
      unfold MX.nxt
      omega
  · rw [ite_eq_right hv]
    simp only [MX.valid,mem_insert,mem_singleton] at hv
    split_ifs <;> omega

theorem cycle_table :
    ∀ z ∈ range 9, ∀ r ∈ range 2, (∑ i ∈ range 6, blip r z i) = 0 ∧
      ∀ m ∈ range 6, |∑ i ∈ range m, blip r z i| ≤ 1 := by decide +kernel

theorem blip_period (r z i : ℕ) : blip r z (6+i) = blip r z i := by
  have e : 2^(6+i+1)*z = 64*(2^(i+1)*z) := by
    rw [show 6+i+1=6+(i+1) by omega,pow_add,mul_assoc]
    rfl
  simp only [blip,e,show (6+i) % 2 = i % 2 by omega,
    show 64*(2^(i+1)*z) % 9 = 2^(i+1)*z % 9 by omega]

theorem blip_bound (n r z : ℕ) (hr : r < 2) (hz : z < 9) :
    |∑ i ∈ range n, blip r z i| ≤ 1 := by
  have h := cycle_table z (mem_range.mpr hz) r (mem_range.mpr hr)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 6
    · exact h.2 n (mem_range.mpr hn)
    obtain ⟨m,rfl⟩ : ∃ m, n = 6+m := ⟨n-6,by omega⟩
    rw [sum_range_add,h.1,zero_add]
    simp only [blip_period]
    exact ih m (by omega)
end IEB
