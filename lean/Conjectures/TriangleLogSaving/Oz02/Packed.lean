import Conjectures.TriangleLogSaving.Oz02.Minor

/- Uses and adapts the Apache-2.0 TriangleLogSaving Ow01 certificate method.
   The table, projected equations and all checks here are specific to Oz02. -/

namespace OZFinite
open Finset

def restricted (P : ℕ → ℕ) (k r i : ℕ) : ℤ :=
  if included k i then ouK P r i else 0

def ouPack (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => f 0 + 1099511627776 * ouPack (fun i => f (i+1)) n

private theorem ouDot_pack (f : ℕ → ℕ → ℤ) (x m : ℕ) :
    ouDot (fun i => ouPack (fun k => f k i) m) x =
      ouPack (fun k => ouDot (f k) x) m := by
  induction m generalizing f with
  | zero => simp [ouDot_sum,ouPack]
  | succ m ih =>
    conv_rhs => rw [ouPack]
    change _ = ouDot (f 0) x + 1099511627776 * ouPack (fun k => ouDot ((fun t => f (t+1)) k) x) m
    rw [← ih (fun t => f (t+1)), ouDot_sum, ouDot_sum, ouDot_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [ouPack]
    by_cases h : (ouRM i).testBit x = true
    · simp only [h, ite_true]
      ring
    · simp [h]

private theorem ouPack_inj (f g : ℕ → ℤ) (m : ℕ)
    (h : ouPack f m = ouPack g m)
    (hsmall : ∀ k < m, -1099511627776 < f k - g k ∧ f k - g k < 1099511627776) :
    ∀ k < m, f k = g k := by
  induction m generalizing f g with
  | zero => simp
  | succ m ih =>
    rw [ouPack, ouPack] at h
    have h0 := hsmall 0 (Nat.succ_pos _)
    have h1 : f 0 = g 0 := by omega
    intro k hk
    cases k with
    | zero => exact h1
    | succ k =>
      exact ih (fun j => f (j+1)) (fun j => g (j+1)) (by omega)
        (fun j hj => hsmall (j+1) (Nat.succ_lt_succ hj)) k (Nat.lt_of_succ_lt_succ hk)

private theorem ouDot_small (f : ℕ → ℤ) (hf : ∀ i < 187, (f i).natAbs ≤ 4294967296)
    (x : ℕ) :
    -1099511627776 < ouDot f x ∧
      ouDot f x < 1099511627776 := by
  let g (i : ℕ) := if (ouRM i).testBit x then -f i else f i
  have hlo : ∑ _i ∈ range 187, (-4294967296:ℤ) ≤ ∑ i ∈ range 187, g i := by
    refine sum_le_sum fun i hi => ?_
    have := hf i (mem_range.mp hi)
    dsimp [g]
    split <;> omega
  have hhi : ∑ i ∈ range 187, g i ≤ ∑ _i ∈ range 187, (4294967296:ℤ) := by
    refine sum_le_sum fun i hi => ?_
    have := hf i (mem_range.mp hi)
    dsimp [g]
    split <;> omega
  rw [sum_const, card_range, nsmul_eq_mul] at hlo hhi
  rw [ouDot_sum]
  change (-1099511627776:ℤ) < ∑ i ∈ range 187, g i ∧ ∑ i ∈ range 187, g i < 1099511627776
  omega

def packed (P : ℕ → ℕ) (k i : ℕ) : ℤ :=
  ouPack (fun r => restricted P k r i) 6

def six (P : ℕ → ℕ) (k : ℕ) : Bool :=
  ((List.range 187).all fun i =>
    (List.range 6).all fun r => decide ((restricted P k r i).natAbs ≤ 4294967296)) &&
  ((List.range 171).all fun x => ouDot (packed P k) x == 0)

theorem six_sound (P : ℕ → ℕ) (k : ℕ) (h : six P k = true) (r : ℕ) (hr : r < 6) :
    ∀ x < 171, ouDot (restricted P k r) x = 0 := by
  simp only [six, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    beq_iff_eq] at h
  intro x hx
  have ht := h.2 x hx
  unfold packed at ht
  rw [ouDot_pack (restricted P k)] at ht
  have zero : ouPack (fun _ => 0) 6 = 0 := by decide
  refine ouPack_inj _ (fun _ => 0) 6 (ht.trans zero.symm) ?_ r hr
  intro j hj
  rw [sub_zero]
  exact ouDot_small _ (fun i hi => h.1 i hi j hj) x

theorem orthogonal (P : ℕ → ℕ) (k : ℕ) (h : six P k = true) (d : ℕ → ℝ) :
    ∀ r < 6, ∑ i ∈ range 187, (ouK P r i : ℝ) *
      (if included k i then ouLin (ouRow i) d else 0) = 0 := by
  intro r hr
  have hk := six_sound P k h r hr
  calc
    _ = ∑ i ∈ range 187, (restricted P k r i : ℝ) * ouLin (ouRow i) d := by
      refine sum_congr rfl fun i _ => ?_
      by_cases t : included k i = true <;> simp [restricted, t]
    _ = 0 := by
      rw [ouDot_real]
      exact sum_eq_zero fun x hx => by
        rw [hk x (mem_range.mp hx), Int.cast_zero, zero_mul]

end OZFinite
