import Conjectures.TriangleLogSaving.Pb06.SafetyBase

/- Adapted from the-little-bee's Apache-2.0 Ow01 proof, commit 5d8301ba4,
lean/Conjectures/TriangleLogSaving/Ow01.lean and Ow01/{Frame,Triangles,Minors}.lean
in https://github.com/CGandGameEngineLearner/goldbach-proofs.
Changes for Pb06: a common 171-row inverse and a parametric certificate for
183 rows, with new graph, relation and minor checks for each of four families. -/

namespace PBGuard
open Finset

def ouPack (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => f 0 + 1099511627776 * ouPack (fun i => f (i+1)) n

def ouCoeff (V : ℕ → ℕ) (k i : ℕ) : ℤ :=
  (((V i >>> (40*k)) % 1099511627776 : ℕ) : ℤ) - 67108864

def ouGoal (b k x : ℕ) : ℤ := if x = b+k then 13547760 else 0

def ouInvTest (V : ℕ → ℕ) (b m bias : ℕ) : Bool :=
  ((List.range 183).all fun i =>
    (((V i : ℤ) - bias) == ouPack (fun k => ouCoeff V k i) m) &&
      (List.range m).all fun k => decide ((ouCoeff V k i).natAbs ≤ 67108864) && (decide (i < 171) || ouCoeff V k i == 0)) &&
  ((List.range 171).all fun x =>
    ouDot tbl0 (fun i => (V i : ℤ) - bias) x == ouPack (fun k => ouGoal b k x) m)

private theorem ouDot_pack (f : ℕ → ℕ → ℤ) (x m : ℕ) :
    ouDot tbl0 (fun i => ouPack (fun k => f k i) m) x =
      ouPack (fun k => ouDot tbl0 (f k) x) m := by
  induction m generalizing f with
  | zero => simp [ouDot_sum tbl0,ouPack]
  | succ m ih =>
    conv_rhs => rw [ouPack]
    change _ = ouDot tbl0 (f 0) x + 1099511627776 * ouPack (fun k => ouDot tbl0 ((fun t => f (t+1)) k) x) m
    rw [← ih (fun t => f (t+1)), ouDot_sum tbl0, ouDot_sum tbl0, ouDot_sum tbl0, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [ouPack]
    by_cases h : (ouRM tbl0 i).testBit x = true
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

private theorem ouDot_small (f : ℕ → ℤ) (hf : ∀ i < 183, (f i).natAbs ≤ 67108864)
    (b k x : ℕ) :
    -1099511627776 < ouDot tbl0 f x - ouGoal b k x ∧
      ouDot tbl0 f x - ouGoal b k x < 1099511627776 := by
  let g (i : ℕ) := if (ouRM tbl0 i).testBit x then -f i else f i
  have hlo : ∑ _i ∈ range 183, (-67108864:ℤ) ≤ ∑ i ∈ range 183, g i := by
    refine sum_le_sum fun i hi => ?_
    have := hf i (mem_range.mp hi)
    dsimp [g]
    split <;> omega
  have hhi : ∑ i ∈ range 183, g i ≤ ∑ _i ∈ range 183, (67108864:ℤ) := by
    refine sum_le_sum fun i hi => ?_
    have := hf i (mem_range.mp hi)
    dsimp [g]
    split <;> omega
  rw [sum_const, card_range, nsmul_eq_mul] at hlo hhi
  change (-1099511627776:ℤ) < ouAcc g 183 - ouGoal b k x ∧ ouAcc g 183 - ouGoal b k x < _
  rw [ouAcc_sum]
  unfold ouGoal
  split <;> omega

def ouSpan (x : ℕ) : Prop :=
  ∃ f : ℕ → ℤ, (∀ i < 183, 171 ≤ i → f i = 0) ∧ ∀ y < 171, ouDot tbl0 f y = if y = x then 13547760 else 0

theorem ouInv_sound {V : ℕ → ℕ} {b m bias : ℕ} (h : ouInvTest V b m bias = true)
    (x : ℕ) (hx : b ≤ x) (hm : x < b+m) : ouSpan x := by
  unfold ouInvTest at h
  obtain ⟨hi,hj⟩ := Bool.and_eq_true _ _ |>.mp h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hi hj
  refine ⟨ouCoeff V (x-b),?_,fun y hy => ?_⟩
  · intro i hil hh
    have ht := ((hi i hil).2 (x-b) (by omega)).2
    simpa only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq, not_lt_of_ge hh, false_or] using ht
  have h1 : ouDot tbl0 (fun i => ouPack (fun k => ouCoeff V k i) m) y =
      ouPack (fun k => ouGoal b k y) m := by
    rw [← hj y hy,ouDot_sum tbl0,ouDot_sum tbl0]
    refine sum_congr rfl fun i hi' => ?_
    rw [(hi i (mem_range.mp hi')).1]
  rw [ouDot_pack (ouCoeff V)] at h1
  have h2 := ouPack_inj _ _ _ h1 (fun k hk =>
    ouDot_small _ (fun i il => ((hi i il).2 k hk).1) b k y) (x-b) (by omega)
  simpa only [ouGoal, Nat.add_sub_of_le hx] using h2

theorem ouDot_full (hs : ∀ x < 171, ouSpan x)
    (w : ℕ → ℝ) (hw : ∀ i < 171, ouLin (ouRow tbl0 i) w = 0) :
    ∀ x ∈ range 171, w x = 0 := by
  intro x hx
  obtain ⟨f,hz,hf⟩ := hs x (mem_range.mp hx)
  have h : ∑ y ∈ range 171, (ouDot tbl0 f y : ℝ) * w y = 0 := by
    rw [← ouDot_real tbl0]
    refine sum_eq_zero fun i hi => ?_
    by_cases hl : i < 171
    · rw [hw i hl,mul_zero]
    · rw [hz i (mem_range.mp hi) (by omega), Int.cast_zero,zero_mul]
  rw [sum_eq_single_of_mem x hx, hf x (mem_range.mp hx), ite_eq_left rfl] at h
  · exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  · intro y hy hyx
    rw [hf y (mem_range.mp hy), ite_eq_right hyx, Int.cast_zero,zero_mul]

end PBGuard
