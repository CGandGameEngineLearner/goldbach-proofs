import Conjectures.TriangleLogSaving.Oe02.ModelBase
import Conjectures.TriangleLogSaving.Oe02.Row

/-!
For a point mask z, its row mask marks the rows meeting z an odd
number of times.  To recover z from this mask, the table G acts as a
linear section up to a correction in C.  Both the section and the parity
check are verified on the 171 individual points.
-/
namespace OE
open Finset JG13KPrime

lemma C_xor {i j : ℕ} (hi : i < 8) (hj : j < 8) :
    C (i ^^^ j) = C i ^^^ C j := by
  have h : rangeAll 8 (fun a => rangeAll 8 fun b => C (a ^^^ b) == (C a ^^^ C b)) = true :=
    by decide +kernel
  exact eq_of_beq ((rangeAll_eq_true_iff _ _).mp ((rangeAll_eq_true_iff _ _).mp h i hi) j hj)

noncomputable def rowMask (z : ℕ) : ℕ :=
  listMask ((I.filter (fun i => rowParity z i = 1)).toList) 0

lemma rowMask_bit (z i : ℕ) :
    (rowMask z).testBit i = true ↔ i ∈ I ∧ rowParity z i = 1 := by
  rw [rowMask, listMask_zero_testBit, List.contains_iff_mem, mem_toList, mem_filter]

lemma dig_rowMask (z i : ℕ) :
    dig (rowMask z) i = if i ∈ I then rowParity z i else 0 := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  unfold dig
  simp only [rowMask_bit]
  rcases h (rowParity z i) with he | he <;> simp [he]

lemma rowMask_bound (z : ℕ) : rowMask z < 2^175 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  exact Bool.eq_false_iff.mpr (fun h => hi.not_gt (mem_range.mp ((rowMask_bit z i).mp h).1))

lemma rowMask_xor (v w : ℕ) : rowMask (v ^^^ w) = rowMask v ^^^ rowMask w := by
  apply dig_ext
  intro i
  rw [Bridge.dig_xor, dig_rowMask, dig_rowMask, dig_rowMask]
  by_cases hi : i ∈ I <;> simp [hi, rowParity, Bridge.dig_xor, sum_add_distrib]

private lemma row_as_sum (z : ℕ) {i : ℕ} (hi : i ∈ I) :
    rowParity z i = ∑ x ∈ D, dig (B i) x * dig z x := by
  have h : row i = D.filter (fun x => (B i).testBit x) := by
    ext x
    by_cases hx : x ∈ D
    · rw [mem_filter, and_iff_right hx]
      exact mem_row (mem_range.mp hi) (mem_range.mp hx)
    · exact iff_of_false (fun he => hx (row_sub i he)) (fun he => hx (mem_filter.mp he).1)
  rw [rowParity, h, dig_mul_sum]

private def column (A : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if (B n).testBit x then column A x n ^^^ A n else column A x n

private lemma column_spec (A : ℕ → ℕ) (x k n : ℕ) :
    dig (column A x n) k = ∑ i ∈ range n, dig (B i) x * dig (A i) k := by
  induction n with
  | zero => simp [column, dig_zero]
  | succ n ih =>
    rw [column, sum_range_succ, ← ih]
    split
    · next h => rw [Bridge.dig_xor]; simp [dig,h]
    · next h => simp [dig,h]

private def delta (x : ℕ) : ℕ :=
  if x == 167 then 6 else if x == 169 then 1 else if x == 170 then 4 else 0

private def checkColumn (x : ℕ) : Bool :=
  decide (delta x < 8) &&
    (column G x 175 == (2^x ^^^ C (delta x))) && (column ep x 175 == 128)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkColumn_ok : rangeAll 171 checkColumn = true := by decide +kernel

private lemma column_eval {x : ℕ} (hx : x ∈ D) :
    delta x < 8 ∧ column G x 175 = 2^x ^^^ C (delta x) ∧ column ep x 175 = 128 := by
  have h := (rangeAll_eq_true_iff _ _).mp checkColumn_ok x (mem_range.mp hx)
  simpa only [checkColumn, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] using h

private lemma expand_fold (A : ℕ → ℕ) (z : ℕ) {l : List ℕ} (hl : l.Nodup)
    (he : l.toFinset = support (rowMask z)) (k : ℕ) :
    dig (fold A l) k = ∑ x ∈ D, dig z x * dig (column A x 175) k := by
  rw [dig_fold A l hl, he, support, ← dig_mul_sum]
  simp_rw [column_spec, mul_sum]
  rw [sum_comm (s := D)]
  apply sum_congr rfl
  intro i hi
  rw [dig_rowMask, ite_eq_left hi, row_as_sum z hi, sum_mul]
  apply sum_congr rfl
  intro x _
  ring

private lemma correction_sum (s : Finset ℕ) (hs : s ⊆ D) :
    ∃ c < 8, ∀ k, ∑ x ∈ s, dig (C (delta x)) k = dig (C c) k := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, by decide, ?_⟩
    intro k
    rw [sum_empty, show C 0 = 0 by decide +kernel, dig_zero]
  | @insert x s hx ih =>
    obtain ⟨c, hc, he⟩ := ih ((subset_insert _ _).trans hs)
    have hd := (column_eval (hs (mem_insert_self x s))).1
    refine ⟨delta x ^^^ c, Nat.xor_lt_two_pow (n := 3) hd hc, ?_⟩
    intro k
    rw [sum_insert hx, C_xor hd hc, Bridge.dig_xor, he]

private lemma point_expansion {z : ℕ} (hz : z < 2^171) (k : ℕ) :
    ∑ x ∈ D, dig z x * dig (2^x) k = dig z k := by
  rw [sum_eq_single k]
  · simp [dig]
  · intro x _ hx
    simp [dig, hx]
  · intro hk
    have hle : 171 ≤ k := le_of_not_gt fun hh => hk (mem_range.mpr hh)
    have hf := Nat.testBit_lt_two_pow (hz.trans_le (pow_le_pow_right₀ (by decide) hle))
    simp [dig, hf]

lemma rowMask_lift {z : ℕ} (hz : z < 2^171) {l : List ℕ} (hl : l.Nodup)
    (he : l.toFinset = support (rowMask z)) : ∃ c < 8, z = fold G l ^^^ C c := by
  obtain ⟨c, hc, hsum⟩ := correction_sum (D.filter (fun i => z.testBit i)) (filter_subset _ _)
  refine ⟨c, hc, ?_⟩
  have h : fold G l = z ^^^ C c := by
    apply dig_ext
    intro k
    rw [expand_fold G z hl he, Bridge.dig_xor]
    calc
      _ = ∑ x ∈ D, (dig z x * dig (2^x) k + dig z x * dig (C (delta x)) k) := by
        refine sum_congr rfl ?_
        intro x hx
        rw [(column_eval hx).2.1, Bridge.dig_xor, mul_add]
      _ = _ := by rw [sum_add_distrib, point_expansion hz, dig_mul_sum, hsum]
  rw [h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

lemma rowMask_ep {z : ℕ} (hz : ∑ x ∈ D, dig z x = 0) {l : List ℕ} (hl : l.Nodup)
    (he : l.toFinset = support (rowMask z)) : fold ep l = 0 := by
  apply dig_ext
  intro k
  rw [expand_fold ep z hl he, dig_zero]
  calc
    _ = ∑ x ∈ D, dig z x * dig 128 k := by
      exact sum_congr rfl fun x hx => by rw [(column_eval hx).2.2]
    _ = 0 := by rw [← sum_mul, hz, zero_mul]

theorem model_of {U : ℕ → ℕ} {S : Finset ℕ} (p : Profile U) (s : S ⊆ I) (hs : S.card ≤ 5)
    (h : Supported U S) : ∃ Y : ℕ → ℕ, Model U Y S := by
  refine ⟨fun i => rowMask (U i), p, fun i _ => rowMask_bound _, ?_, s, hs, ?_, ?_⟩
  · intro i hi j hj
    rw [p.xor i hi j hj, rowMask_xor]
  · intro i hi j hj
    obtain ⟨hj, hb⟩ := mem_filter.mp hj
    have hp := ((rowMask_bit (U i) j).mp hb).2
    by_contra hn
    rw [h i hi j hj hn] at hp
    exact zero_ne_one hp
  · intro i hi l hl he
    refine ⟨rowMask_lift (p.bound i hi) hl he, rowMask_ep ?_ hl he⟩
    rw [dig_wt, p.weight i hi, ← dig_wt]
    exact Bridge.even hi

end OE
