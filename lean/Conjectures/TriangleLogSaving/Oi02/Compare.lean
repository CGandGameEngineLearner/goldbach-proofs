import Mathlib
import Conjectures.TriangleLogSaving.Oi02.Readout
import Conjectures.TriangleLogSaving.Oi02.Sets

/- ColumnPack -/

namespace Orchard.Tab
open Finset
theorem combine (op : ℕ → ℕ → ℕ) (f : Bool → Bool → Bool)
    (hb : ∀ i j k : ℕ, (op i j).testBit k = f (i.testBit k) (j.testBit k))
    (hz : op 0 0 = 0) (l : List ℕ) (p q : ℕ → Bool) :
    op (pack p l) (pack q l) = pack (fun a => f (p a) (q a)) l := by
  induction l with
  | nil => exact hz
  | cons x l ih =>
    change op (Nat.bit (p x) (pack p l)) (Nat.bit (q x) (pack q l)) =
      Nat.bit (f (p x) (q x)) (pack (fun a => f (p a) (q a)) l)
    rw [← ih]
    apply Nat.eq_of_testBit_eq
    intro k
    cases k with
    | zero => simp only [hb, Nat.testBit_bit_zero]
    | succ k => simp only [hb, Nat.testBit_bit_succ]

theorem both (l : List ℕ) (p q : ℕ → Bool) :
    pack p l &&& pack q l = pack (fun a => p a && q a) l :=
  combine (· &&& ·) (· && ·) Nat.testBit_and rfl l p q

theorem flip (l : List ℕ) (p q : ℕ → Bool) :
    pack p l ^^^ pack q l = pack (fun a => p a ^^ q a) l :=
  combine (· ^^^ ·) (· ^^ ·) Nat.testBit_xor rfl l p q

theorem clear (p : ℕ → Bool) (l : List ℕ) : pack p l = 0 ↔ l.countP p = 0 := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    change Nat.bit (p a) (pack p l) = 0 ↔ _
    rw [List.countP_cons]
    cases h : p a <;> simp [Nat.bit, ih]

theorem sp0 (n : ℕ) : sparse2 (Nat.bit false n) = true ↔ sparse2 n = true := by
  by_cases hn : n = 0
  · subst n
    decide
  have hn' : Nat.bit false n ≠ 0 := by simp [Nat.bit, hn]
  simp only [sparse2, beq_iff_eq, Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hn',
    Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hn]
  change (∃ k, 2 * n = 2^k) ↔ ∃ k, n = 2^k
  constructor
  · rintro ⟨k,hk⟩
    cases k with
    | zero => simp at hk
    | succ k =>
      refine ⟨k, ?_⟩
      rw [pow_succ] at hk
      omega
  · rintro ⟨k,rfl⟩
    exact ⟨k+1, by rw [pow_succ, Nat.mul_comm]⟩

theorem sp1 (n : ℕ) : sparse2 (Nat.bit true n) = true ↔ n = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_contra! h'
    have he := sparse_unique h 0 (i+1) (Nat.testBit_bit_zero true n)
      (by rw [Nat.testBit_bit_succ]; simpa using h')
    omega
  · rintro rfl
    decide

theorem sparse_pack (l : List ℕ) (p : ℕ → Bool) :
    sparse2 (pack p l) = true ↔ l.countP p < 2 := by
  induction l with
  | nil => simp [pack, sparse2]
  | cons x l ih =>
    change sparse2 (Nat.bit (p x) (pack p l)) = true ↔ _
    rw [List.countP_cons]
    cases h : p x
    · rw [sp0, ih]
      simp
    · rw [sp1, clear]
      simp only [ite_true]
      omega

def mark (x y z t n : ℕ) : Bool :=
  let a := bit x n ^^ bit y n
  let b := bit z n ^^ bit t n
  if x = z then a && b else a ^^ (a && b)

theorem readColumn {x : ℕ} (hx : x ∈ D) : col2 x = pack (bit x) sheet :=
  beq_iff_eq.mp (seal171 x (mem_range.mp hx))

theorem sig {x y z t : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (ht : t ∈ D) :
    mismatch x y z t = true ↔ sheet.countP (mark x y z t) < 2 := by
  unfold mismatch mark
  rw [readColumn hx, readColumn hy, readColumn hz, readColumn ht, flip, flip]
  by_cases he : x = z
  · simp only [he, ite_true, both, sparse_pack]
  · simp only [he, ite_false, both, flip, sparse_pack]

end Orchard.Tab

/- Column2 -/

namespace Orchard.Tab
open Finset

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem sorted : exceptional.IsChain (· < ·) := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem original : old.Nodup := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem bounded : (old ++ exceptional).all (fun n => decide (n < 2^171)) = true := by
  decide +kernel

theorem size {u : ℕ} (hu : u ∈ old ∨ u ∈ exceptional) : u < 2^171 :=
  of_decide_eq_true (List.all_eq_true.mp bounded u (List.mem_append.mpr hu))

theorem mark_ok {x y z t : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (ht : t ∈ D) (n : ℕ) :
    mark x y z t n = true ↔ sep (cells n) x y ∧ if x = z then sep (cells n) z t else ¬ sep (cells n) z t := by
  simp only [mark, bit, sep, mem_cells, hx, hy, hz, ht, true_and]
  split_ifs <;> cases n.testBit x <;> cases n.testBit y <;> cases n.testBit z <;>
    cases n.testBit t <;> decide

theorem count_list {x y z t : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (ht : t ∈ D)
    (l : List ℕ) (nd : l.Nodup) (hl : ∀ u ∈ l, u < 2^171) :
    count (l.map cells).toFinset x y z t = l.countP (mark x y z t) := by
  classical
  have hd : ((l.filter (mark x y z t)).map cells).Nodup := by
    refine List.Nodup.map_on ?_ (nd.filter _)
    intro u hu v hv h
    have he := (Book.same u v).mp h
    rwa [Nat.mod_eq_of_lt (hl _ (List.mem_filter.mp hu).1),
      Nat.mod_eq_of_lt (hl _ (List.mem_filter.mp hv).1)] at he
  unfold count
  rw [List.countP_eq_length_filter, ← List.length_map (f := cells),
    ← List.toFinset_card_of_nodup hd]
  apply congrArg Finset.card
  ext V
  simp only [mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨u,hu,rfl⟩,hm⟩
    exact ⟨u,⟨hu,(mark_ok hx hy hz ht u).mpr hm⟩,rfl⟩
  · rintro ⟨u,⟨hu,hm⟩,rfl⟩
    exact ⟨⟨u,hu,rfl⟩,(mark_ok hx hy hz ht u).mp hm⟩

theorem old_B (rows : ∀ i ∈ I, r i = cells (rowCode i)) : (old.map cells).toFinset = B := by
  ext V
  simp only [old, List.map_map, List.mem_toFinset, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq, Function.comp_apply, B, mem_image, keep, I,
    mem_sdiff, mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,hi,rows i (mem_range.mpr hi.1)⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,hi,(rows i (mem_range.mpr hi.1)).symm⟩

theorem sheet_count (x y z t : ℕ) : sheet.countP (mark x y z t) =
    old.countP (mark x y z t) + exceptional.countP (mark x y z t) := by
  rw [sheet, List.countP_append, old, List.countP_map, List.countP_map, List.countP_filter]
  apply congrArg (· + exceptional.countP (mark x y z t))
  apply List.countP_congr
  intro i _
  by_cases hi : i ∈ lost
  · simp [code, hi, mark, bit]
  · simp [code, hi]

end Orchard.Tab

namespace Orchard
open Tab in
theorem fails_iff (rows : ∀ i ∈ I, r i = cells (rowCode i)) (ha : A = excess)
    {x y z t : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (ht : t ∈ D) :
    fails x y z t ↔ mismatch x y z t = true := by
  rw [fails, ha, excess, ← old_B rows, sig hx hy hz ht, sheet_count,
    count_list hx hy hz ht old original (fun _ hu => Tab.size (Or.inl hu)),
    count_list hx hy hz ht exceptional sorted.pairwise.nodup (fun _ hu => Tab.size (Or.inr hu))]
end Orchard
