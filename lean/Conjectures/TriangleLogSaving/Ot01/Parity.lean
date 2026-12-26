import Conjectures.TriangleLogSaving.Ot01.Distinct

namespace OT01
open Finset
open scoped Classical

namespace Witness

/- Adapt the XOR certificates of Ou02.Legal and Ol04.LawCert to the
   thirty fixed rows of this problem. Bit 175 denotes the entire set D. -/
open OL.Law

private def combine : List ℕ → ℕ
  | [] => 0
  | i :: xs => (if i = 175 then OL.Law.full else OL.R i) ^^^ combine xs

private def sources (v : ℕ) := (List.range 176).filter fun i =>
  v.testBit i && (i == 175 || decide (i ∉ L))

private lemma validDot {W : Finset ℕ} (hW : W ∈ laws) {xs : List ℕ}
    (hx : ∀ i ∈ xs, i = 175 ∨ i ∈ I \ L) : dot (combine xs) (mark W) = false := by
  obtain ⟨hs,he,hb⟩ := mem_filter.mp hW
  have hsub := mem_powerset.mp hs
  have hw : ∀ x ∈ D, (mark W).testBit x = true ↔ x ∈ W := fun x _ => mem_mark W x
  induction xs with
  | nil =>
    have h : ∀ x ∈ D, (0 : ℕ).testBit x = true ↔ x ∈ (∅ : Finset ℕ) := by simp
    exact (dot_spec hsub h hw).mpr (by simp)
  | cons i xs ih =>
    have hrow : dot (if i = 175 then OL.Law.full else OL.R i) (mark W) = false := by
      rcases hx i (List.mem_cons_self ..) with rfl|hi
      · rw [ite_eq_left rfl,dot_spec hsub full_eq hw,inter_eq_right.mpr (show W ⊆ OL.D from hsub)]
        exact he
      · have hiI := (mem_sdiff.mp hi).1
        have hn : i ≠ 175 := ne_of_lt (mem_range.mp hiI)
        rw [ite_eq_right hn,dot_spec hsub (OL.R_eq _ hiI) hw]
        exact hb _ (mem_image.mpr ⟨i,hi,rfl⟩)
    rw [combine,dot_add,hrow,ih (fun j hj => hx j (List.mem_cons_of_mem _ hj))]
    rfl

private lemma good {C : Finset ℕ} {v : ℕ} (hc : combine (sources v) = mark C) : ok C := by
  intro W hW
  have hv : ∀ i ∈ sources v, i = 175 ∨ i ∈ I \ L := by
    intro i hi
    simp only [sources,List.mem_filter,List.mem_range,Bool.and_eq_true,Bool.or_eq_true,
      beq_iff_eq,decide_eq_true_eq] at hi
    rcases hi.2.2 with h | h
    · exact .inl h
    · by_cases h' : i = 175
      · exact .inl h'
      · exact .inr (mem_sdiff.mpr ⟨mem_range.mpr (by omega : i < 175),h⟩)
  have hz := validDot hW hv
  rw [hc] at hz
  exact (dot_spec (U := C) (u := mark C) (w := mark W)
    (mem_powerset.mp (mem_filter.mp hW).1) (fun x _ => mem_mark C x)
    (fun x _ => mem_mark W x)).mp hz


private def witness : ℕ → ℕ
  | 0 => 0x100000000044004002000
  | 1 => 0xf800000000000000000000000000000000040000
  | 2 => 0x3e000000000000000000000000000000000800
  | 3 => 0xdeb8e7240792409800497caf80548140a552c087af5
  | 4 => 0x800000442200000011000020000
  | 5 => 0x5d375188ce5208ab9307baba6cdc5024ed89976d4df
  | 6 => 0xe347ce0e503d1bb009aa10c7c3b05f03c09c009e00
  | 7 => 0x92f2ca333ff1c208a70af7b60265fcf3381ba606fc0
  | 8 => 0x53032d682b51d910939d1bb610e755d4d1805764adf
  | 9 => 0xcfc59bbbf1a3caa3340d4d0c6eb9acd7d592316bb1f
  | 10 => 0x8800880000280220000400000
  | 11 => 0xdf48e7240792409800497caf80548140a552c007af5
  | 12 => 0x1f0000000000000000000000000000000000080000
  | 13 => 0x423f4b90ada89f8a25b4f716e53a11e578323d73f0b
  | 14 => 0xdef8e7240792409800497caf80548140a552c087af5
  | 15 => 0x423f4b90ada8808a25b4f716653a11e478323d73f0a
  | 16 => 0xde38e7240792409800497caf80548140a552c087af5
  | 17 => 0xde78e7240792409800497caf80548140a552c087af5
  | 18 => 0x1c7111ba2a839c57c60d8842e3297ab539121e5632d0
  | 19 => 0x15bd7ad7172cbd6cfc748d2944cc952509533836c310
  | 20 => 0x19a264a2a666bcdd7f3df3e945e4bfb777ca8720e60f
  | 21 => 0x106e0fcf9bc99de64544f682e2015027478ba14017cf
  | 22 => 0xdfb8e7240792409800497caf80548140a552c087af5
  | 23 => 0xdff8e7240792409800497caf80548140a552c087af5
  | 24 => 0xdf38e7240792409800497caf80548140a552c087af5
  | 25 => 0xdf78e7240792409800497caf80548140a552c087af5
  | 26 => 0x3fffe31
  | 27 => 0x1c000000000000000000000000000002
  | 28 => 0x423f4b90ada95f8a25b4f716e53a11e578323d73f09
  | 29 => 0x423f4b90ada9408a25b4f716653a11e478323d73f08
  | _ => 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
private lemma passed : ∀ k ∈ range 30, combine (sources (witness k)) = mark (cand k) := by
  decide +kernel


lemma legal {k : ℕ} (h : k ∈ range 30) : ok (cand k) :=
  good (passed k h)

end Witness
end OT01
