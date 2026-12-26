import Conjectures.TriangleLogSaving.Ot02.Distinct
import Conjectures.TriangleLogSaving.Ou02.PositiveMass

namespace OT02
open Finset
open scoped Classical

namespace Witness

/- Adapt the XOR certificates of Ou02.Legal and Ol04.LawCert to the
   twelve fixed rows of this problem. Bit 175 denotes the entire set D. -/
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
  | 0 => 0x1c7111ba2a839c57c60d8842e3297ab539121e5632d0
  | 1 => 0x92f2ca333ff1c208a70af7b60265fcf3381ba606fc0
  | 2 => 0x5d375188ce5208ab9307baba6cdc5024ed89976d4df
  | 3 => 0x1c000000000000000000000000000002
  | 4 => 0x3e000000000000000000000000000000000800
  | 5 => 0x1f0000000000000000000000000000000000080000
  | 6 => 0x8800880000280220000400000
  | 7 => 0x800000402200000011000020000
  | 8 => 0x142
  | 9 => 0x100000000044004002000
  | 10 => 0xd000000000000000000000000000000000040000
  | 11 => 0x8ad9542dc81f50eec39095738953f66178e21936fc2
  | _ => 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
private lemma passed : ∀ k ∈ range 12, combine (sources (witness k)) = mark (cand k) := by
  decide +kernel


lemma legal {k : ℕ} (h : k ∈ range 12) : ok (cand k) :=
  good (passed k h)

set_option maxRecDepth 8192 in
lemma included : ∀ k ∈ range 12, cand k ∈ OU02.H₀ := by
  decide +kernel

end Witness

/- OU02 certifies that even after adjoining one more row the family
   with all twelve cuts is free. This property passes to subsets. -/
theorem good {n : ℕ} (h : n ∈ budgets) : valid (H n) ∧ free (B ∪ H n) := by
  constructor
  · intro C hc
    refine ⟨basicH h C hc,?_⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
    exact Witness.legal (ix_subset h hk)
  · have sub : B ∪ H n ⊆ insert (OU02.winner 0) OU02.M₀ := by
      intro C hc
      apply mem_insert_of_mem
      rcases mem_union.mp hc with old|extra
      · exact mem_union_left _ old
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp extra
        exact mem_union_right _ (Witness.included i (ix_subset h hi))
    have freeAll := OU02.Lower.winner_free (k := 0) (by decide)
    apply eq_empty_iff_forall_notMem.mpr
    intro F hf
    obtain ⟨hs,hm⟩ := mem_filter.mp hf
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
    have bad : F ∈ OU02.quads (insert (OU02.winner 0) OU02.M₀) :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub.trans sub,hcard⟩,hm⟩
    unfold OU02.free at freeAll
    rw [freeAll] at bad
    exact notMem_empty _ bad

end OT02
