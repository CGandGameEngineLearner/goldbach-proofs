import Conjectures.TriangleLogSaving.Os01.Distinct

namespace OS01
open Finset
open scoped Classical

namespace Lower

/- The parity check uses XOR certificates as in Ol04.LawCert, with the
   erased set and the target cuts of this problem. -/
open OL.Law

def combine : List ℕ → ℕ
  | [] => 0
  | i :: xs => (if i = 175 then full else OL.R i) ^^^ combine xs

def sources (v : ℕ) := (List.range 176).filter fun i =>
  v.testBit i && (i == 175 || decide (i ∉ L))

lemma validDot {W : Finset ℕ} (hW : W ∈ laws) {xs : List ℕ}
    (hx : ∀ i ∈ xs, i = 175 ∨ i ∈ I \ L) : dot (combine xs) (mark W) = false := by
  obtain ⟨hs,he,hb⟩ := mem_filter.mp hW
  have hsub := mem_powerset.mp hs
  have hw : ∀ x ∈ D, (mark W).testBit x = true ↔ x ∈ W := fun x _ => mem_mark W x
  induction xs with
  | nil =>
    have h : ∀ x ∈ D, (0 : ℕ).testBit x = true ↔ x ∈ (∅ : Finset ℕ) := by simp
    exact (dot_spec hsub h hw).mpr (by simp)
  | cons i xs ih =>
    have hrow : dot (if i = 175 then full else OL.R i) (mark W) = false := by
      rcases hx i (List.mem_cons_self ..) with rfl|hi
      · rw [ite_eq_left rfl,dot_spec hsub full_eq hw,inter_eq_right.mpr (show W ⊆ OL.D from hsub)]
        exact he
      · have hiI := (mem_sdiff.mp hi).1
        have hn : i ≠ 175 := ne_of_lt (mem_range.mp hiI)
        rw [ite_eq_right hn,dot_spec hsub (OL.R_eq _ hiI) hw]
        exact hb _ (mem_image.mpr ⟨i,hi,rfl⟩)
    rw [combine,dot_add,hrow,ih (fun j hj => hx j (List.mem_cons_of_mem _ hj))]
    rfl

lemma orthogonal {W : Finset ℕ} (hW : W ∈ laws) (v : ℕ) :
    dot (combine (sources v)) (mark W) = false := by
  apply validDot hW
  intro i hi
  simp only [sources,List.mem_filter,List.mem_range,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,decide_eq_true_eq] at hi
  rcases hi.2.2 with h | h
  · exact .inl h
  · by_cases h' : i = 175
    · exact .inl h'
    · exact .inr (mem_sdiff.mpr ⟨mem_range.mpr (by omega : i < 175),h⟩)

end Lower
end OS01
