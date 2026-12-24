import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Masks

namespace RepairFamily
open Finset Extra
open JRSeven (D)

variable {q i j k t r x : ℕ}

def sheet (q i : ℕ) := if q = 28 then R i else panel q i
def valCode (q i : ℕ) := if q = 28 then rb i else code q i

lemma sheet_bits (hi : i ∈ I) (x : ℕ) :
    (valCode q i).testBit x = true ↔ x ∈ sheet q i := by
  unfold valCode sheet
  split
  · exact bit hi _
  exact parts hi _

set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in
lemma card_codes : ∀ q ∈ lost, (I.image (valCode q)).card = I.card := by decide +kernel

lemma splitQ (hq : q ∈ lost) : q = 28 ∨ q ∈ swaps := by
  simpa [lost,swaps] using hq

lemma sheet_sub (hq : q ∈ lost) (hi : i ∈ I) : sheet q i ⊆ D := by
  unfold sheet
  split
  · exact inside _
  · next n => exact insideD ((splitQ hq).resolve_left n) hi

lemma unique (hq : q ∈ lost) : Set.InjOn (sheet q) (↑I : Set ℕ) := by
  intro i hi j hj eq
  apply injOn_of_card_image_eq (card_codes q hq) hi hj
  apply Nat.eq_of_testBit_eq
  intro x
  rw [Bool.eq_iff_iff,sheet_bits hi,sheet_bits hj,eq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
lemma displayed : ∀ i ∈ lost, (if i = 28 then (Extra.rows 28).toFinset else (hub i).toFinset)
      = insert 81 (JRSeven.row i) := by decide +kernel

lemma chosen (hq : q ∈ lost) : insert 81 (JRSeven.row q) ∈ I.image (sheet q) := by
  have qi : q ∈ I := (by decide : lost ⊆ I) hq
  apply mem_image.mpr
  refine ⟨q,qi,?_⟩
  rw [← displayed q hq]
  by_cases e : q = 28
  · subst q
    simpa [sheet] using (tab qi).symm
  simp [sheet,panel,data,e]

lemma fixed_sub (hq : q ∈ lost) : fixed ⊆ I.image (sheet q) := by
  intro U h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨hi,ne⟩ := mem_sdiff.mp hi
  have ok := (by decide +kernel : ∀ i ∈ range 175, i ∉ lost → JRSeven.ok.testBit i = true) i hi ne
  have gi : i ∈ I := mem_range.mpr (lt_trans (mem_range.mp hi) (by decide))
  rw [← old_eq hi ok]
  apply mem_image.mpr
  refine ⟨i,gi,?_⟩
  rw [sheet]
  split
  · rfl
  exact rest gi (fun a => ne (a.symm ▸ (by decide : 28 ∈ lost))) (fun a => ne (a.symm ▸ hq))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma shapes : ∀ q ∈ lost, ∀ i ∈ I,
    (if q = 28 then Extra.rows i else data q i).toFinset.Nonempty ∧
    2*(if q = 28 then Extra.rows i else data q i).toFinset.card < 171 := by decide +kernel

noncomputable section
def allowedCut (U : Finset ℕ) := U ⊆ D ∧ U.Nonempty ∧ 2*U.card < 171 ∧ realizes U

lemma admitted (ok : Masks) (hq : q ∈ lost) (hi : i ∈ I) : allowedCut (sheet q i) := by
  have eq : (if q = 28 then Extra.rows i else data q i).toFinset = sheet q i := by
    unfold sheet
    split
    · exact tab hi
    · rfl
  have sz := shapes q hq i hi
  rw [eq] at sz
  refine ⟨sheet_sub hq hi,sz.1,sz.2,?_⟩
  have reg : realizes (R i) := by
    rw [realizes,listed_eq]
    exact ⟨Extra.V i,mem_powerset.mpr (Extra.allowed i),Extra.transfer i hi⟩
  rw [sheet]
  by_cases v : q = 28
  · rwa [ite_eq_left v]
  rw [ite_eq_right v]
  by_cases a : i = 28
  · subst i
    simpa [panel,data,marked] using marked_ok ok (by decide : 28 ∈ lost)
  by_cases b : i = q
  · subst i
    simpa [panel,data,marked,v] using marked_ok ok hq
  rwa [rest hi a b]
end

end RepairFamily
