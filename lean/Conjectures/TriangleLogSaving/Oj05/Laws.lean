import Mathlib
import Conjectures.TriangleLogSaving.Oj05.Base

/- Adapted from the Apache-2.0 Oh05 proofs by carl-joseph-lee,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c33fb4e14d98/lean/Conjectures/TriangleLogSaving/Oh05
Modified for Oj05: changed completion, incidence tables, linear algebra
and support certificates. The original proof structure is used with the
new row data and fresh kernel checks. -/


namespace Summit
open Finset

private def ofBits (n : ℕ) := D.filter fun x => n.testBit x
private def totalCode : List ℕ → ℕ
  | [] => 0
  | i::tail => code i ^^^ totalCode tail
private def unchanged (i : ℕ) : Bool :=
  decide (i ∈ I ∧ i ∉ ({30,37,47,103,121,173,175} : Finset ℕ))

private theorem addEven (W : Finset ℕ) {a b : ℕ}
    (ha : Even ((ofBits a ∩ W).card)) (hb : Even ((ofBits b ∩ W).card)) :
    Even ((ofBits (a ^^^ b) ∩ W).card) := by
  let p := ofBits a ∩ W
  let q := ofBits b ∩ W
  have h : ofBits (a ^^^ b) ∩ W = (p \ q) ∪ (q \ p) := by
    ext v
    by_cases hd : v ∈ D <;> by_cases hw : v ∈ W <;>
      cases h1 : a.testBit v <;> cases h2 : b.testBit v <;>
      simp [ofBits,p,q,hd,hw,Nat.testBit_xor,h1,h2]
  have hpq : Disjoint (p \ q) (q \ p) :=
    disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hp).2 (mem_sdiff.mp hq).1
  rw [h, card_union_of_disjoint hpq]
  have h1 := card_sdiff_add_card_inter p q
  have h2 := card_sdiff_add_card_inter q p
  rw [inter_comm q p] at h2
  change Even p.card at ha
  change Even q.card at hb
  rw [Nat.even_iff] at ha hb ⊢
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem cert (i : ℕ) (hi : i ∈ ({30,37,47,103,121,173,175} : Finset ℕ)) :
    ∃ L : List ℕ, L.all unchanged = true ∧ totalCode L = code i := by
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[2, 3, 4, 6, 7, 13, 14, 15, 16, 19, 21, 25, 28, 29, 31, 34, 36, 39, 41, 43, 45, 46, 48, 50, 53, 55, 57, 58, 59, 61, 62, 63, 64, 65, 70, 73, 74, 76, 77, 78, 79, 80, 83, 84, 85, 87, 88, 90, 100, 104, 106, 109, 112, 115, 118, 125, 126, 132, 136, 140, 141, 143, 149, 151, 153, 155, 156, 158, 159, 160, 161, 162, 167, 168, 170, 172], by decide +kernel, by decide +kernel⟩
  · exact ⟨[1, 2, 7, 8, 9, 11, 13, 17, 20, 23, 31, 34, 35, 38, 39, 40, 41, 43, 44, 46, 50, 51, 53, 55, 57, 58, 59, 60, 61, 63, 66, 68, 69, 70, 71, 74, 75, 76, 78, 79, 80, 81, 82, 83, 86, 87, 88, 90, 91, 93, 94, 95, 97, 98, 100, 101, 104, 106, 107, 108, 110, 114, 123, 124, 125, 126, 128, 130, 132, 133, 135, 140, 141, 142, 143, 144, 148, 149, 150, 153, 154, 155, 157, 160, 161, 163, 165, 167, 171], by decide +kernel, by decide +kernel⟩
  · exact ⟨[3, 6, 7, 8, 9, 10, 11, 17, 18, 20, 21, 22, 24, 25, 26, 27, 28, 33, 34, 35, 36, 39, 40, 42, 44, 48, 49, 58, 61, 62, 64, 69, 71, 73, 74, 76, 82, 83, 86, 87, 89, 91, 92, 94, 100, 102, 105, 108, 110, 111, 116, 117, 118, 119, 122, 125, 126, 128, 129, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 145, 150, 152, 153, 156, 157, 159, 160, 161, 164, 166, 167, 168, 172], by decide +kernel, by decide +kernel⟩
  · exact ⟨[1, 2, 3, 4, 7, 8, 10, 13, 14, 16, 17, 20, 21, 23, 27, 29, 32, 34, 36, 38, 42, 44, 46, 48, 50, 52, 55, 61, 62, 65, 72, 73, 74, 75, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 93, 94, 97, 99, 100, 102, 104, 105, 108, 109, 110, 113, 114, 116, 118, 119, 123, 126, 127, 130, 131, 132, 133, 134, 135, 136, 137, 138, 140, 143, 145, 146, 147, 149, 154, 155, 156, 157, 160, 162, 164, 165, 168, 170, 172], by decide +kernel, by decide +kernel⟩
  · exact ⟨[4, 7, 9, 10, 11, 14, 15, 20, 21, 23, 28, 29, 31, 38, 39, 40, 43, 44, 45, 49, 52, 53, 55, 58, 60, 67, 75, 81, 84, 86, 87, 89, 90, 92, 93, 94, 97, 98, 99, 100, 105, 108, 109, 114, 115, 116, 117, 118, 119, 120, 123, 127, 128, 129, 131, 133, 135, 139, 145, 146, 147, 148, 149, 150, 156, 162, 163, 164, 165, 166, 167, 172], by decide +kernel, by decide +kernel⟩
  · exact ⟨[0, 1, 2, 3, 5, 6, 10, 13, 15, 16, 17, 24, 25, 27, 33, 34, 38, 40, 42, 48, 49, 54, 57, 60, 65, 68, 69, 70, 74, 76, 78, 79, 82, 83, 85, 86, 88, 89, 90, 92, 93, 94, 95, 97, 98, 99, 101, 102, 104, 107, 108, 110, 111, 112, 113, 115, 116, 123, 128, 130, 134, 136, 138, 139, 140, 141, 142, 143, 150, 151, 153, 155, 156, 157, 158, 163, 164, 165, 166, 170, 171, 172], by decide +kernel, by decide +kernel⟩
  · exact ⟨[0, 1, 2, 4, 5, 6, 7, 8, 9, 13, 16, 17, 18, 20, 21, 25, 26, 27, 29, 31, 33, 35, 40, 48, 54, 56, 57, 60, 61, 63, 64, 65, 70, 71, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 88, 89, 90, 92, 93, 94, 95, 98, 101, 102, 106, 107, 108, 112, 113, 114, 117, 118, 119, 125, 126, 127, 128, 129, 130, 131, 133, 136, 137, 138, 140, 142, 145, 146, 147, 148, 151, 156, 160, 161, 163, 164, 165, 167, 168, 170], by decide +kernel, by decide +kernel⟩

theorem new_ok (W : Finset ℕ) (_he : Even W.card)
    (h : ∀ i ∈ I, i ∉ ({30,37,47,103,121,173,175} : Finset ℕ) → Even ((row i ∩ W).card)) :
    ∀ i ∈ I, Even ((row i ∩ W).card) := by
  intro i hi
  by_cases hmem : i ∈ ({30,37,47,103,121,173,175} : Finset ℕ)
  · obtain ⟨L,hL,hc⟩ := cert i hmem
    change Even ((ofBits (code i) ∩ W).card)
    rw [← hc]
    clear hc
    induction L with
    | nil => simp [totalCode, ofBits]
    | cons j l ih =>
      rw [List.all_cons, Bool.and_eq_true] at hL
      have hj := of_decide_eq_true (show decide (j ∈ I ∧ j ∉ ({30,37,47,103,121,173,175} : Finset ℕ)) = true from hL.1)
      exact addEven W (a := code j) (b := totalCode l) (h j hj.1 hj.2) (ih hL.2)
  · exact h i hi hmem
end Summit
