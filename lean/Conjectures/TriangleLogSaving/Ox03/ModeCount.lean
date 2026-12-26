import Conjectures.TriangleLogSaving.Ox03.Config
namespace OX3
open Finset F
open scoped Classical
noncomputable section

def casesFor (q : State) : Finset (ℕ × ℕ) :=
  if unitShape q then {(152,109)} else {(152,109),(12,5),(12,0)}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private lemma cardThree :
    (({(152,109),(12,5),(12,0)} : Finset (ℕ × ℕ)).image
      fun t => block 4 t.1 t.2).card = 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma countModes {q : State}
    (h : modes (board 4 q) 4 = (casesFor q).image fun t => block 4 t.1 t.2) :
    (modes (board 4 q) 4).card = if unitShape q then 1 else 3 := by
  rw [h,casesFor]
  by_cases e : unitShape q
  · rw [if_pos e,if_pos e,image_singleton,card_singleton]
  · rw [if_neg e,if_neg e]
    exact cardThree

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma few {k : ℕ} {q : State}
    (h : ∀ T ∈ quads (board k q), ∃ U ∈ ({r 2,r 127,tile q.2.2} : Cuts),
      ∃ V ∈ ({r 11,r 146,tile q.2.1} : Cuts), T = couple k ∪ {U,V}) :
    (quads (board k q)).card < 10 := by
  let A : Cuts := {r 2,r 127,tile q.2.2}
  let Z : Cuts := {r 11,r 146,tile q.2.1}
  let f : Finset ℕ × Finset ℕ → Cuts := fun t => couple k ∪ {t.1,t.2}
  have hs : quads (board k q) ⊆ (A ×ˢ Z).image f := by
    intro T ht
    obtain ⟨U,hu,V,hv,he⟩ := h T ht
    exact mem_image.mpr ⟨(U,V),mem_product.mpr ⟨hu,hv⟩,he.symm⟩
  have ha : A.card ≤ 3 := card_le_three
  have hz : Z.card ≤ 3 := card_le_three
  have hc : (quads (board k q)).card ≤ (A ×ˢ Z).card :=
    (card_le_card hs).trans card_image_le
  rw [card_product] at hc
  exact lt_of_le_of_lt (hc.trans (Nat.mul_le_mul ha hz)) (by decide)
end
end OX3
