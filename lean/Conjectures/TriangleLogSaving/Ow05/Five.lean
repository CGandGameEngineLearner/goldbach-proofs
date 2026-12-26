import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Packet

/- WFiveA -/

namespace F.Cup
open Finset
namespace Five

def mark (i : ℕ) := (0x32300000000000000000000000000000000000000000000000000000000000000000000000000000200020002000200020002000200020000000000000000000000000000000000000000000000000000000000000000000000000000000006dddddddddddddddd60000000011111111000000001111111111111111000000001111111100000000cccccccccccccccc0bcc0bbbbbbbbb000000000000000000000000000000000000000000000111111110000000011111111000000001111111100000000111111110000000011111111111111110000000000000000111111110000111100110101111111110000000011111111000000001111111111111111000000000000000000000000000000ddddddddddddddddddddddddddddddd000000001111111100000000111111111111111100000000111111110000000cccccccccccccccc0000000000000000000aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099990000999900009999000099990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000999900009999000099990000999900066bbb66bbbb678600000000000000000000000000000135013501350135013501350135013501350135013501350135013501350135b0000000000000000022222222222222222222222222222222000000000000000000000000000000002222222222222222222222222222222200000000000000000000000000000000222222222222222253105310531053102222222253105222231222200000000053105000031000000000000000000000222222222222222253105310531053102222222253105222231222200000000053105000031000bbbb66bbbb0000677777777777777777777777777777770000000000000000000000000000000077777777777777777777777777777777000000000000000000000000000000007777777777777777777777777777777700000000000000000000000000000000777777777777777777777777777777770000000000000000000000000000000000000011111111222222222222222200022222222222222221111111100000000000000011111111000000001111111180000000011111111000000001111116666666666666666666666666666666100000000000000000000000000000000000004040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404000000000000001111111111111111000000000000000011111111000011110909090909090909090909090909090900110100000000000000000000000000000000111111110000000000000000000000000000000000000000000440044004400440044004400440044000000000001350135013501350135013501350135013501350135013501350135013501350000b0aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00a111111110000000000000000000000000000000000000000000000000000000000222222222222222222222222222222220000000000000000000000000000000022222222222222224040404040404040404040404040404011112222222222222222404040400000404040004000404040400000404040004011110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000777777777777777777777777777777770000000000000000000000000000000077777777777777777777777777770000000077770000000000000000000000000000000000000000000000000000001111000000000000000022222222222222221111531053105310531022222222531052222312222000000000531050000310000000999900009999000099990000999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000007777777777777777777777777777777700000000000000002222222222220000000000000000000000000000000000000000000000000000222000000000027777777777777777777777777777000000007777000000000005310531040404040404040405340401404000053004040140400990099009900990099009900990099000000222222225310522223122240404040000040404000405340401404000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000003333000033330000333300003333000000011111111111111111111111140400000000000000000000000000200020440044004400440000200025400000000000000000000000000000000000000000000000000000000000000000000000000111111112222222222222222135455501354555013545550135455500000000909090900000000909090900000000000000020002004400440000000000003333000044033330000009900990099009900555453105554531424000000000000000000909090900555453132999900009999000333300055500111111111111111000000099990000909999222222220002222222003330005000900002111111111111141200000000202100059900990001099005000030020005022000090000050004204025 >>> (4*i)) % 16

def check (i : ℕ) : Bool :=
  decide (tr 2 i = true → tag i = 0 ∧ (mark i = 1 ∨ mark i = 2 ∨ mark i = 5)) &&
  (decide (tr 3 i = true → tag i = 0 ∧ (mark i = 9)) &&
  (decide (mt 725 i = true → tag i = 0 ∧ (mark i = 11)) &&
  (decide (tr 16 i = true → tag i = 0 ∧ (mark i = 1 ∨ mark i = 2 ∨ mark i = 4)) &&
  (decide (mt 339 i = true → tag i = 0 ∧ (mark i = 7 ∨ mark i = 8)) &&
  (decide (tr 18 i = true → tag i = 0 ∧ (mark i = 3 ∨ mark i = 5)) &&
  (decide (tr 17 i = true → tag i = 0 ∧ (mark i = 4 ∨ mark i = 5)) &&
  (decide (tr 19 i = true → tag i = 0 ∧ (mark i = 1 ∨ mark i = 3)) &&
  (decide (mt 310 i = true → tag i = 0 ∧ (mark i = 6 ∨ mark i = 7)) &&
  (decide (mt 509 i = true → tag i = 0 ∧ (mark i = 12)) &&
  (decide (mt 763 i = true → tag i = 0 ∧ (mark i = 13)) &&
  (decide (mt 693 i = true → tag i = 0 ∧ (mark i = 10)) &&
  (decide (mt 272 i = true → (tag i = 0 ∧ (mark i = 6 ∨ mark i = 8)) ∨ tag i = 408 ∧ mt 730 i = false) &&
  (decide (tr 20 i = true → tag i = 0 ∧ (mark i = 2 ∨ mark i = 3 ∨ mark i = 4)) &&
  (decide (mt 730 i = true → (tag i = 0 ∧ (mark i = 6 ∨ mark i = 8)) ∨ tag i = 408)))))))))))))))

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 32768 in
theorem checked : (List.range 4777).all check = true := by decide +kernel

theorem certified : ∀ i ∈ List.range 4777,
    (tr 2 i = true → tag i = 0 ∧ (mark i = 1 ∨ mark i = 2 ∨ mark i = 5)) ∧
    (tr 3 i = true → tag i = 0 ∧ (mark i = 9)) ∧
    (mt 725 i = true → tag i = 0 ∧ (mark i = 11)) ∧
    (tr 16 i = true → tag i = 0 ∧ (mark i = 1 ∨ mark i = 2 ∨ mark i = 4)) ∧
    (mt 339 i = true → tag i = 0 ∧ (mark i = 7 ∨ mark i = 8)) ∧
    (tr 18 i = true → tag i = 0 ∧ (mark i = 3 ∨ mark i = 5)) ∧
    (tr 17 i = true → tag i = 0 ∧ (mark i = 4 ∨ mark i = 5)) ∧
    (tr 19 i = true → tag i = 0 ∧ (mark i = 1 ∨ mark i = 3)) ∧
    (mt 310 i = true → tag i = 0 ∧ (mark i = 6 ∨ mark i = 7)) ∧
    (mt 509 i = true → tag i = 0 ∧ (mark i = 12)) ∧
    (mt 763 i = true → tag i = 0 ∧ (mark i = 13)) ∧
    (mt 693 i = true → tag i = 0 ∧ (mark i = 10)) ∧
    (mt 272 i = true → (tag i = 0 ∧ (mark i = 6 ∨ mark i = 8)) ∨ tag i = 408 ∧ mt 730 i = false) ∧
    (tr 20 i = true → tag i = 0 ∧ (mark i = 2 ∨ mark i = 3 ∨ mark i = 4)) ∧
    (mt 730 i = true → (tag i = 0 ∧ (mark i = 6 ∨ mark i = 8)) ∨ tag i = 408) := by
  intro i hi
  have g := List.all_eq_true.mp checked i hi
  simpa only [check,Bool.and_eq_true,decide_eq_true_eq] using g

end Five
end F.Cup

/- WFive -/

namespace F.Cup
open Finset
namespace Five

set_option maxHeartbeats 1600000 in
theorem countMarks (W : Finset ℕ) (w : ℕ → ℕ)
    (hw : ∀ k, w k = if k ∈ W then 1 else 0)
    (a0 : 1 ≤ w 1 + w 2 + w 5)
    (a1 : 1 ≤ w 9)
    (a2 : 1 ≤ w 11)
    (a3 : 1 ≤ w 1 + w 2 + w 4)
    (a4 : 1 ≤ w 7 + w 8)
    (a5 : 1 ≤ w 3 + w 5)
    (a6 : 1 ≤ w 4 + w 5)
    (a7 : 1 ≤ w 1 + w 3)
    (a8 : 1 ≤ w 6 + w 7)
    (a9 : 1 ≤ w 12)
    (a10 : 1 ≤ w 13)
    (a11 : 1 ≤ w 10)
    (a12 : 1 ≤ w 6 + w 8)
    (a13 : 1 ≤ w 2 + w 3 + w 4) : 10 ≤ W.card := by
  have hA : 3 ≤ w 1 + w 2 + w 3 + w 4 + w 5 := by
    by_cases v : w 1 = 0 <;> by_cases u : w 3 = 0 <;> omega
  have hB : 2 ≤ w 6 + w 7 + w 8 := by omega
  have hC : 10 ≤ ∑ i ∈ range 14, w i := by
    simp only [sum_range_succ,sum_range_zero]
    omega
  refine hC.trans ?_
  have he : (∑ i ∈ range 14, w i) = ((range 14).filter fun k => k ∈ W).card := by
    simp only [hw,Finset.sum_boole,Nat.cast_id]
  rw [he]
  exact card_le_card (fun i hi => (mem_filter.mp hi).2)

end Five

set_option maxHeartbeats 1800000 in
theorem five {S : Finset ℕ} (r : ready S) (b : S.card ≤ 14) (n : (nz S).card = 5)
    (h : ∀ k < 4, 1 ≤ (hits S k).card)
    (h' : ∀ k, 16 ≤ k → k < 21 → 1 ≤ (hits S k).card) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ tag i = 408 ∧ tag j = 408 := by
  by_contra hn
  let Z := S.filter fun i => tag i = 0
  let W := Z.image Five.mark
  let w := fun k => if k ∈ W then 1 else 0
  have present : ∀ {i}, i ∈ S → tag i = 0 → w (Five.mark i) = 1 := by
    intro i hi hz
    have hw : Five.mark i ∈ W := mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hz⟩,rfl⟩
    simp [w,hw]
  have wit : ∀ k, 1 ≤ (hits S k).card → ∃ i ∈ S, tr k i = true := by
    intro k hk
    obtain ⟨i,hi⟩ := card_pos.mp hk
    exact ⟨i,mem_filter.mp hi⟩
  have a0 : 1 ≤ w 1 + w 2 + w 5 := by
    obtain ⟨u,hu,hv⟩ := wit 2 (h _ (by decide))
    obtain ⟨hu0,eq⟩ := (Five.certified u (List.mem_range.mpr (r.1 u hu))).1 hv
    have hw := present hu hu0
    rcases eq with e | e | e <;> rw [e] at hw <;> omega
  have a1 : 1 ≤ w 9 := by
    obtain ⟨u,hu,hv⟩ := wit 3 (h _ (by decide))
    obtain ⟨hu0,eq⟩ := (Five.certified u (List.mem_range.mpr (r.1 u hu))).2.1 hv
    have hw := present hu hu0
    rw [eq] at hw
    omega
  have a2 : 1 ≤ w 11 := by
    obtain ⟨u,hu,hv⟩ := r.2 725 (by decide)
    obtain ⟨hu0,eq⟩ := (Five.certified u (List.mem_range.mpr (r.1 u hu))).2.2.1 hv
    have hw := present hu hu0
    rw [eq] at hw
    omega
  have a3 : 1 ≤ w 1 + w 2 + w 4 := by
    obtain ⟨u,hu,hv⟩ := wit 16 (h' _ (by decide) (by decide))
    obtain ⟨hu0,eq⟩ := (Five.certified u (List.mem_range.mpr (r.1 u hu))).2.2.2.1 hv
    have hw := present hu hu0
    rcases eq with e | e | e <;> rw [e] at hw <;> omega
  have a4 : 1 ≤ w 7 + w 8 := by
    obtain ⟨u,hu,hv⟩ := r.2 339 (by decide)
    obtain ⟨hu0,eq⟩ := (Five.certified u (List.mem_range.mpr (r.1 u hu))).2.2.2.2.1 hv
    have hw := present hu hu0
    rcases eq with e | e <;> rw [e] at hw <;> omega
  have a5 : 1 ≤ w 3 + w 5 := by
    obtain ⟨u,hu,hv⟩ := wit 18 (h' _ (by decide) (by decide))
    obtain ⟨hu0,eq⟩ := (Five.certified u (List.mem_range.mpr (r.1 u hu))).2.2.2.2.2.1 hv
    have hw := present hu hu0
    rcases eq with e | e <;> rw [e] at hw <;> omega
  have a6 : 1 ≤ w 4 + w 5 := by
    obtain ⟨u,hu,hv⟩ := wit 17 (h' _ (by decide) (by decide))
    obtain ⟨hu0,eq⟩ := (Five.certified u (List.mem_range.mpr (r.1 u hu))).2.2.2.2.2.2.1 hv
    have hw := present hu hu0
    rcases eq with e | e <;> rw [e] at hw <;> omega
  have a7 : 1 ≤ w 1 + w 3 := by
    obtain ⟨u,hu,hv⟩ := wit 19 (h' _ (by decide) (by decide))
    obtain ⟨hu0,eq⟩ := (Five.certified u (List.mem_range.mpr (r.1 u hu))).2.2.2.2.2.2.2.1 hv
    have hw := present hu hu0
    rcases eq with e | e <;> rw [e] at hw <;> omega
  have a8 : 1 ≤ w 6 + w 7 := by
    obtain ⟨u,hu,hv⟩ := r.2 310 (by decide)
    obtain ⟨hu0,eq⟩ := (Five.certified u (List.mem_range.mpr (r.1 u hu))).2.2.2.2.2.2.2.2.1 hv
    have hw := present hu hu0
    rcases eq with e | e <;> rw [e] at hw <;> omega
  have a9 : 1 ≤ w 12 := by
    obtain ⟨u,hu,hv⟩ := r.2 509 (by decide)
    obtain ⟨hu0,eq⟩ := (Five.certified u (List.mem_range.mpr (r.1 u hu))).2.2.2.2.2.2.2.2.2.1 hv
    have hw := present hu hu0
    rw [eq] at hw
    omega
  have a10 : 1 ≤ w 13 := by
    obtain ⟨u,hu,hv⟩ := r.2 763 (by decide)
    obtain ⟨hu0,eq⟩ := (Five.certified u (List.mem_range.mpr (r.1 u hu))).2.2.2.2.2.2.2.2.2.2.1 hv
    have hw := present hu hu0
    rw [eq] at hw
    omega
  have a11 : 1 ≤ w 10 := by
    obtain ⟨u,hu,hv⟩ := r.2 693 (by decide)
    obtain ⟨hu0,eq⟩ := (Five.certified u (List.mem_range.mpr (r.1 u hu))).2.2.2.2.2.2.2.2.2.2.2.1 hv
    have hw := present hu hu0
    rw [eq] at hw
    omega
  have a12 : 1 ≤ w 6 + w 8 := by
    obtain ⟨u,hu,hv⟩ := r.2 272 (by decide)
    have hz : tag u = 0 ∧ (Five.mark u = 6 ∨ Five.mark u = 8) ∨
        tag u = 408 ∧ mt 730 u = false :=
      (Five.certified u (List.mem_range.mpr (r.1 u hu))).2.2.2.2.2.2.2.2.2.2.2.2.1 hv
    rcases hz with ⟨hu0,eq⟩ | ⟨hu4,he⟩
    · have hw := present hu hu0
      rcases eq with e | e <;> rw [e] at hw <;> omega
    obtain ⟨v,hv',ht⟩ := r.2 730 (by decide)
    rcases (Five.certified v (List.mem_range.mpr (r.1 v hv'))).2.2.2.2.2.2.2.2.2.2.2.2.2.2 ht with ⟨hv0,eq⟩ | hv4
    · have hw := present hv' hv0
      rcases eq with e | e <;> rw [e] at hw <;> omega
    · exact False.elim (hn ⟨u,hu,v,hv',fun e => by subst v; simp [he] at ht,hu4,hv4⟩)
  have a13 : 1 ≤ w 2 + w 3 + w 4 := by
    obtain ⟨u,hu,hv⟩ := wit 20 (h' _ (by decide) (by decide))
    obtain ⟨hu0,eq⟩ := (Five.certified u (List.mem_range.mpr (r.1 u hu))).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hv
    have hw := present hu hu0
    rcases eq with e | e | e <;> rw [e] at hw <;> omega
  have need := Five.countMarks W w (fun _ => rfl) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  have cap : W.card ≤ Z.card := card_image_le
  have he : Z.card + (nz S).card = S.card :=
    card_filter_add_card_filter_not (s := S) (fun i => tag i = 0)
  omega

end F.Cup
