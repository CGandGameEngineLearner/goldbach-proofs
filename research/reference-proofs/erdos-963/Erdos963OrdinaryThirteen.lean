import Erdos963OrdinarySeven

/-! A thirteen-element positive set with no dissociated five-subset. -/
open Erdos963SixtyFour
namespace Erdos963OrdinarySmall

def thirteenExample : Finset ℤ := {1,2,3,4,5,6,7,8,9,10,12,13,15}

private def sumCount (D : Finset ℤ) : ℕ :=
  (D.powerset.image fun U => ∑ u ∈ U,u).card

private theorem count_exact {D : Finset ℤ} (h : AddDissociated (D : Set ℤ)) :
    sumCount D = 2^D.card := by
  unfold sumCount
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_powerset _
  · intro S hS T hT he
    exact h (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp hT) he

private def low : Finset ℤ := {1,2,3,4,5,6}
private def high : Finset ℤ := {7,8,9,10,12,13,15}
private def row (L : Finset ℤ) : Prop := ∀ H ∈ high.powersetCard (5-L.card), L.card+H.card=5 → sumCount (L∪H)<32
private instance (L : Finset ℤ) : Decidable (row L) := by unfold row; infer_instance
private def lows : List (Finset ℤ) := [∅,{1},{2},{3},{4},{5},{6},{1,2},{1,3},{1,4},{1,5},{1,6},{2,3},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6},{1,2,3},{1,2,4},{1,2,5},{1,2,6},{1,3,4},{1,3,5},{1,3,6},{1,4,5},{1,4,6},{1,5,6},{2,3,4},{2,3,5},{2,3,6},{2,4,5},{2,4,6},{2,5,6},{3,4,5},{3,4,6},{3,5,6},{4,5,6},{1,2,3,4},{1,2,3,5},{1,2,3,6},{1,2,4,5},{1,2,4,6},{1,2,5,6},{1,3,4,5},{1,3,4,6},{1,3,5,6},{1,4,5,6},{2,3,4,5},{2,3,4,6},{2,3,5,6},{2,4,5,6},{3,4,5,6},{1,2,3,4,5},{1,2,3,4,6},{1,2,3,5,6},{1,2,4,5,6},{1,3,4,5,6},{2,3,4,5,6},{1,2,3,4,5,6}]
set_option maxRecDepth 16000 in
private theorem allLows : ∀L∈low.powerset, L∈lows := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r0 : row ∅ := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r1 : row {1} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r2 : row {2} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r3 : row {3} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r4 : row {4} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r5 : row {5} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r6 : row {6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r7 : row {1,2} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r8 : row {1,3} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r9 : row {1,4} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r10 : row {1,5} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r11 : row {1,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r12 : row {2,3} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r13 : row {2,4} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r14 : row {2,5} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r15 : row {2,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r16 : row {3,4} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r17 : row {3,5} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r18 : row {3,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r19 : row {4,5} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r20 : row {4,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r21 : row {5,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r22 : row {1,2,3} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r23 : row {1,2,4} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r24 : row {1,2,5} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r25 : row {1,2,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r26 : row {1,3,4} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r27 : row {1,3,5} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r28 : row {1,3,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r29 : row {1,4,5} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r30 : row {1,4,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r31 : row {1,5,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r32 : row {2,3,4} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r33 : row {2,3,5} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r34 : row {2,3,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r35 : row {2,4,5} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r36 : row {2,4,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r37 : row {2,5,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r38 : row {3,4,5} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r39 : row {3,4,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r40 : row {3,5,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r41 : row {4,5,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r42 : row {1,2,3,4} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r43 : row {1,2,3,5} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r44 : row {1,2,3,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r45 : row {1,2,4,5} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r46 : row {1,2,4,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r47 : row {1,2,5,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r48 : row {1,3,4,5} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r49 : row {1,3,4,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r50 : row {1,3,5,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r51 : row {1,4,5,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r52 : row {2,3,4,5} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r53 : row {2,3,4,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r54 : row {2,3,5,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r55 : row {2,4,5,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r56 : row {3,4,5,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r57 : row {1,2,3,4,5} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r58 : row {1,2,3,4,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r59 : row {1,2,3,5,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r60 : row {1,2,4,5,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r61 : row {1,3,4,5,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r62 : row {2,3,4,5,6} := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem r63 : row {1,2,3,4,5,6} := by decide +kernel
set_option maxRecDepth 20000 in
private theorem rows (L : Finset ℤ) (hL : L ⊆ low) : row L := by
  have h := allLows L (Finset.mem_powerset.mpr hL)
  simp only [lows,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r0
  · exact r1
  · exact r2
  · exact r3
  · exact r4
  · exact r5
  · exact r6
  · exact r7
  · exact r8
  · exact r9
  · exact r10
  · exact r11
  · exact r12
  · exact r13
  · exact r14
  · exact r15
  · exact r16
  · exact r17
  · exact r18
  · exact r19
  · exact r20
  · exact r21
  · exact r22
  · exact r23
  · exact r24
  · exact r25
  · exact r26
  · exact r27
  · exact r28
  · exact r29
  · exact r30
  · exact r31
  · exact r32
  · exact r33
  · exact r34
  · exact r35
  · exact r36
  · exact r37
  · exact r38
  · exact r39
  · exact r40
  · exact r41
  · exact r42
  · exact r43
  · exact r44
  · exact r45
  · exact r46
  · exact r47
  · exact r48
  · exact r49
  · exact r50
  · exact r51
  · exact r52
  · exact r53
  · exact r54
  · exact r55
  · exact r56
  · exact r57
  · exact r58
  · exact r59
  · exact r60
  · exact r61
  · exact r62
  · exact r63
private theorem check_thirteen (D : Finset ℤ) (h : D∈thirteenExample.powersetCard 5) : sumCount D<32 := by
  obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp h
  let L := D ∩ low
  let R := D \ low
  have hl : L⊆low := Finset.inter_subset_right
  have hr : R⊆high := by
    intro x hx
    obtain ⟨hxD,hxL⟩ := Finset.mem_sdiff.mp hx
    have hxA := sub hxD
    simp only [thirteenExample,low,high,Finset.mem_insert,Finset.mem_singleton] at hxA hxL ⊢
    tauto
  have hu : L∪R=D := by ext x; simp [L,R]
  have hd : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2
  have hc : L.card+R.card=5 := by rw [← Finset.card_union_of_disjoint hd, hu, card]
  have ok := rows L hl R (Finset.mem_powersetCard.mpr ⟨hr,by omega⟩) hc
  rwa [hu] at ok

theorem thirteen_positive_lower : thirteenExample.card = 13 ∧
    (∀ x ∈ thirteenExample, 0 < x) ∧ ¬HasSubset thirteenExample 5 := by
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨D,hD,hd,h⟩
  have bad := check_thirteen D (Finset.mem_powersetCard.mpr ⟨hD,hd⟩)
  rw [count_exact h,hd] at bad
  norm_num at bad

#print axioms thirteen_positive_lower
end Erdos963OrdinarySmall
