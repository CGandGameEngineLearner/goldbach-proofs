import Conjectures.TriangleLogSaving.Ob02.Tree
namespace OBTwo
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma branch0 : ∀ i : Fin 4, pass (i.val+0) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma branch1 : ∀ i : Fin 4, pass (i.val+4) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma branch2 : ∀ i : Fin 4, pass (i.val+8) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma branch3 : ∀ i : Fin 4, pass (i.val+12) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma branch4 : ∀ i : Fin 4, pass (i.val+16) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma branch5 : ∀ i : Fin 4, pass (i.val+20) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma branch6 : ∀ i : Fin 4, pass (i.val+24) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma branch7 : ∀ i : Fin 58, pass (i.val+28) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma branch8 : ∀ i : Fin 91, pass (i.val+86) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma allBranches : ∀ i : Fin 177, pass i.val := by
  intro i
  by_cases h0 : i.val < 4
  · have e := branch0 ⟨i.val-0,by omega⟩
    simpa only [Nat.sub_add_cancel (show 0 ≤ i.val by omega)] using e
  by_cases h1 : i.val < 8
  · have e := branch1 ⟨i.val-4,by omega⟩
    simpa only [Nat.sub_add_cancel (show 4 ≤ i.val by omega)] using e
  by_cases h2 : i.val < 12
  · have e := branch2 ⟨i.val-8,by omega⟩
    simpa only [Nat.sub_add_cancel (show 8 ≤ i.val by omega)] using e
  by_cases h3 : i.val < 16
  · have e := branch3 ⟨i.val-12,by omega⟩
    simpa only [Nat.sub_add_cancel (show 12 ≤ i.val by omega)] using e
  by_cases h4 : i.val < 20
  · have e := branch4 ⟨i.val-16,by omega⟩
    simpa only [Nat.sub_add_cancel (show 16 ≤ i.val by omega)] using e
  by_cases h5 : i.val < 24
  · have e := branch5 ⟨i.val-20,by omega⟩
    simpa only [Nat.sub_add_cancel (show 20 ≤ i.val by omega)] using e
  by_cases h6 : i.val < 28
  · have e := branch6 ⟨i.val-24,by omega⟩
    simpa only [Nat.sub_add_cancel (show 24 ≤ i.val by omega)] using e
  by_cases h7 : i.val < 86
  · have e := branch7 ⟨i.val-28,by omega⟩
    simpa only [Nat.sub_add_cancel (show 28 ≤ i.val by omega)] using e
  by_cases h8 : i.val < 177
  · have e := branch8 ⟨i.val-86,by omega⟩
    simpa only [Nat.sub_add_cancel (show 86 ≤ i.val by omega)] using e
  omega
end OBTwo
