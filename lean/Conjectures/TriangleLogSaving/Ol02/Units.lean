import Conjectures.TriangleLogSaving.Ol02.Anchor

namespace Shells
open Finset OE
def requested (i : ℕ) := (0x414514514514514514514514514410514514514514534514554514554514514514514514514514514514514554514514510514514514514554514535514514514514514514514514514514514514514514514514514515514554514514514514514514514515d14514514514514514514514514514514514514514514514514514515514515d14574510516514515514514514514d145145145145145545145145145145145145145145145145144145145145145145145145145145145145145140 >>> (6*i)) % 64
def slot (i : ℕ) := requested i % 8
def resc (i : ℕ) := requested i / 8
def batch (n : ℕ) := (range 259).filter fun i => slot i = n
def bin (n t : ℕ) := ((batch n).filter fun i => resc i = t).card
def targetKey (i : ℕ) :=
  (List.range 5).foldr (fun j v =>
    let u := (cardAt i >>> (36+12*j)) % 4096
    if u = 0 then v else 2^(u / 16) + v) 0
def witnessed (i : ℕ) := balance (entry i) = true ∧
  nrows i = slot i ∧ saved i = resc i ∧ markKey i = targetKey i
instance (i : ℕ) : Decidable (witnessed i) := by unfold witnessed; infer_instance

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
lemma schedule :
    (∀ i ∈ range 258, targetKey i < targetKey (i+1)) ∧
    (batch 0).card = 1 ∧ (batch 1).card = 0 ∧ (batch 2).card = 0 ∧ (batch 3).card = 0 ∧
    (batch 4).card = 6 ∧ (∀ i ∈ batch 4, resc i = 0) ∧ (batch 5).card = 252 ∧
    bin 5 0 = 235 ∧ bin 5 1 = 3 ∧ bin 5 2 = 10 ∧ bin 5 3 = 3 ∧ bin 5 4 = 1 := by
  decide +kernel

def chunk (a b : ℕ) := ∀ i ∈ Ico a b, witnessed i
instance (a b : ℕ) : Decidable (chunk a b) := by unfold chunk; infer_instance

end Shells

namespace Shells
open Finset OE
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma block0 : chunk 0 19 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma block1 : chunk 19 38 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma block2 : chunk 38 57 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma block3 : chunk 57 76 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma block4 : chunk 76 95 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma block5 : chunk 95 114 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma block6 : chunk 114 133 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma block7 : chunk 133 152 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma block8 : chunk 152 171 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma block9 : chunk 171 190 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma block10 : chunk 190 209 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma block11 : chunk 209 228 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma block12 : chunk 228 247 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma block13 : chunk 247 259 := by decide +kernel

theorem complete (i : ℕ) (hi : i ∈ range 259) : witnessed i := by
  have h := mem_range.mp hi
  by_cases x0 : i < 19
  · exact block0 i (mem_Ico.mpr (by omega))
  by_cases x1 : i < 38
  · exact block1 i (mem_Ico.mpr (by omega))
  by_cases x2 : i < 57
  · exact block2 i (mem_Ico.mpr (by omega))
  by_cases x3 : i < 76
  · exact block3 i (mem_Ico.mpr (by omega))
  by_cases x4 : i < 95
  · exact block4 i (mem_Ico.mpr (by omega))
  by_cases x5 : i < 114
  · exact block5 i (mem_Ico.mpr (by omega))
  by_cases x6 : i < 133
  · exact block6 i (mem_Ico.mpr (by omega))
  by_cases x7 : i < 152
  · exact block7 i (mem_Ico.mpr (by omega))
  by_cases x8 : i < 171
  · exact block8 i (mem_Ico.mpr (by omega))
  by_cases x9 : i < 190
  · exact block9 i (mem_Ico.mpr (by omega))
  by_cases x10 : i < 209
  · exact block10 i (mem_Ico.mpr (by omega))
  by_cases x11 : i < 228
  · exact block11 i (mem_Ico.mpr (by omega))
  by_cases x12 : i < 247
  · exact block12 i (mem_Ico.mpr (by omega))
  exact block13 i (mem_Ico.mpr (by omega))

end Shells
