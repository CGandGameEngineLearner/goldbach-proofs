import Conjectures.TriangleLogSaving.Nx05.NxData
namespace NXF
open Finset

def rare (i j : ℕ) : Prop := (i = 5 ∧ (j=12 ∨ j=24)) ∨ (i=12 ∧ j=24) ∨ (i=16 ∧ j=22) ∨ (i=17 ∧ j=24)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
instance (i j : ℕ) : Decidable (rare i j) := by unfold rare;infer_instance
def test (i j : ℕ) : Prop :=
  let a := (R i).card + (R j).card
  let t := (R i ∩ R j).card
  if i < 28 then
    U i * V j ≠ U j * V i ∧ (4*a + 121*t < 684 ∨ rare i j ∨ R j ⊂ R i)
  else a + 159*t < 171 ∨ (a + 159*t = 171 ∧ V i ≠ V j)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
instance (i j : ℕ) : Decidable (test i j) := by unfold test;split <;> infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma subtest : ∀ i : Fin 175, ∀ x ∈ R i.val, x < 171 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma firstgrid : ∀ i : Fin 4, ∀ j : Fin 175, i.val < j.val → test i.val j.val := by decide +kernel
end NXF
