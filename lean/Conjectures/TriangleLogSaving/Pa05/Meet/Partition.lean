import Conjectures.TriangleLogSaving.Pa05.Meet.Cases
import Conjectures.TriangleLogSaving.Pa05.Meet.Tree

/- SPDX-License-Identifier: Apache-2.0
   A direction common to both repairs is paid for once. All remaining
   directions belong to blocks with one nontrivial equation on each. -/
namespace CollisionSpan
open Finset XFour

def within (n : ℕ) (bs : List (Finset ℕ)) : Prop := ∃ b ∈ bs, S n ⊆ b
instance (n bs) : Decidable (within n bs) := by unfold within; infer_instance

def boundCheck (k l m : ℕ) (H : Finset ℕ) (bs : List (Finset ℕ)) : Prop :=
  (∀ b ∈ bs, b ⊆ I ∧ b.Nonempty) ∧
  H.card + (bs.map fun b => b.card - 1).sum = m ∧
  (∀ n ∈ lit k, n ∈ H ∨ within n bs) ∧
  (∀ n ∈ lit l, (n ∈ H ∧ ∀ i ∈ S n, valAt k n i = valAt l n i) ∨ within n bs)
instance (k l m H bs) : Decidable (boundCheck k l m H bs) := by
  unfold boundCheck
  infer_instance

def threeBlocks : List (Finset ℕ) :=
  [{48,125,136},
   {31,34,44,56,73,83,94,95,100,102,113,114,115,123,124,132,134,147,148,152,163,164,180},
   {32,33,62,64,65,74,82,85,88,90,91,99,112,116,120,121,122,128,130,131,133,135,137,138,139,145,146,149,150,160,161,162}]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
theorem normal_form :
    (∀ b ∈ threeBlocks, b ⊆ I ∧ b.Nonempty) ∧
    (threeBlocks.map fun b => b.card - 1).sum = 55 ∧
    (∀ n ∈ core, within n threeBlocks) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem sample_ranks :
    ∀ t ∈ targets, t.1 ∈ range 42 ∧ t.2.1 ∈ range 42 ∧ t.1 < t.2.1 ∧
      commonCount t.1 t.2.1 55 = t.2.2 ∧
      boundCheck t.1 t.2.1 55 ∅ threeBlocks := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem sizes_one : ∀ k ∈ range 42, cost k ≤ 32 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem high :
    ∀ t ∈ cases5, t.1 ∈ range 42 ∧ t.2.1 ∈ range 42 ∧ t.1 < t.2.1 ∧
      commonCount t.1 t.2.1 t.2.2 ∈ depths ∧ 24 ≤ commonCount t.1 t.2.1 t.2.2 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem total_list :
    (targets.image fun t => t.2.2) ∪
      (cases5.image fun t => commonCount t.1 t.2.1 t.2.2) = depths := by decide +kernel

end CollisionSpan
