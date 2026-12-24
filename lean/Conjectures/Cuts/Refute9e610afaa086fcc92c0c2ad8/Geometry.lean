import Conjectures.Cuts.Refute9e610afaa086fcc92c0c2ad8.Rows

/- SPDX-License-Identifier: Apache-2.0
Geometry and the exceptional union for KC01. All index sets start at zero. -/

namespace KCOneFrame
open Finset
open Puncture (I)

def parentsSet := range 28
def kidsSet := Ico 28 175

def gapOf (f : ℕ → Finset ℕ) (p : ℕ) :=
  f p \ ((kidsSet.filter fun i => label i = p).biUnion f)

def holesOf (f : ℕ → Finset ℕ) := parentsSet.biUnion (gapOf f)
def touchingOf (f : ℕ → Finset ℕ) :=
  kidsSet.filter fun i => ¬ Disjoint (f i) (holesOf f)
def footprint (f : ℕ → Finset ℕ) := holesOf f ∪ (touchingOf f).biUnion f

def explicitRow (i : ℕ) := (rows i).toFinset

lemma rows_eq : explicitRow = R := by
  funext i
  by_cases h : i < 175
  · exact tab (mem_range.mpr h)
  · ext x
    simp [explicitRow, mem, hit, rb, rows, h, Puncture.mask]

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 16384 in
lemma onThree : ∀ x ∈ D, (parentsSet.filter fun p => x ∈ R p).card = 3 := by
  rw [← rows_eq]
  decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 16384 in
lemma bounds : ∀ p ∈ parentsSet, 11 ≤ (R p).card ∧ (R p).card ≤ 26 ∧
    1 ≤ (gapOf R p).card ∧ (gapOf R p).card ≤ 2 := by
  rw [← rows_eq]
  decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 16384 in
lemma twelve : (parentsSet.filter fun p => (gapOf R p).card = 2).card = 12 := by
  rw [← rows_eq]
  decide +kernel

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 16384 in
lemma kidsBound : ∀ i ∈ kidsSet, 2 ≤ (R i).card ∧ (R i).card ≤ 7 := by
  rw [← rows_eq]
  decide +kernel

lemma kids : ∀ i ∈ kidsSet, label i ∈ parentsSet ∧ R i ⊆ R (label i) ∧
    2 ≤ (R i).card ∧ (R i).card ≤ 7 := by
  intro i hi
  exact ⟨mem_range.mpr (label_lt i),fun _ hx => par hx,kidsBound i hi⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma hitsSmall : ∀ i ∈ kidsSet, ¬ Disjoint (R i) (holesOf R) → (R i).card = 2 := by
  rw [← rows_eq]
  decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma count : (footprint R).card = 119 := by
  rw [← rows_eq]
  decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma overlap : (holesOf R).card = 40 ∧ (touchingOf R).card = 80 ∧
    ((footprint R) \ holesOf R).card = 79 ∧
    R 68 = {41,45} ∧ R 73 = {45,54} ∧ 41 ∈ holesOf R ∧ 54 ∈ holesOf R ∧
    45 ∉ holesOf R := by
  rw [← rows_eq]
  decide +kernel

end KCOneFrame
