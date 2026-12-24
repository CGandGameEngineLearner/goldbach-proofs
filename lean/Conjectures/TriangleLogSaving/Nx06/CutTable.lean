import Conjectures.TriangleLogSaving.Nx06.Inv

namespace XFour.PairCuts
open Finset

def parents := Finset.range 28

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma parentDegree : ∀ x ∈ D, (parents.filter fun i => x ∈ r i).card = 3 :=
  by decide +kernel

/- A nonzero change supported on two scores must annihilate both tail
   rows used in the first minor. On such pairs both extra measurements
   have a nonzero minor with row 174. The incidence tests account
   separately for a measurement that reverses sign. -/
def tail (i : ℕ) : ℤ := adj 171 i + 2 * adj 172 i + 3 * adj 173 i
def probe (q i : ℕ) : ℤ := adj 48 i + adj q i
def det (f : ℕ → ℤ) (i j : ℕ) : ℤ := adj 174 i * f j - adj 174 j * f i

def meets (C : Finset ℕ) (i : ℕ) : Prop :=
  ¬ Disjoint (r i) C ∧ (C ⊆ r i → C = r i)
instance (C : Finset ℕ) (i : ℕ) : Decidable (meets C i) := by
  unfold meets
  infer_instance

def edgeOK (i j : ℕ) : Prop :=
  det tail i j ≠ 0 ∨
    28 ≤ i ∧ 28 ≤ j ∧ det (probe 49) i j ≠ 0 ∧ det (probe 67) i j ≠ 0 ∧
    (meets {48,49} i → meets {48,49} j →
      (i = 38 ∧ j = 90) ∨ (i = 70 ∧ j = 150)) ∧
    (meets {48,67} i → meets {48,67} j → i = 45 ∧ j = 109)
instance (i j : ℕ) : Decidable (edgeOK i j) := by
  unfold edgeOK
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma table : ∀ i ∈ I, ∀ j ∈ nbr i, edgeOK i j := by decide +kernel

end XFour.PairCuts
