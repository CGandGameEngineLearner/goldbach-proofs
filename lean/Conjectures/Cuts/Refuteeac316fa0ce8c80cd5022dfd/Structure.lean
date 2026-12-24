import Conjectures.Cuts.Refuteeac316fa0ce8c80cd5022dfd.Rows
import Conjectures.TriangleLogSaving.Rg02

/- The row lists give a smaller representation for the cardinality
   calculations. As in Kc05.Structure, the gap conditions can be checked
   directly on the finite sets. The last check identifies all possible
   double gaps for point 6 using the two parity coordinates. -/
namespace KC2Frame
open Finset
open Puncture (I)

def P := range 28
def C := Ico 28 175
def sets (i : ℕ) := (rows i).toFinset
def gap (p : ℕ) := sets p \ ((C.filter fun i => label i = p).biUnion sets)

lemma sets_eq : sets = R := by
  funext i
  by_cases hi : i < 175
  · exact tab (mem_range.mpr hi)
  ext x
  simp [sets,rows,hi,mem,hit,rb,Puncture.mask]

lemma in_D (i : ℕ) : sets i ⊆ D := by rw [sets_eq]; exact inside i

lemma count : (I.image sets).card = 175 := by
  rw [sets_eq,card_image_of_injOn distinct]
  exact card_range _

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 16384 in
lemma cover3 : ∀ x ∈ D, (P.filter fun p => x ∈ sets p).card = 3 := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 16384 in
lemma bounds : ∀ p ∈ P, 11 ≤ (sets p).card ∧ (sets p).card ≤ 26 ∧
    1 ≤ (gap p).card ∧ (gap p).card ≤ 2 := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 16384 in
lemma doubles : (P.filter fun p => (gap p).card = 2).card = 12 := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 16384 in
lemma child : ∀ i ∈ C, label i ∈ P ∧ sets i ⊆ sets (label i) ∧
    2 ≤ (sets i).card ∧ (sets i).card ≤ 7 := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 16384 in
lemma disjoint_children : ∀ i ∈ C, ∀ j ∈ C,
    i ≠ j → label i = label j → Disjoint (sets i) (sets j) := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 16384 in
lemma hole_pairs : ∀ i ∈ C, ¬ Disjoint (sets i) (P.biUnion gap) →
    (sets i).card = 2 := by decide +kernel

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 16384 in
lemma possibilities : (P.filter fun p => (gap p).card = 2 ∧
    ∀ y ∈ gap p, RGTwo.code y = 2) = {11,20,27} := by decide +kernel

end KC2Frame
