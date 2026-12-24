import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Common
import Mathlib.Order.Interval.Finset.Nat

/- The structural requirements are those of the KT01 design
   (E005-TLS-KT01, Apache-2.0). As in JR11/Clique by cyrofan, check the
   absence of four pairwise intersecting parents via their intersection
   graph. Here we intersect three open neighborhoods simultaneously. -/
namespace KAO
open Finset

private def kids : Finset ℕ := Ico 28 178
private def missed (p : ℕ) := r p \ ((kids.filter fun i => owner i = p).biUnion r)

private def stamp (U : Finset ℕ) : ℕ := ∑ x ∈ U, 2^x

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private lemma stampCount : (I.image (stamp ∘ r)).card = I.card := by decide +kernel

lemma rowInjective : Set.InjOn r (↑I : Set ℕ) := by
  intro i hi j hj he
  exact injOn_of_card_image_eq stampCount hi hj (congrArg stamp he)

private lemma rowCount : (I.image r).card = 178 :=
  (card_image_of_injOn rowInjective).trans (card_range _)

private def links (i : ℕ) : ℕ :=
  ([66089986, 267356161, 268433408, 268170240, 268434432, 264240128, 264239104, 234617856, 268418048, 268418048, 3673017, 260048886, 267912189, 267912189, 87556349, 217580542, 267912190, 265815038, 116392822, 260094, 522237, 391167, 504735, 506879, 228351, 473983, 523262, 244734] : List ℕ).getD i 0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private lemma adjacent : ∀ i ∈ parents, ∀ j ∈ parents,
    i ≠ j → ¬ Disjoint (r i) (r j) → (links i).testBit j = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private lemma triangles : ∀ i ∈ parents, ∀ j ∈ parents, (links i).testBit j = true →
    ∀ k ∈ parents, (links i).testBit k = true → (links j).testBit k = true →
    links i &&& links j &&& links k = 0 := by decide +kernel

private lemma fourParents : ∀ W ∈ parents.powersetCard 4,
    ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j) := by
  intro W hW
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hW
  by_contra! h
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ :=
    three_lt_card_iff.mp (show 3 < W.card by omega)
  have edge {i j} (hi : i ∈ W) (hj : j ∈ W) (hne : i ≠ j) :=
    adjacent i (sub hi) j (sub hj) hne (h i hi j hj hne)
  have zero := triangles a (sub ha) b (sub hb) (edge ha hb ab)
    c (sub hc) (edge ha hc ac) (edge hb hc bc)
  have hd' : (links a &&& links b &&& links c).testBit d = true := by
    rw [Nat.testBit_and,Nat.testBit_and,edge ha hd ad,edge hb hd bd,edge hc hd cd]
    rfl
  simp [zero] at hd'

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
private lemma degrees : ∀ x ∈ D, (parents.filter fun p => x ∈ r p).card = 3 := by
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
private lemma parentSizes : ∀ p ∈ parents, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧
    1 ≤ (missed p).card ∧ (missed p).card ≤ 2 := by
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
lemma allSingles : (parents.filter fun p => (missed p).card = 1).card = 28 := by
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
private lemma childSizes : ∀ i ∈ kids, owner i ∈ parents ∧ r i ⊆ r (owner i) ∧
    2 ≤ (r i).card ∧ (r i).card ≤ 7 := by
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
private lemma siblings : ∀ i ∈ kids, ∀ j ∈ kids, i ≠ j → owner i = owner j → Disjoint (r i) (r j) := by
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
private lemma leaks : ∀ i ∈ kids, ¬ Disjoint (r i) (parents.biUnion missed) → (r i).card = 2 := by
  decide +kernel

def A : Finset ℕ := {74,75,76,77,79,80,81,83,85,87,88,89,90,92,93,94,95,98,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,124,125,126,127,128,130,131,132,133,134,135,137,138,139,141,142,143,144,145,147,148,149,150,151,152,153,154,155,157,158,160,161,163,164,165,166,167,168,169,170}
def B : Finset ℕ := {74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,103,104,105,106,108,109,110,111,112,113,114,115,116,117,119,123,124,125,126,128,129,131,132,133,134,135,136,138,139,140,141,142,144,145,146,147,148,149,150,151,152,153,155,157,158,159,160,161,162,164,165,166,167,169}

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
lemma encoded : ∀ i ∈ I, Even (r i ∩ A).card ∧ Even (r i ∩ B).card := by
  decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 32768 in
lemma counts : A ∈ D.powersetCard 80 ∧ B ∈ D.powersetCard 80 ∧ A ≠ B ∧
    ¬ (3 * (parents.filter fun p => (missed p).card = 1).card ≤
       (D \ (A ∪ B)).card + 2 * (178 - 175) + (if 178 = (179 : ℕ) then 2 else 0)) := by
  rw [mem_powersetCard,mem_powersetCard,allSingles]
  decide +kernel

lemma structureOK :
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = 178 ∧
  (∀ x ∈ D, (parents.filter fun p => x ∈ r p).card = 3) ∧
  (∀ W ∈ parents.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
  (∀ p ∈ parents, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (missed p).card ∧ (missed p).card ≤ 2) ∧
  (∀ i ∈ kids, owner i ∈ parents ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
  (∀ i ∈ kids, ∀ j ∈ kids, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
  (∀ i ∈ kids, ¬ Disjoint (r i) (parents.biUnion missed) → (r i).card = 2) :=
  ⟨fun i hi => (rowOK i hi).1, rowCount, degrees, fourParents, parentSizes, childSizes, siblings, leaks⟩

end KAO
