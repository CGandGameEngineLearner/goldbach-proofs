import Mathlib
import Conjectures.Cuts.Refutea150738d8e32fca60c92b58a.Sweep
import Conjectures.Cuts.Refutea150738d8e32fca60c92b58a.PairA
import Conjectures.Cuts.Refutea150738d8e32fca60c92b58a.PairB
import Conjectures.Cuts.Refutea150738d8e32fca60c92b58a.RootA
import Conjectures.Cuts.Refutea150738d8e32fca60c92b58a.RootB

/- SPDX-License-Identifier: Apache-2.0
   Based on xc01's Kt04 in goldbach-proofs at b1fd62e7d8
   and the Jd05, Jr06 and Je01 proofs credited there.
   The 179 rows and the certificates here are new.

   All 28 gaps are singletons. The first 74 points have neither
   label. Five children join two singleton gaps each, accounting
   for ten shared incidences. The claimed bound would be 84 ≤ 82.

   The proof first handles differences supported in a union of two
   parents. In the remaining case the rows on which the signed
   readings differ form a clique after erasure. Nested rows have
   equal signed differences. Integer relations on these differences
   force the erased reading, and then each surviving reading, to
   agree. Triangular elimination recovers the signal. -/
namespace KAO.SweepCert
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma allSafe : (indices).all safeRow = true := by
  change ([0,1] ++
    [2] ++
    [3] ++
    [4] ++
    [5] ++
    [6,7,8] ++
    [9,10,11] ++
    [12] ++
    [13] ++
    [14,15,16] ++
    [17,18,19] ++
    [20] ++
    [21,22] ++
    [23,24,25,26,27]).all safeRow = true
  simp only [List.all_append,allSafe0,allSafe1,allSafe2,allSafe3,allSafe4,allSafe5,allSafe6,allSafe7,allSafe8,allSafe9,allSafe10,allSafe11,allSafe12,allSafe13,Bool.and_self]
end KAO.SweepCert


namespace KAO
open SweepCert

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
theorem sweepDone : sweepOK := by
  apply sweep_all
  intro p hp
  apply List.all_eq_true.mp allSafe
  rw [← List.mem_toFinset,indices_ok.1]
  exact hp

end KAO

namespace KAO
open Finset PairCert
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma pSafe : (List.range 171).all pairAt = true := by
  change ([0,1,2,3,4,5,6] ++
    [7,8,9,10,11,12,13] ++
    [14,15,16,17,18,19,20] ++
    [21,22,23,24,25,26,27,28] ++
    [29,30,31,32,33,34,35,36] ++
    [37,38,39,40,41,42,43,44,45] ++
    [46,47,48,49,50,51,52,53,54] ++
    [55,56,57,58,59,60,61,62,63,64] ++
    [65,66,67,68,69,70,71,72,73,74,75] ++
    [76,77,78,79,80,81,82,83,84,85,86,87,88] ++
    [89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] ++
    [105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125] ++
    [126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170]).all pairAt = true
  simp only [List.all_append,pSafe0,pSafe1,pSafe2,pSafe3,pSafe4,pSafe5,pSafe6,pSafe7,pSafe8,pSafe9,pSafe10,pSafe11,pSafe12,Bool.and_self]

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma pairDone : pairOK := by
  apply pairDoneOf
  intro x hx y hy lt
  have a := List.all_eq_true.mp pSafe x (List.mem_range.mpr (mem_range.mp hx))
  have b := List.all_eq_true.mp a y (List.mem_range.mpr (mem_range.mp hy))
  simpa only [not_le.mpr lt,decide_false,Bool.false_or] using b

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma verified : (List.range 179).all goodRoot = true := by
  change ([0] ++
    [1] ++
    [2] ++
    [3] ++
    [4] ++
    [5] ++
    [6] ++
    [7] ++
    [8] ++
    [9] ++
    [10,11] ++
    [12,13] ++
    [14,15] ++
    [16,17] ++
    [18,19,20] ++
    [21,22] ++
    [23,24,25] ++
    [26,27,28,29,30,31] ++
    [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178]).all goodRoot = true
  simp only [List.all_append,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,Bool.and_self]

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma rootOK : ∀ i ∈ I, goodRoot i = true :=
  fun i hi => List.all_eq_true.mp verified i (List.mem_range.mpr (mem_range.mp hi))
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma emptyOK : valid [] = true := by decide +kernel
end KAO

open KAO in
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
theorem Conjectures.Cuts.Refutea150738d8e32fca60c92b58a : ¬ (open scoped Classical in
let D := Finset.range 171
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
∀ n ∈ Finset.Icc 175 179, ∀ A ∈ D.powersetCard 80, ∀ B ∈ D.powersetCard 80, A ≠ B →
let Z := D \ (A ∪ B)
let I := Finset.range n
let P := Finset.range 28
let K := Finset.Ico 28 n
let enc := fun U : Finset ℕ => Even (U ∩ A).card ∧ Even (U ∩ B).card
let design := fun (r : ℕ → Finset ℕ) (owner : ℕ → ℕ) =>
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = n ∧
  (∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3) ∧
  (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
  (∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap p).card ∧ (gap p).card ≤ 2) ∧
  (∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
  (∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion gap) → (r i).card = 2) ∧
  (∀ i ∈ I, enc (r i)) ∧
  robust D (I.image r)
∀ r owner, design r owner →
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  3 * (P.filter fun p => (gap p).card = 1).card ≤ Z.card + 2 * (n-175)) := by
  intro proposed
  have design := structureOK
  obtain ⟨inside,ct,cover,sp,sz,ch,sep,edge⟩ := design
  exact counts.2.2.2 (proposed 179 (by decide) A counts.1 B counts.2.1 counts.2.2.1 r owner
    ⟨inside,ct,cover,sp,sz,ch,sep,edge,encoded,bridge rootOK emptyOK pairDone sweepDone⟩)

