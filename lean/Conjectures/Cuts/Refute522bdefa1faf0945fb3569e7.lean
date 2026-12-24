import Mathlib
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Recover
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Pairs
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Sweep
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Checks

/- SPDX-License-Identifier: Apache-2.0
   New 178-row counterexample for NY02. This adapts the public formal
   arguments for KC05 (sub_3994182e9d5d280149f0ece6d47e37d8) and
   KT05 (sub_9a459418bc95d2f29f2162eac35aa185) in goldbach-proofs,
   including their use of the earlier KT01, KB03, JR06 and JD05 work.

   Four disjoint child pairs join eight of the 28 singleton gap
   points. The remaining 48 incidences use distinct points outside
   the gaps, giving 76 points outside both labels. A potential
   difference between signals is treated first on small supports.
   Otherwise its nonzero measured entries after erasure have to form
   a clique. Integer relations and extra coordinates forced to vanish
   by inclusions eliminate each clique, then the integer left inverse
   gives equality at each point. -/

open KAO
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7 : ¬ (open scoped Classical in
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
  3 * (P.filter fun p => (gap p).card = 1).card ≤ Z.card + 2 * (n-175) + (if n = 179 then 2 else 0)) := by
  intro proposed
  obtain ⟨inside,ct,cover,sp,sz,ch,sep,edge⟩ := structureOK
  exact counts.2.2.2 (proposed 178 (by decide) A counts.1 B counts.2.1 counts.2.2.1 r owner
    ⟨inside,ct,cover,sp,sz,ch,sep,edge,encoded,bridge rootOK emptyOK pairDone sweepDone⟩)
