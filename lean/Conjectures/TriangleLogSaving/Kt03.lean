import Mathlib
import Conjectures.TriangleLogSaving.Kt03.Structure
import Conjectures.TriangleLogSaving.Kt03.Recover
import Conjectures.TriangleLogSaving.Kt03.Pairs
import Conjectures.TriangleLogSaving.Kt03.Sweep
import Conjectures.TriangleLogSaving.Kt03.Checks

/- SPDX-License-Identifier: Apache-2.0
   Adapted from xc01's Kc05 proof (goldbach-proofs f805fa5b39).
   The incidence structure, assignment of the two check bits, and certificates
   are new for this 176-row design. Its left kernel supplies five independent
   equations, including for cliques with nested children. -/

theorem Conjectures.TriangleLogSaving.Kt03 : (open scoped Classical in
let D := Finset.range 171
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let I := Finset.range 176
let P := Finset.range 28
let K := Finset.Ico 28 176
let enc := fun U : Finset ℕ =>
  Even (U ∩ (Finset.Ico 49 91 ∪ Finset.Ico 133 171)).card ∧
  Even (U ∩ Finset.Ico 91 171).card
let design := fun (r : ℕ → Finset ℕ) (owner : ℕ → ℕ) =>
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = 176 ∧
  (∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3) ∧
  (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
  (∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap p).card ∧ (gap p).card ≤ 2) ∧
  (P.filter fun p => (gap p).card = 2).card = 11 ∧
  (∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
  (∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion gap) → (r i).card = 2) ∧
  (∀ i ∈ I, enc (r i)) ∧
  robust D (I.image r)
∃ (r : ℕ → Finset ℕ) (owner : ℕ → ℕ), design r owner) := by
  exact KTThree.designOfRecovery (KTThree.bridge KTThree.rootOK KTThree.emptyOK
    KTThree.pairDone KTThree.sweepDone)
