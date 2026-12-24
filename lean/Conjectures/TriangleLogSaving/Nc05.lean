import Mathlib
import Conjectures.TriangleLogSaving.Nc05.Rest

/- SPDX-License-Identifier: Apache-2.0
Adapted for NC05 from the KT01 witness and proofs by E005-TLS-KT01
(goldbach-proofs b3fab6d468fe52c8f99da2b3c8dc7504c48a1b4c).
The parent incidence is retained up to renumbering. The child partition,
incidence lists and integer certificates have been regenerated.
Original KT01 credits follow.
Adapted from goldbach-proofs 1cfbcb3fba, cyrofan JR11 Rows, Clique,
Inverse and Je01 by carl-joseph-lee.
All child partitions, numbering and arithmetic certificates checked here.
-/


-- Final
open NC05Cert

set_option maxRecDepth 4096 in
private lemma triple_logic (A B C : Prop) :
    ((A ↔ ¬ B) ∧ ¬ (B ↔ ¬ C)) ↔ ((A ↔ ¬ B) ∧ (A ↔ ¬ C)) := by
  tauto

set_option maxRecDepth 4096 in
theorem Conjectures.TriangleLogSaving.Nc05 : (open scoped Classical in
let D := Finset.range 171
let I := Finset.range 175
let P := Finset.range 28
let K := Finset.Ico 28 175
let enc := fun U : Finset ℕ =>
  Even (U ∩ (Finset.Ico 48 91 ∪ Finset.Ico 134 171)).card ∧
  Even (U ∩ Finset.Ico 91 171).card
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
let sep := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
let tests := fun H : Finset (Finset ℕ) =>
  (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => sep U x y ∧ sep U x z).card ∧
    ∀ w ∈ D, w ≠ x → w ≠ y → w ≠ z →
      2 ≤ (H.filter fun U => sep U x y ∧ ¬ sep U z w).card) ∧
  ∀ E ∈ H, ∀ d : ℕ → ℝ, (∀ U ∈ H.erase E, lin U d = 0) → ∀ i ∈ D, d i = 0
let design := fun (r : ℕ → Finset ℕ) (owner : ℕ → ℕ) =>
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = 175 ∧
  (∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3) ∧
  (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
  (∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap p).card ∧ (gap p).card ≤ 2) ∧
  (P.filter fun p => (gap p).card = 2).card = 11 ∧
  (∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
  (∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion gap) → (r i).card = 2) ∧
  (∀ i ∈ I, enc (r i)) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (gap p) (gap q))
∃ (r : ℕ → Finset ℕ) (owner : ℕ → ℕ), design r owner ∧ tests (I.image r)) := by
  refine ⟨NC05Cert.r, NC05Cert.owner, ⟨inside, ?_, three, four, sizes, doubles, children, siblings, leak,
    encoded, separate_gaps⟩, ?_, erase_rank⟩
  · exact (Finset.card_image_of_injOn distinct).trans (Finset.card_range 175)
  intro x hx y hy z hz xy xz yz
  have hc : ∀ u ∈ NC05Cert.D, traceCol u = points u := fun _ h => point_eq h
  constructor
  · have b := cut hc passes hx hy hy hz xy (by omega)
    have e : H.filter (NC05Cert.cond x y y z) =
        H.filter (fun U => NC05Cert.sep U x y ∧ NC05Cert.sep U x z) := by
      ext U
      rw [Finset.mem_filter, Finset.mem_filter]
      exact and_congr_right fun _ => triple_logic (x ∈ U) (y ∈ U) (z ∈ U)
    rw [e] at b
    exact b
  · intro w hw wx wy wz
    exact cut hc passes hx hy hz hw xy (by omega)
