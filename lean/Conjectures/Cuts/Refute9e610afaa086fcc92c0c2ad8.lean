import Mathlib
import Conjectures.Cuts.Refute9e610afaa086fcc92c0c2ad8.Design
import Conjectures.Cuts.Refute9e610afaa086fcc92c0c2ad8.Robust

/- SPDX-License-Identifier: Apache-2.0
A counterexample to KC01. Rows 68 and 73 share the partner 45.
The 80 two-point readings meeting a hole bring only 79 new points.
See Geometry.overlap in namespace KCOneFrame and the full recovery checks. -/

theorem Conjectures.Cuts.Refute9e610afaa086fcc92c0c2ad8 : ¬ (open scoped Classical in
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let D := Finset.range 171
let idx := fun q : ℕ => (Q.filter fun x => x < q).card
let realCut := fun V : Finset ℕ => (cut V).image idx
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let I := Finset.range 175
let P := Finset.range 28
let K := Finset.Ico 28 175
let enc := fun U : Finset ℕ =>
  ∃ V ∈ (Finset.range 169).powerset, realCut V = U ∨ realCut V = D \ U
let design := fun (r : ℕ → Finset ℕ) (owner : ℕ → ℕ) =>
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = 175 ∧
  (∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3) ∧
  (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
  (∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap p).card ∧ (gap p).card ≤ 2) ∧
  (P.filter fun p => (gap p).card = 2).card = 12 ∧
  (∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
  (∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion gap) → (r i).card = 2) ∧
  (∀ i ∈ I, enc (r i)) ∧
  robust D (I.image r)
∀ (r : ℕ → Finset ℕ) (owner : ℕ → ℕ), design r owner →
let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
let holes := P.biUnion gap
let touching := K.filter fun i => ¬ Disjoint (r i) holes
(holes ∪ touching.biUnion r).card = 120) := by
  classical
  intro claim
  have h := claim KCOneFrame.R KCOneFrame.label
  have wrong : (KCOneFrame.footprint KCOneFrame.R).card = 120 := by
    apply h
    refine ⟨fun i _ => KCOneFrame.inside i, KCOneFrame.sizeImage, KCOneFrame.onThree,
      KCOneFrame.four, KCOneFrame.bounds, KCOneFrame.twelve, KCOneFrame.kids,
      KCOneFrame.siblings, KCOneFrame.hitsSmall, ?_, KCOneFrame.robust⟩
    simp only [ite_not]
    exact KCOneFrame.actualCuts
  exact (by decide : (119 : ℕ) ≠ 120) (KCOneFrame.count.symm.trans wrong)
