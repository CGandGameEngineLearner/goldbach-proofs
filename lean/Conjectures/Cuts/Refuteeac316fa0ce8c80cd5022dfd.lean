import Mathlib
import Conjectures.Cuts.Refuteeac316fa0ce8c80cd5022dfd.Coding
import Conjectures.Cuts.Refuteeac316fa0ce8c80cd5022dfd.Structure
import Conjectures.Cuts.Refuteeac316fa0ce8c80cd5022dfd.DenseChecks
import Conjectures.Cuts.Refuteeac316fa0ce8c80cd5022dfd.Recovery

/- The two parity bits are only used in the necessary direction. Even
   if fewer than three of these gaps were counted, four is impossible. -/
namespace KC2Frame
open Finset

lemma at_most_three {B : Finset ℕ}
    (hb : ∀ p ∈ B, p ∈ P ∧ (gap p).card = 2 ∧ ∀ y ∈ gap p, 6 = y ∨ Enc {6,y}) :
    B.card ≤ 3 := by
  have sub : B ⊆ (P.filter fun p => (gap p).card = 2 ∧
      ∀ y ∈ gap p, RGTwo.code y = 2) := by
    intro p hp
    obtain ⟨pm,sz,tags⟩ := hb p hp
    exact mem_filter.mpr ⟨pm,sz,fun y hy =>
      pair_six (in_D p (mem_sdiff.mp hy).1) (tags y hy)⟩
  rw [possibilities] at sub
  exact (card_le_card sub).trans (by decide)

lemma coded_sets : ∀ i ∈ Puncture.I, Enc (sets i) := by
  rw [sets_eq]
  exact allEncoded

end KC2Frame

/- SPDX-License-Identifier: Apache-2.0
KC02 counterexample. In the increasing prime order, point 6 has code 2.
Only parents 11, 20 and 27 have a double gap of this code. The two
parity tests are necessary for encoding, including by a complement.
The recovery argument adapts the one-erasure construction of cyrofan
in Conjectures.TriangleLogSaving.Jr11 to this different incidence table.
-/

namespace KC2Frame
open Finset
open Puncture (I)

lemma four_parents : ∀ W ∈ P.powersetCard 4,
    ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (sets i) (sets j) := by
  rw [sets_eq]
  intro W hW
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hW
  by_contra! h
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ :=
    three_lt_card_iff.mp (show 3 < W.card by omega)
  have hi {i : ℕ} (m : i ∈ W) : i < 28 := mem_range.mp (sub m)
  have edge {i j : ℕ} (u : i ∈ W) (v : j ∈ W) (ne : i ≠ j) : joined i j :=
    ⟨ne,touched (mem_range.mpr ((hi u).trans (by decide)))
      (mem_range.mpr ((hi v).trans (by decide))) (h i u j v ne)⟩
  exact noFour ⟨a,hi ha⟩ ⟨b,hi hb⟩ (edge ha hb ab)
    ⟨c,hi hc⟩ (edge ha hc ac) (edge hb hc bc)
    ⟨d,hi hd⟩ (edge ha hd ad) (edge hb hd bd) (edge hc hd cd)

lemma survives : ∀ e ∈ I.image sets, ∀ w v : ℕ → ℝ,
    JR11Code.good D w → JR11Code.good D v →
    (∀ U ∈ (I.image sets).erase e, JR11Code.reading U w = JR11Code.reading U v) →
    ∀ x ∈ D, w x = v x := by
  rw [sets_eq]
  intro e he w v hw hv hs x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp he
  have eq (i) (hi : i ∈ I) (hne : i ≠ j) :
      score w i ^ 2 = score v i ^ 2 := by
    rw [← readout,← readout]
    exact hs (R i) (mem_erase.mpr
      ⟨fun e => hne (distinct hi hj e),mem_image_of_mem R hi⟩)
  have hm := make_scene hw.1 hv.1 hw.2 eq
  exact sub_eq_zero.mp (recover (fun {a} ha => rootPass (i:=a) ha) hj hm x hx)

end KC2Frame

open KC2Frame Finset in
theorem Conjectures.Cuts.Refuteeac316fa0ce8c80cd5022dfd : ¬ (open scoped Classical in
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
∀ x ∈ D, ¬ enc {x} →
  (P.filter fun p => (gap p).card = 2 ∧ ∀ y ∈ gap p, x = y ∨ enc {x,y}).card = 4) := by
  classical
  intro h
  specialize h sets label
  simp only [ite_not] at h
  have eq := h ⟨fun i _ => in_D i,KC2Frame.count,cover3,four_parents,bounds,doubles,
    child,disjoint_children,hole_pairs,coded_sets,survives⟩ 6
    (by decide : 6 ∈ range 171) six_not
  have bad : 4 ≤ 3 := by
    rw [← eq]
    apply at_most_three
    intro p hp
    exact mem_filter.mp hp
  omega
