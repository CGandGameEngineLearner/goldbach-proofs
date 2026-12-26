import Mathlib
import Conjectures.Cuts.Refutea150738d8e32fca60c92b58a.Base

/- The frozen parent incidence and its verification come from dududuguo's
   KT05, Base of Conjectures.Cuts.Refutea150738d8e32fca60c92b58a. -/
namespace OA09Fix
open Finset
abbrev D := KAO.D
abbrev I := KAO.I
abbrev P := range 28
abbrev K := Ico 28 179
def mov (p : ℕ) := K.filter fun i => KAO.owner i = p ∧ 2 < (KAO.r i).card
def share (r : ℕ → Finset ℕ) (p x y : ℕ) : Prop := ∃ i ∈ mov p, x ∈ r i ∧ y ∈ r i
abbrev sep (U : Finset ℕ) (x y : ℕ) := x ∈ U ↔ y ∉ U
structure Laws (r : ℕ → Finset ℕ) : Prop where
  fixed : ∀ i ∈ I, i ∈ P ∨ (KAO.r i).card = 2 → r i = KAO.r i
  unions : ∀ p ∈ P, (mov p).biUnion r = (mov p).biUnion KAO.r
  siblings : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → KAO.owner i = KAO.owner j → Disjoint (r i) (r j)
  sizes : ∀ i ∈ K, (r i).card = (KAO.r i).card
  triple : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ ((I.image r).filter fun U => sep U x y ∧ sep U x z).card
  quad : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, ∀ w ∈ D,
    x ≠ y → x ≠ z → y ≠ z → w ≠ x → w ≠ y → w ≠ z →
    2 ≤ ((I.image r).filter fun U => sep U x y ∧ ¬ sep U z w).card


end OA09Fix
