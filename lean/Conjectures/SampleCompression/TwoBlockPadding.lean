import Mathlib
import Conjectures.SampleCompression.TwoBlockPadding.Scheme
import Conjectures.SampleCompression.TwoBlockPadding.Alternation
import Conjectures.SampleCompression.TwoBlockPadding.Separation

namespace PairHoles

open Finset
open scoped Classical

/-- All four minima for the union, the cost for each constituent, and
a uniform linear obstruction to near-proper fixed-length reconstruction. -/
theorem spectrum (r : ℕ) (hr : 1 ≤ r) :
    ∃ D N : ℕ, 0 < D ∧ ∀ (X : Type) [Fintype X], N ≤ Fintype.card X →
      (∀ b, VC (augmented (side (X := X) r b) (row b ∅)) r ∧
        ∀ k a, (Exact (side (X := X) r b) k a ↔ r ≤ k) ∧
               (Short (side (X := X) r b) k a ↔ r ≤ k)) ∧
      VC (family (X := X) r) (r+1) ∧ ¬ VC (family (X := X) r) r ∧
      (∀ k, (Short (family (X := X) r) k false ↔ r ≤ k) ∧
        (Short (family (X := X) r) k true ↔ max r 2 ≤ k) ∧
        (Exact (family (X := X) r) k false ↔ r+1 ≤ k) ∧
        (Exact (family (X := X) r) k true ↔ 2*r+1 ≤ k)) ∧
      ∀ k ≤ 2*r, ∀ g : Sample X → Site X → Bool, Forced r k (Fintype.card X / D) g := by
  obtain ⟨M,lows⟩ := lower r
  obtain ⟨D,N,pos,high⟩ := forced_dist r
  refine ⟨D,max (max M N) (max (r+1) 3),pos,?_⟩
  intro X _ large
  have low := lows X (by omega)
  have farAll := high X (by omega)
  refine ⟨?_,family_vc,not_vc (by omega),?_,farAll⟩
  · intro b
    refine ⟨side_augmented_vc b hr,?_⟩
    intro k a
    have take := (low k).1 b a
    have give : r ≤ k → Exact (side (X := X) r b) k a :=
      fun le => (side_exact b le).relax a
    exact ⟨⟨fun ok => take ok.short,give⟩,⟨take,fun le => (give le).short⟩⟩
  · intro k
    have need (a) (ok : Short (family (X := X) r) k a) : r ≤ k :=
      (low k).1 false false (ok.restrict (fun _ h => ⟨false,h⟩))
    refine ⟨⟨need false,fun le => (short_any hr).weaken le⟩,
      ⟨?_,fun le => (short_proper hr).weaken le⟩,
      ⟨(low k).2 false, exact_any⟩,⟨?_,exact_proper⟩⟩
    · intro ok
      have := need true ok
      by_contra! bad
      have er : r = 1 := by omega
      have ek : k = 1 := by omega
      rw [er,ek] at ok
      exact no_short_one (by omega) ok
    · intro ok
      by_contra! bad
      exact no_proper (farAll k (by omega)) ok

end PairHoles

/-- Exact and bounded labeled compression for the union of two punctured blocks. -/
theorem Conjectures.SampleCompression.TwoBlockPadding : (by
  classical
  let Row {X : Type} (b : Bool) (A : Finset X) (p : Bool × X) :=
    if p.1 = b ∧ p.2 ∉ A then true else false
  let Side (X : Type) (r : ℕ) (b : Bool) : Set (Bool × X → Bool) :=
    {h | ∃ A : Finset X, A.card ≤ r ∧ h = Row b A}
  let Aug {X : Type} (H : Set (Bool × X → Bool)) (c : Bool × X → Bool) :=
    H ∪ {c} ∪ {g | ∃ p, g = fun q => if q = p then !(c q) else c q}
  let VC {Y : Type} (H : Set (Y → Bool)) (d : ℕ) :=
    ∀ D : Finset Y, (∀ f : Y → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let Fits {Y : Type} (h : Y → Bool) (S : Finset (Y × Bool)) :=
    ∀ x a, (x,a) ∈ S → h x = a
  let Real {Y : Type} (H : Set (Y → Bool)) (S : Finset (Y × Bool)) :=
    ∃ h ∈ H, Fits h S
  let Exact {Y : Type} (H : Set (Y → Bool)) (k : ℕ) (p : Bool) :=
    ∃ g : Finset (Y × Bool) → Y → Bool, ∀ S, Real H S → k ≤ S.card →
      ∃ T ∈ S.powersetCard k, Fits (g T) S ∧ (p = true → g T ∈ H)
  let Short {Y : Type} (H : Set (Y → Bool)) (k : ℕ) (p : Bool) :=
    ∃ g : Finset (Y × Bool) → Y → Bool, ∀ S, Real H S →
      ∃ T ⊆ S, T.card ≤ k ∧ Fits (g T) S ∧ (p = true → g T ∈ H)
  exact ∀ r : ℕ, 1 ≤ r → ∃ D N : ℕ, 0 < D ∧
    ∀ (X : Type) [Fintype X], N ≤ Fintype.card X →
      let H := {h | ∃ b, h ∈ Side X r b}
      (∀ b, VC (Aug (Side X r b) (Row b ∅)) r ∧
        ∀ k a, (Exact (Side X r b) k a ↔ r ≤ k) ∧
               (Short (Side X r b) k a ↔ r ≤ k)) ∧
      VC H (r+1) ∧ ¬ VC H r ∧
      (∀ k, (Short H k false ↔ r ≤ k) ∧ (Short H k true ↔ max r 2 ≤ k) ∧
        (Exact H k false ↔ r+1 ≤ k) ∧ (Exact H k true ↔ 2*r+1 ≤ k)) ∧
      ∀ k ≤ 2*r, ∀ g : Finset ((Bool × X) × Bool) → Bool × X → Bool,
        ∃ S, Real H S ∧ (∀ p ∈ S, p.2 = false) ∧ S.card = k+1 ∧
          ∀ T ∈ S.powersetCard k, Fits (g T) S → ∀ w ∈ H,
            Fintype.card X / D < (Finset.univ.filter fun x => g T x ≠ w x).card) := by
  exact PairHoles.spectrum
