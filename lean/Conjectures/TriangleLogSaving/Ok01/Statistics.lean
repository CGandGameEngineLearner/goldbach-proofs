import Mathlib
import Conjectures.TriangleLogSaving.Ok01.Tables

namespace K
open Finset

def keyEach (i : ℕ) : ℕ := 2 ^ (176 - i)
def keyQuad (q : List ℕ) := (q.map keyEach).sum

theorem dataK (t : Bool) : ∀ q ∈ pack t, q.Nodup ∧
    (q.filter fun i => decide (i ∈ G)).length = 1 := by
  cases t <;> decide +kernel

theorem uniqPack (t : Bool) : ((pack t).map List.toFinset).Nodup := by
  have s : List.IsChain (· > ·) ((pack t).map keyQuad) := by
    cases t <;> decide +kernel
  apply List.Nodup.of_map (fun q : Finset ℕ => q.sum keyEach)
  rw [List.map_map]
  have e : (pack t).map ((fun q : Finset ℕ => q.sum keyEach) ∘ List.toFinset) =
      (pack t).map keyQuad := by
    apply List.map_congr_left
    intro q hq
    exact List.sum_toFinset keyEach (dataK t q hq).1
  rw [e]
  exact s.pairwise.nodup

theorem deckCard (t : Bool) : (deck t).card = (if t then 900 else 869) := by
  rw [deck, List.toFinset_card_of_nodup (uniqPack t), List.length_map]
  cases t <;> decide +kernel

theorem deckG (t : Bool) : ∀ q ∈ deck t, (q ∩ G).card = 1 := by
  intro u hu
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  have e : q.toFinset ∩ G = (q.filter fun i => decide (i ∈ G)).toFinset := by
    ext i
    simp
  rw [e, List.toFinset_card_of_nodup ((dataK t q hq).1.filter _)]
  exact (dataK t q hq).2

theorem statCard (t : Bool) (p : Finset ℕ → Prop) [DecidablePred p]
    (v : List ℕ → Bool) (hv : ∀ q, v q = true ↔ p q.toFinset) :
    ((deck t).filter p).card = ((pack t).filter v).length := by
  rw [deck, List.filter_toFinset, List.toFinset_card_of_nodup ((uniqPack t).filter _),
    List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro q _
  apply Bool.eq_iff_iff.mpr
  simp [hv]

def commBits (t : Bool) (q : List ℕ) : ℕ :=
  q.foldr (fun i a => code t i &&& a) (2^171 - 1)

theorem commBitsGet (t : Bool) (q : List ℕ) (x : ℕ) :
    (commBits t q).testBit x = true ↔ x ∈ D ∧ ∀ i ∈ q, x ∈ R t i := by
  induction q with
  | nil =>
    rw [commBits, List.foldr_nil, Nat.testBit_two_pow_sub_one]
    simp [D]
  | cons i is ih =>
    change ((code t i &&& commBits t is).testBit x = true ↔ _)
    rw [Nat.testBit_and, Bool.and_eq_true, ih]
    simp [R]
    tauto

def commP (t : Bool) (q : List ℕ) := commBits t q != 0

theorem commP_ok (t : Bool) (q : List ℕ) :
    commP t q = true ↔ ∃ x ∈ D, ∀ i ∈ q.toFinset, x ∈ R t i := by
  simp only [commP, bne_iff_ne, List.mem_toFinset]
  constructor
  · intro h
    by_contra hw
    apply h
    apply Nat.eq_of_testBit_eq
    intro x
    have z : (commBits t q).testBit x ≠ true :=
      fun hz => hw ⟨x,(commBitsGet t q x).mp hz⟩
    simpa using z
  · rintro ⟨x,hx,hq⟩ h
    have e := (commBitsGet t q x).mpr ⟨hx,hq⟩
    simp [h] at e

theorem commCount (t : Bool) :
    ((deck t).filter fun q => ∃ x ∈ D, ∀ i ∈ q, x ∈ R t i).card = 220 := by
  rw [statCard t _ (commP t) (commP_ok t)]
  cases t <;> decide +kernel

def cutP (q : List ℕ) : Bool := !(q.contains 121 || q.contains 173)

theorem cutP_ok (q : List ℕ) : cutP q = true ↔ Disjoint q.toFinset ({121,173} : Finset ℕ) := by
  simp [cutP, Finset.disjoint_left]
  grind

theorem cutCount (t : Bool) :
    ((deck t).filter fun q => Disjoint q ({121,173} : Finset ℕ)).card =
    (if t then 468 else 457) := by
  rw [statCard t _ cutP cutP_ok]
  cases t <;> decide +kernel

theorem stats (t : Bool)
    (h : ∀ E ∈ N.powersetCard 2,
      ((deck t).filter fun q => Disjoint q E).card ≤ (if t then 468 else 457) →
      E = {121,173}) :
    profile t (if t then 900 else 869) (if t then 468 else 457) :=
  ⟨deckCard t,deckG t,commCount t,cutCount t,h⟩
end K
