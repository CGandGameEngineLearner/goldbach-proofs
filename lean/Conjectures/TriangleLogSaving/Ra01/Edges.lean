import Conjectures.TriangleLogSaving.Ra05.Bridge

/- The upper estimates for RA05 use a graph containing the short pairs.
Here we also certify that every edge has an admissible decoding. -/

namespace RAOne

open Finset PhaseRows JR11Code JG11 Conjectures.TriangleLogSaving.Rg01Aux
  Ra05Aux Ra05Graph Ra05Data Ra05Bridge
open scoped Classical

def edgeCheck (n : ℕ) (tags masks : List ℕ) : Bool :=
  allFinAux (fun i => allFinAux (fun j =>
    if Nat.blt i j && (masks.getD i 0).testBit j then
      !notShortPairFast (tags.getD i 0) (tags.getD j 0) JG11.ker
    else true) n) n

lemma notShortPairFast_false {a b : ℕ} (h : notShortPairFast a b JG11.ker = false) :
    popcnt169 (a ^^^ b) ≤ 80 ∨ popcnt169 ((a ^^^ b) ^^^ JG11.ker) ≤ 80 := by
  obtain ⟨h1, h2⟩ := popXor2Go_eq 169 a b JG11.ker 0 0
  rw [zero_add, ← popcnt169_eq_sum_fin] at h1 h2
  have hn : ¬ (80 < (popXor2Go 169 a b JG11.ker 0 0).1 ∧
      80 < (popXor2Go 169 a b JG11.ker 0 0).2) := by
    intro ht
    have ht' : notShortPairFast a b JG11.ker = true := by
      simpa only [notShortPairFast, Bool.and_eq_true, decide_eq_true_eq] using ht
    simp [h] at ht'
  rw [h1, h2] at hn
  omega

def small (u v : ℕ) : Prop :=
  popcnt169 (JG11.tag u ^^^ JG11.tag v) ≤ 80 ∨
    popcnt169 ((JG11.tag u ^^^ JG11.tag v) ^^^ JG11.ker) ≤ 80

lemma small_of_graph {n : ℕ} {cs tags masks : List ℕ}
    (hIrr : ∀ i, gFn masks n i i = false)
    (hSym : ∀ i j, gFn masks n i j = gFn masks n j i)
    (hc : chkGTI n cs tags masks = true)
    (he : edgeCheck n tags masks = true)
    {i j : Fin n} (h : gFn masks n i j = true) :
    small (cs.getD i.1 0) (cs.getD j.1 0) := by
  simp only [chkGTI, Bool.and_eq_true, beq_iff_eq] at hc
  have hh : ∀ u v : Fin n, u.val < v.val → gFn masks n u v = true →
      small (cs.getD u.1 0) (cs.getD v.1 0) := by
    intro u v huv hG
    have ht (a : Fin n) : tags.getD a.1 0 = JG11.tag (cs.getD a.1 0) :=
      beq_iff_eq.mp (allFinAux_sound hc.1.2 a.1 a.2)
    have hcheck := allFinAux_sound (allFinAux_sound he u.1 u.2) v.1 v.2
    change (masks.getD u.1 0).testBit v.1 = true at hG
    simp only [Bool.and_eq_true, Nat.blt_eq, huv, hG, and_self, ite_true,
      Bool.not_eq_true', ht u, ht v] at hcheck
    exact notShortPairFast_false hcheck
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact hh i j hlt h
  · rw [Fin.ext heq, hIrr] at h
    contradiction
  · rw [hSym] at h
    unfold small
    rw [Nat.xor_comm (JG11.tag (cs.getD i.val 0)) (JG11.tag (cs.getD j.val 0))]
    exact hh j i hgt h

-- The tag expansion in this lemma follows Ra05Bridge.short_pair_implies_xor.
lemma short_pair_of_small {a : Lab} (ha : Enc (fn a)) {π : ℕ → ℕ}
    (hπD : ∀ x ∈ D, π x ∈ D) (hπq : ∀ x ∈ D, q (π x) = fn a x)
    (hπinj : Set.InjOn π (↑D : Set ℕ))
    {r x y : ℕ} (hr : r < 175) (hx : x < 171) (hy : y < 171) (hxy : x ≠ y)
    (hrow : row r = {x, y}) (h : small (π x) (π y)) : short a r := by
  apply (short_iff ha hπD hπq (mem_range.mpr hr)).mpr
  have hπne : π x ≠ π y := fun e => hxy (hπinj (mem_range.mpr hx) (mem_range.mpr hy) e)
  have hnotmem : π x ∉ ({π y} : Finset ℕ) := by simp [hπne]
  have hts : tagSum ({π x, π y} : Finset ℕ) = JG11.tag (π x) ^^^ JG11.tag (π y) := by
    rw [tagSum_insert hnotmem]
    change JG11.tag (π x) ^^^ tagSum (insert (π y) ∅) = _
    rw [tagSum_insert (notMem_empty _), tagSum_empty, Nat.xor_zero]
  rw [hrow, image_insert, image_singleton, hts]
  exact h

end RAOne
