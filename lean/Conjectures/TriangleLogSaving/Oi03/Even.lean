import Mathlib
import Conjectures.TriangleLogSaving.Oi03.Data

namespace Orchard
open Finset
namespace Parity

def mark (U : Finset ℕ) (x : ℕ) : ℕ := if x ∈ U then 1 else 0

theorem mark_eq {U : Finset ℕ} {ps : List (ℕ × ℕ)} (p : coupled ps U) (x y : ℕ)
    (h : (x,y) ∈ ps) : mark U x = mark U y := by
  have hp : x ∈ U ↔ y ∈ U := p (x,y) h
  simp only [mark,hp]

theorem parity {U R S : Finset ℕ} (s : U ⊆ R) (e : R ∩ W = S) (ok : pass3 U) :
    Even (∑ x ∈ S, mark U x) := by
  have he : S.filter (· ∈ U) = U ∩ W := by
    ext x
    rw [← e,mem_filter,mem_inter,mem_inter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨s h.1,h.2⟩,h.1⟩⟩
  have hp := ok.1
  rw [← he,card_filter] at hp
  exact hp

def form (a b c d : Bool) : Finset ℕ :=
  {164,165} ∪ (if a then {133,167} else ∅) ∪ (if b then {110,163} else ∅) ∪
  (if c then {120,151} else ∅) ∪ (if d then {85,138} else ∅)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
theorem shape : ∀ a b c d : Bool, form a b c d = cells (rowCode 13) ∨ form a b c d ∈ core := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
theorem facets :
    cells (rowCode 6) ∩ W = {99,109,150,164} ∧
    cells (rowCode 13) ∩ W = {85,110,138,163,164,165} ∧
    cells (rowCode 19) ∩ W = {1,11,20,28,30,43,44,57,58,79,105,113,121,164} ∧
    cells (rowCode 13) = {85,110,120,133,138,151,163,164,165,167} := by decide +kernel

theorem from13 {U : Finset ℕ} (h : U ⊆ cells (rowCode 13)) (ha : 164 ∈ U)
    (hb : 165 ∈ U) (p : coupled pairs13 U) :
    U = cells (rowCode 13) ∨ U ∈ core := by
  have a : 133 ∈ U ↔ 167 ∈ U := p (133,167) (by decide)
  have b : 110 ∈ U ↔ 163 ∈ U := p (110,163) (by decide)
  have c : 120 ∈ U ↔ 151 ∈ U := p (120,151) (by decide)
  have d : 85 ∈ U ↔ 138 ∈ U := p (85,138) (by decide)
  have e : U = form (decide (133 ∈ U)) (decide (110 ∈ U)) (decide (120 ∈ U)) (decide (85 ∈ U)) := by
    ext x
    have hx : x ∈ U → x ∈ cells (rowCode 13) := fun j => h j
    rw [facets.2.2.2] at hx
    have cond (P : Bool) (S : Finset ℕ) : x ∈ (if P then S else ∅) ↔ P = true ∧ x ∈ S := by
      cases P <;> simp
    simp only [form,mem_union,mem_insert,mem_singleton,cond] at hx ⊢
    simp only [decide_eq_true_eq]
    grind (splits := 24)
  rw [e]
  apply shape

end Parity
open Parity

theorem parity6 (rows : ∀ i ∈ I, r i = cells (rowCode i)) {U : Finset ℕ}
    (hu : U ∈ pool) (sub : U ⊆ r 6) (ha : 164 ∈ U) (ok : pass3 U)
    (p : coupled pairs6 U) : U ∈ core := by
  clear hu
  rw [rows 6 (by decide)] at sub
  obtain ⟨n,hn⟩ := parity sub facets.1 ok
  simp [sum_insert] at hn
  have a : mark U 164 = 1 := by simp [mark,ha]
  have b : mark U 99 = 0 := by simp [mark,ok.2.1.mp ha]
  have c := mark_eq p 109 150 (by decide)
  omega

theorem parity19 (rows : ∀ i ∈ I, r i = cells (rowCode i)) {U : Finset ℕ}
    (hu : U ∈ pool) (sub : U ⊆ r 19) (ha : 164 ∈ U) (ok : pass3 U)
    (p : coupled pairs19 U) : U ∈ core := by
  clear hu
  rw [rows 19 (by decide)] at sub
  obtain ⟨n,hn⟩ := parity sub facets.2.2.1 ok
  simp [sum_insert] at hn
  have a : mark U 164 = 1 := by simp [mark,ha]
  have b : mark U 121 = 0 := by simp [mark,ok.2.2.mp ha]
  have c := mark_eq p 1 28 (by decide)
  have d := mark_eq p 44 79 (by decide)
  have e := mark_eq p 30 43 (by decide)
  have f := mark_eq p 20 105 (by decide)
  have g := mark_eq p 11 57 (by decide)
  have j := mark_eq p 58 113 (by decide)
  omega

theorem parity13 (rows : ∀ i ∈ I, r i = cells (rowCode i)) {U : Finset ℕ}
    (hu : U ∈ pool) (sub : U ⊆ r 13) (ha : 164 ∈ U) (ok : pass3 U)
    (p : coupled pairs13 U) : U ∈ core := by
  classical
  have h13 := rows 13 (by decide)
  rw [h13] at sub
  obtain ⟨n,hn⟩ := parity sub facets.2.1 ok
  simp [sum_insert] at hn
  have a : mark U 164 = 1 := by simp [mark,ha]
  have b := mark_eq p 110 163 (by decide)
  have c := mark_eq p 85 138 (by decide)
  have hb : 165 ∈ U := by
    by_contra ht
    have h' : mark U 165 = 0 := by simp [mark,ht]
    omega
  apply (from13 sub ha hb p).resolve_left
  intro h
  have un := (mem_filter.mp hu).2.2.2.1
  exact un (mem_image.mpr ⟨13,by decide,h13.trans h.symm⟩)
end Orchard
