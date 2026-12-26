import Mathlib
import Conjectures.TriangleLogSaving.Ok01.Conversion
import Conjectures.TriangleLogSaving.Ol04.LawCore

namespace OT02
open Finset
open scoped Classical
abbrev D := K.D
def I := Finset.range 175
abbrev r := K.given
abbrev L := K.L
def B := (I \ L).image r
abbrev lin := K.lin
noncomputable section
def laws := D.powerset.filter fun W => Even W.card ∧ ∀ U ∈ B, Even (U ∩ W).card
def ok := fun U : Finset ℕ => ∀ W ∈ laws, Even (U ∩ W).card
def small := fun C : Finset ℕ => C ⊆ D ∧ C ∉ B ∧ C.card ≤ 85
def basic := fun H : Finset (Finset ℕ) => ∀ C ∈ H, small C
def valid := fun H : Finset (Finset ℕ) => ∀ C ∈ H, small C ∧ ok C
def quads := fun M : Finset (Finset ℕ) => (M.powersetCard 4).filter fun F =>
  ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧ ∀ C ∈ F, lin C m = 0
def free := fun M : Finset (Finset ℕ) => quads M = ∅
abbrev Trial := ℕ × ℕ × ℕ × ℕ
def tests := (D ×ˢ D ×ˢ D ×ˢ D).filter fun t =>
  let (x,y,z,u) := t
  (x = z ∧ y < u ∧ x ≠ y ∧ x ≠ u) ∨ (x < y ∧ z < u ∧ ({x,y,z,u} : Finset ℕ).card = 4)
def hit := fun (C : Finset ℕ) (t : ℕ × ℕ × ℕ × ℕ) =>
  let (x,y,z,u) := t
  (x ∈ C ↔ y ∉ C) ∧ (if x = z then (x ∈ C ↔ u ∉ C) else (z ∈ C ↔ u ∈ C))
def count := fun (M : Finset (Finset ℕ)) (t : ℕ × ℕ × ℕ × ℕ) => (M.filter fun C => hit C t).card
def three := fun M => ∀ t ∈ tests, t.1 = t.2.2.1 → 2 ≤ count M t
def four := fun M => ∀ t ∈ tests, t.1 ≠ t.2.2.1 → 2 ≤ count M t
def sep := fun M => three M ∧ four M
def both := fun H : Finset (Finset ℕ) => free (B ∪ H) ∧ sep (B ∪ H)
def full := fun M : Finset (Finset ℕ) =>
  ∀ d : ℕ → ℝ, (∀ C ∈ M, lin C d = 0) → ∀ x ∈ D, d x = 0
def cand : ℕ → Finset ℕ
  | 0 => {12,142}
  | 1 => {80,86,90}
  | 2 => {83,119,132}
  | 3 => {0,17,30,63,135,141}
  | 4 => {124,126,169}
  | 5 => {46,121,131,164}
  | 6 => {55,134,148}
  | 7 => {83,91,135,139,158}
  | 8 => {0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170}
  | 9 => {164,165}
  | 10 => {21,34,35,63,67,76,78,85,89,99,158,160}
  | 11 => {37,43}
  | _ => ∅
def budgets : Finset ℕ := {11,12}
def ix (n : ℕ) := range n
def H (n : ℕ) := (ix n).image cand

def sharp := fun (p : Finset (Finset ℕ) → Prop) (n : ℕ) =>
  (∃ X, p X ∧ X.card = n) ∧ ∀ X, p X → n ≤ X.card
def eleven := fun X : Finset (Finset ℕ) => X.card = 11 ∧ valid X ∧ both X ∧ ∀ C ∈ X, full ((B ∪ X).erase C)


def E := D.powerset.filter fun C => small C ∧ ok C ∧ free (insert C B)

end

/- Encode cuts by finite bitwise union, as in JE06, E6.bits_test
   (NanachiKyubey, Apache-2.0, commit 53149b2c2). -/
section
local instance : Std.Commutative (α := ℕ) (· ||| ·) := ⟨Nat.or_comm⟩
local instance : Std.Associative (α := ℕ) (· ||| ·) := ⟨Nat.or_assoc⟩

def mark (C : Finset ℕ) : ℕ := C.fold (· ||| ·) (0 : ℕ) (fun i => (2 : ℕ)^i)

lemma mem_mark (C : Finset ℕ) (x : ℕ) : (mark C).testBit x = true ↔ x ∈ C := by
  induction C using Finset.induction_on with
  | empty => simp [mark]
  | @insert a s h ih =>
    rw [mark, fold_insert h, Nat.testBit_or, Bool.or_eq_true, mem_insert]
    exact or_congr (by simp [Nat.testBit_two_pow,eq_comm]) ih

end

def respects (C : Finset ℕ) (a b : ℕ) : Prop :=
  a &&& mark C = a ∧ b &&& mark C = 0

end OT02
