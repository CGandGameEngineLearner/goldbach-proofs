import Mathlib
import Conjectures.TriangleLogSaving.Ok01.Conversion
import Conjectures.TriangleLogSaving.Ol04.LawCore

namespace OS02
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

def cand (i : ℕ) : Finset ℕ :=
  match i with
  | 0 => {158,160}
  | 1 => {164,165}
  | 2 => {55,134,148}
  | 3 => {91,139,158}
  | 4 => {124,126,169}
  | 5 => {46,121,131,164}
  | 6 => {0,17,30,63,135,141}
  | 7 => {12,80,83,86,90,119,132,142}
  | 8 => {10,13,15,23,25,28,33,34,36,37,44,45,47,48,51,53,55,57,60,66,69,71,78,80,83,84,92,100,105,108,111,113,114,119,128,130,134,139,152,159,160,161,165,166,167,169}
  | 9 => {12,83,86,90}
  | 10 => {126,169}
  | 11 => {55,148}
  | 12 => {46,164}
  | 13 => {91,158}
  | 14 => {12,80,83,86,90,119}
  | _ => ∅

def budgets : Finset ℕ := {6,7,8,9}

def ix (n : ℕ) : Finset ℕ :=
  match n with
  | 6 => {6,14,12,11,13,10}
  | 7 => {6,8,14,12,2,13,4}
  | 8 => {6,8,14,5,2,13,4,1}
  | 9 => {6,8,14,5,2,3,4,0,1}
  | _ => ∅

def H (n : ℕ) := (ix n).image cand

end OS02
