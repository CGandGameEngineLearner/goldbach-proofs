import Mathlib
import Conjectures.TriangleLogSaving.Ok01.Conversion
import Conjectures.TriangleLogSaving.Ol04.LawCore

namespace OR03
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
  | 0 => {46, 131}
  | 1 => {91, 139, 158}
  | 2 => {148, 153}
  | 3 => {158, 160}
  | 4 => {164, 165}
  | 5 => {55, 78}
  | 6 => {0, 12, 15, 19, 21, 49, 51, 98, 107, 118}
  | 7 => {12, 80, 83}
  | 8 => {80, 86, 90}
  | 9 => {1, 14, 25, 29, 53, 70, 90, 104}
  | 10 => {110, 126}
  | 11 => {6, 14, 30, 63, 103, 110, 126}
  | 12 => {0, 30, 63, 135, 141}
  | _ => ∅

end OR03
