import Mathlib
import Conjectures.TriangleLogSaving.Ok01.Conversion
import Conjectures.TriangleLogSaving.Ol04.LawCore

namespace OR01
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
  | 0 => {91, 100, 139, 148, 158}
  | 1 => {12, 80, 83, 86, 90, 119, 132, 142}
  | 2 => {0, 17, 30, 63, 135, 141}
  | 3 => {124, 126, 169}
  | 4 => {46, 121, 131, 164}
  | 5 => {2, 3, 10, 19, 21, 22, 25, 33, 34, 35, 36, 40, 48, 53, 55, 59, 63, 65, 67, 69, 75, 76, 78, 85, 89, 94, 97, 99, 101, 109, 110, 120, 123, 124, 125, 127, 133, 134, 135, 136, 140, 148, 149, 154, 158, 160, 165}
  | 6 => {28, 74, 76, 80, 92, 97, 99, 105, 109, 111, 113, 118, 119, 125, 128, 129, 134, 139, 142, 148, 150, 152, 153, 157, 159, 160, 161, 162, 164, 166, 167, 169, 170}
  | 7 => {91, 139, 158}
  | 8 => {1, 3, 5, 10, 11, 14, 15, 18, 19, 20, 21, 22, 23, 28, 30, 33, 34, 35, 36, 41, 43, 44, 46, 57, 58, 63, 67, 74, 75, 76, 78, 79, 85, 89, 94, 95, 97, 99, 101, 105, 109, 110, 113, 118, 120, 121, 123, 125, 131, 133, 158, 160, 164}
  | 9 => {164, 165}
  | 10 => {10, 13, 15, 23, 25, 28, 33, 34, 36, 37, 44, 45, 47, 48, 51, 53, 55, 57, 60, 66, 69, 71, 78, 80, 83, 84, 92, 100, 105, 108, 111, 113, 114, 119, 128, 130, 134, 139, 152, 159, 160, 161, 165, 166, 167, 169}
  | _ => ∅

end OR01
