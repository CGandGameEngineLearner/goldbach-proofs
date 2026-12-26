import Mathlib
import Conjectures.TriangleLogSaving.Ok01.Conversion
import Conjectures.TriangleLogSaving.Ol04.LawCore

namespace OU02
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
def full := fun M : Finset (Finset ℕ) =>
  ∀ d : ℕ → ℝ, (∀ C ∈ M, lin C d = 0) → ∀ x ∈ D, d x = 0
def double := fun M : Finset (Finset ℕ) => ∀ F ∈ M.powersetCard 2, full (M \ F)
def H₀ : Finset (Finset ℕ) := {{12,142},{80,86,90},{83,119,132},{0,17,30,63,135,141},{124,126,169},{46,121,131,164},{55,134,148},{83,91,135,139,158},{0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170},{164,165},{21,34,35,63,67,76,78,85,89,99,158,160},{37,43}}
def M₀ := B ∪ H₀
def fixes := D.powerset.filter fun C => small C ∧ ok C ∧ C ∉ M₀ ∧ free (insert C M₀) ∧ double (insert C M₀)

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

end OU02
