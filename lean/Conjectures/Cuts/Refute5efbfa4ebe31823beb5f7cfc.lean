import Mathlib
import Conjectures.Bsd.ClosureExportRcSqVfMega

namespace BsdCockpitCounterexample
open Conjectures.Bsd.RcSqVfMega.Pas

def add (x y : ℕ) : ℕ := if x = 0 then y else Equiv.swap 0 x (Equiv.swap x ((x+1)/2) y)

theorem add_zero (x : ℕ) : add x 0 = x := by
  by_cases hx : x=0
  · simp [add,hx]
  · have h1 : 0≠x := Ne.symm hx
    have h2 : 0≠(x+1)/2 := by omega
    simp [add,hx,Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem zero_add (x : ℕ) : add 0 x=x := by simp [add]

theorem add_cancel {x y z : ℕ} (h : add x y=add x z) : y=z := by
  by_cases hx : x=0
  · simpa [add,hx] using h
  · simp only [add,hx,ite_false] at h
    exact (Equiv.swap x ((x+1)/2)).injective ((Equiv.swap 0 x).injective h)

theorem negA (x : ℕ) : add (2*x) x=0 := by
  by_cases h : x=0
  · simp [h,add]
  · have h1 : 2*x≠0 := by omega
    have h2 : (2*x+1)/2=x := by omega
    simp [add,h1,h2]

theorem negB (x : ℕ) : add (2*x-1) x=0 := by
  by_cases h : x=0
  · simp [h,add]
  · have h1 : 2*x-1≠0 := by omega
    have h2 : (2*x-1+1)/2=x := by omega
    simp [add,h1,h2]

def L : LocalRing where
  Mat := ℕ
  zero := 0
  one := 1
  add := add
  neg := fun x=>2*x
  mul := (·*·)
  Ok := fun _=>True
  ok_zero := trivial
  ok_one := trivial
  ok_add := fun _ _=>trivial
  ok_neg := fun _=>trivial
  sum_zero := add_zero
  zero_add := zero_add
  neg_add := negA
  sum_cancel := add_cancel

def E : EndRing where
  EndT := ℕ
  zero := 0
  one := 1
  add := add
  neg := fun x=>2*x-1
  mul := (·*·)
  sum_zero := add_zero
  zero_add := zero_add
  neg_add := negB
  sum_cancel := add_cancel
  mul_assoc := Nat.mul_assoc
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one

def K : DeckHom L E where
  spin := id
  spin_one := rfl
  spin_add := fun _ _=>rfl
  spin_mul := fun _ _=>rfl
end BsdCockpitCounterexample

theorem Conjectures.Cuts.Refute5efbfa4ebe31823beb5f7cfc : ¬ (∀ [Conjectures.Bsd.RcSqVfMega.Pas.BoardAPI], Conjectures.Bsd.RcSqVfMega.Pas.DeckUnitMulTheory ∧ Conjectures.Bsd.RcSqVfMega.Pas.BoardDustPassTheory ∧ Conjectures.Bsd.RcSqVfMega.Pas.PackSwitchTheory) := by
  intro H
  have D := (@H ⟨True.intro⟩).1 BsdCockpitCounterexample.K
  have C := D.2.1 (A:=(show BsdCockpitCounterexample.L.Mat from (1:ℕ))) True.intro
  change 2=1 at C
  omega
