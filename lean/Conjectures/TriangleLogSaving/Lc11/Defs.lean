import Mathlib

open Finset
namespace LCbl
abbrev F := Finset ℕ
def base (D : ℕ) : F := Icc 2 D
def model (h : ℕ) : Finset F := insert ∅ ((base (h+1)).image fun i => {i})
def Good (D : ℕ) (f : F → ℝ) := f ∅ = 0 ∧ ∀ T ⊆ base D, f T = 0 ∨ f T = 1
def Sparse (D : ℕ) (f : F → ℝ) (s : ℕ) := ∃ (A : Finset F) (a : F → ℝ), A.card ≤ s ∧
  ∀ T ⊆ base D, f T = ∑ U ∈ A, if U ⊆ T then a U else 0
def Fits (D : ℕ) (B : Finset F) (s : ℕ) :=
  ∃ f : F → ℝ, Good D f ∧ Sparse D (fun T => 1-f T) (1+s) ∧
  ∀ T ∈ B, T ≠ ∅ → f T = 1
def Raw (D : ℕ) (B : Finset F) (s : ℕ) :=
  let cube := (Finset.Icc 2 D).powerset
  ∃ a : Finset ℕ → ℝ,
    let f := fun T : Finset ℕ => ∑ U ∈ T.powerset, a U
    (∀ T ∈ cube, f T = 0 ∨ f T = 1) ∧
    (∀ T ∈ B, f T = if T = ∅ then 0 else 1) ∧
    (cube.filter fun U => U ≠ ∅ ∧ a U ≠ 0).card ≤ s
def Subst (D H : ℕ) (φ : F → F) := φ ∅ = ∅ ∧ (∀ T ⊆ base D, φ T ⊆ base H) ∧
  ∀ X Y : F, φ (X ∩ Y) = φ X ∩ φ Y
end LCbl
