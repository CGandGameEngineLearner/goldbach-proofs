
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.SatakeIC.RankThree
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Notation


/-! Boolean squares and cubes, and the permutation rank test for S₃. -/
noncomputable section
namespace LFInfra.SatakeIC.Regression

open Finset Polynomial IncidenceAlgebra

abbrev B₂ := Fin 2 × Fin 2
abbrev B₃ := Fin 2 × Fin 2 × Fin 2

def boolean₂ : Grading B₂ where
  ρ x := x.1.val + x.2.val
  strict := by
    have h : ∀ x y : B₂, x ≤ y → x ≠ y → x.1.val + x.2.val < y.1.val + y.2.val := by
      decide
    exact fun x y e => h x y e.le e.ne

def boolean₃ : Grading B₃ where
  ρ x := x.1.val + x.2.1.val + x.2.2.val
  strict := by
    have h : ∀ x y : B₃, x ≤ y → x ≠ y →
        x.1.val + x.2.1.val + x.2.2.val < y.1.val + y.2.1.val + y.2.2.val := by decide
    exact fun x y e => h x y e.le e.ne

theorem square : Computation boolean₂ .boolean := by
  apply compute
  unfold Profiles
  decide

theorem cube : Computation boolean₃ .boolean := by
  apply compute
  unfold Profiles
  decide

/-- A coordinate model for the six permutations, ordered coordinatewise.
The rank-matrix comparison below certifies the order on all 36 ordered pairs. -/
def six : Finset (Fin 3 × Fin 3) := {(0,0),(1,0),(0,1),(2,1),(1,2),(2,2)}
abbrev S₃ := ↥six

def line (x : S₃) : Fin 3 → Fin 3 :=
  match x.val with
  | (0,0) => ![0,1,2]
  | (1,0) => ![1,0,2]
  | (0,1) => ![0,2,1]
  | (2,1) => ![1,2,0]
  | (1,2) => ![2,0,1]
  | _ => ![2,1,0]

def perm (x : S₃) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (line x) (Finite.injective_iff_bijective.mp (by
    have h : ∀ y : S₃, ∀ i j, line y i = line y j → i = j := by decide
    exact fun i j => h x i j))

def permutations : S₃ ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective perm ((Fintype.bijective_iff_injective_and_card _).mpr (by
    constructor
    · have h : ∀ x y : S₃, (∀ i, line x i = line y i) → x = y := by decide
      exact fun x y e => h x y fun i => DFunLike.congr_fun e i
    · rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_coe]
      decide))

def rankCount (p : Equiv.Perm (Fin 3)) (i j : Fin 3) : ℕ :=
  #{k : Fin 3 | k ≤ i ∧ p k ≤ j}

theorem bruhat_order : ∀ x y : S₃, x ≤ y ↔
    ∀ i j, rankCount (permutations y) i j ≤ rankCount (permutations x) i j := by
  decide

def inversions (p : Equiv.Perm (Fin 3)) : ℕ :=
  #{ij : Fin 3 × Fin 3 | ij.1 < ij.2 ∧ p ij.2 < p ij.1}

def bruhat : Grading S₃ where
  ρ x := inversions (permutations x)
  strict := by
    have h : ∀ x y : S₃, x ≤ y → x ≠ y →
        inversions (permutations x) < inversions (permutations y) := by decide
    exact fun x y e => h x y e.le e.ne

theorem typeA₂ : Computation bruhat .bruhat := by
  apply compute
  unfold Profiles
  decide

end LFInfra.SatakeIC.Regression
