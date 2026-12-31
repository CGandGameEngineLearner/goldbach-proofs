import Mathlib
import Conjectures.TriangleLogSaving.Lc12.Pos
import Conjectures.TriangleLogSaving.Lc12.Neg

theorem Conjectures.TriangleLogSaving.Lc12 : (open scoped Classical in
let V := fun (D x : ℕ) => (Finset.Icc 2 D).filter fun p => p.Prime ∧ p ∣ x
let obs := fun (D : ℕ) (R : Finset ℕ) => R.biUnion fun x => R.image fun y => V D x ∩ V D y
let R := fun N : ℕ => (Finset.Icc 1 N).filter fun x =>
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
let D := fun N : ℕ => (N/2).sqrt
let B := fun N : ℕ => obs (D N) (R N)
let two := fun N : ℕ =>
  ∃ U W : Finset ℕ, U ⊆ Finset.Icc 2 (D N) ∧ W ⊆ Finset.Icc 2 (D N) ∧
    ∀ T ∈ B N, T ≠ ∅ → (T ∩ U).card = 1 ∨ (T ∩ W).card = 1
(∀ N : ℕ, 16 ≤ N → Even N → N % 3 = 1 → two N) ∧ ¬ two 123734) := by
  exact ⟨LC12.pos, LC12.neg⟩

