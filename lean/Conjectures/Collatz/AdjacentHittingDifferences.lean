import Mathlib
import Conjectures.Collatz.AdjacentHittingDifferences.Total

theorem Conjectures.Collatz.AdjacentHittingDifferences : (by
  exact let C := fun x : Nat => if x % 2 = 0 then x / 2 else 3*x+1; let R := fun k x : Nat => Nat.rec x (fun _ y => C y) k; let H := fun n t : Nat => R t n = 1 ∧ ∀ j : Nat, j < t → R j n ≠ 1; ∀ n a b : Nat, 0 < n → H n a → H (n+1) b → (((b = a+1) ↔ n=1) ∧ ((b = a+6) ↔ n=2) ∧ ((b = a+16) ↔ n=8) ∧ ((b = a+3) ↔ (n=4 ∨ n=5)))) := by
  exact FirstStops.High.proved
