import Mathlib
import Conjectures.Collatz.FourthCutLift.Product
import Conjectures.Collatz.FourthCutLift.Last
import Conjectures.Collatz.FourthCutLift.Bound

open FourthLift

theorem Conjectures.Collatz.FourthCutLift : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun t => U t x % 2 = 1)).card; let J : ℕ → ℕ → ℕ × ℕ := fun n x => (K n x, U n (x % (2 ^ n))); let q : ℕ → ℕ := fun a => 2 * 3 ^ (a - 1); ∀ n h i j y u : ℕ, 0 < i → 0 < j → 3 ^ (i + j) < y → y < 2 * 3 ^ (i + j) → y % 3 ≠ 0 → let N := ((I (n + h)).filter (fun x => U (n + h) x = y ∧ J n x = (i,u))).card; q i * 3 ^ (j - 1) * q (i + 1) * N ≤ Nat.choose (n + 3 * i) i * (Nat.choose (h + 3 * j) j + q (i + 1) * Nat.choose (h + 3 * j) (j - 1)))) := by
  classical
  dsimp only
  intro n h i j y u hi hj hy hy' _
  have ha := prefix_bound n i u hi
  have hb := suffix_bound i u h j y hj (fun a b => last_bound i u a b hi)
  have hc := product_bound n h i j y u hi hy hy'
  change q i * 3^(j-1) * q (i+1) * (source n h i y u).card ≤ _
  calc
    _ ≤ q i * 3^(j-1) * q (i+1) * ((front n i u).card * size (S i u) j h y) :=
      Nat.mul_le_mul_left _ hc
    _ = (q i * (front n i u).card) * (3^(j-1) * q (i+1) * size (S i u) j h y) := by ring
    _ ≤ _ := Nat.mul_le_mul ha hb
