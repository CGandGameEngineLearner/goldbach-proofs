import Conjectures.TriangleLogSaving.Hj05.Core
import Conjectures.TriangleLogSaving.Hj05.Positive

theorem Conjectures.TriangleLogSaving.Hj05 : (open scoped Classical in
let bit := fun (q l : ℕ) =>
  if ∃ x : ℕ, x < q ∧ (x*x) % q = l % q then (0 : ℕ) else 1
let E := (Finset.Ico 1048576 2097152).filter fun n => Even n ∧ ¬ 3 ∣ n
let ps := fun (n : ℕ) => (Finset.Icc 5 524288).filter fun p =>
  Nat.Prime p ∧ Nat.Prime (n-p)
let lab := fun (p : ℕ) => p/2 % 4096
let test := fun (n p : ℕ) (U : Finset ℕ) =>
  Even (∑ i ∈ U, bit (n-p) (Nat.nth Nat.Prime i))
let tile := fun (A B : Finset ℕ) =>
  A.card = 64 ∧ B.card = 64 ∧
  ∀ r ∈ Finset.range 4096, ((A ×ˢ B).filter fun z => (z.1+z.2) % 4096 = r).card = 1
let short := fun n (r : ℕ) =>
  ∃ U ∈ (Finset.range 127).powerset, U.Nonempty ∧ U.card ≤ r ∧
    ∃ A B : Finset ℕ, tile A B ∧
      ∀ x ∈ A ∪ B, ∃ p ∈ ps n, lab p = x ∧ test n p U
(∀ n ∈ E, short n 3) ∧ ¬ short 1534634 2) := by
  refine H5.solve H5.fastCol (by rfl) ?_ ?_ ?_
  · intro i hi k hk hq
    obtain ⟨h, hp, hb⟩ := H5.primeAt_spec i hi
    rw [H5.fastCol_ok i hi, ← h]
    exact H5.column_spec _ hp hb k hk hq
  · rw [← H5.dataP_ok, ← H5.dataQ_ok]
    exact H5.positive
  · rw [← H5.dataP_ok, ← H5.dataQ_ok]
    exact H5.negative
