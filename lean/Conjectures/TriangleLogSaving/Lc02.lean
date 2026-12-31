import Conjectures.TriangleLogSaving.Lc02.Lower
import Conjectures.TriangleLogSaving.Lc02.Clear

theorem Conjectures.TriangleLogSaving.Lc02 : (open scoped Classical in
let N : ℕ := 82990547640
let k : ℕ := 3^20
let col := fun j : ℕ => (Finset.range 3).image (fun i => N/4 + 1 + 2*(j+k*i))
let A := (Finset.range k).filter fun j => ∀ x ∈ col j,
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
let rows := fun S : Finset ℕ => S.biUnion col
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 9218586,
  ((rows S).filter fun x => d ∣ x).card = ((rows T).filter fun x => d ∣ x).card
let G := fun S : Finset ℕ => ((rows S).filter Nat.Prime).card
let H := fun S : Finset ℕ => ((rows S).filter fun x => x.minFac^5 ≤ N^2).card
let M := fun S : Finset ℕ => 30*(H S : ℤ) + 10*(G S : ℤ) - 27*(S.card : ℤ)
let valid := fun (r : ℕ) (S T : Fin r → Finset ℕ) =>
  (∀ i, S i ⊆ A ∧ T i ⊆ A ∧ same (S i) (T i) ∧
    (S i).card = 420 ∧ H (S i) = 101 ∧ H (T i) = 101 ∧
    M (S i) = 0 ∧ M (T i) = -10) ∧
  (∀ i j, i ≠ j → Disjoint (S i ∪ T i) (S j ∪ T j))
(∃ S T, valid 12 S T) ∧ ∀ (r : ℕ) (S T : Fin r → Finset ℕ), valid r S T → r ≤ 12) := by
  exact ⟨LC02.lower, LC02.solveUpper LC02.clearFull⟩
