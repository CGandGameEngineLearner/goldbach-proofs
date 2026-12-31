import Conjectures.TriangleLogSaving.Dn04.Final

theorem Conjectures.TriangleLogSaving.Dn04 : (open scoped Classical in
let N : ℕ := 82990547640
let k : ℕ := 3^20
let col := fun j : ℕ => (Finset.range 3).image (fun i => N/4 + 1 + 2*(j+k*i))
let A := (Finset.range k).filter fun j => ∀ x ∈ col j,
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
let rows := fun S : Finset ℕ => S.biUnion col
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 9218586,
  ((rows S).filter fun x => d ∣ x).card = ((rows T).filter fun x => d ∣ x).card
let G := fun S : Finset ℕ => ((rows S).filter Nat.Prime).card
let C := fun (S : Finset ℕ) (h : ℕ) => (S.filter fun j => (j+h) % k ∈ S).card
∀ S T : Finset ℕ, S ⊆ A → T ⊆ A → same S T →
(∀ h ∈ Finset.range k, C S h = C T h) → Nat.dist (G S) (G T) ≤ 7) := by
  exact JD4.conclusion
