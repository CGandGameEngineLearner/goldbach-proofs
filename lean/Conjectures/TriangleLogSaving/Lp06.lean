import Conjectures.TriangleLogSaving.Lp06.Padding
import Conjectures.TriangleLogSaving.Lp06.Cross

theorem Conjectures.TriangleLogSaving.Lp06 : (open scoped Classical in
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
let p := fun S U : Finset ℕ => (S ∩ U).card % 2
∀ U : Fin 14 → Finset ℕ,
let eq := fun S T : Finset ℕ => S ⊆ A ∧ T ⊆ A ∧ same S T ∧ ∀ i, p S (U i) = p T (U i)
(∃ S T, eq S T ∧ 0 ≤ M S ∧ M T < 0 ∧ (G S = G T+1 ∨ G S = G T+2)) ∧
  ∃ d ∈ Finset.Icc 1 2, ∀ g ∈ Finset.Icc 7000 100000, ∃ S T, eq S T ∧ G S = g+d ∧ G T = g) := by
  intro N k col A rows same G H M p U
  exact BandProof.solve U (BandProof.any_checks BandProof.First.data BandProof.Second.data
    BandProof.between U)
