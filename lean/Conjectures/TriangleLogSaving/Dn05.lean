import Conjectures.TriangleLogSaving.Dn05.Cert
open DN1439


theorem Conjectures.TriangleLogSaving.Dn05 : (open scoped Classical in
let N : ℕ := 82990547640
let k : ℕ := 3^20
let col := fun j : ℕ => (Finset.range 3).image (fun i => N/4 + 1 + 2*(j+k*i))
let A := (Finset.range k).filter fun j => ∀ x ∈ col j,
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
let rows := fun S : Finset ℕ => S.biUnion col
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 9218586,
  ((rows S).filter fun x => d ∣ x).card = ((rows T).filter fun x => d ∣ x).card
let G := fun S : Finset ℕ => ((rows S).filter Nat.Prime).card
∀ (r : ℕ) (U : Fin r → Finset ℕ), (∀ i, U i ⊆ A) →
  (∀ S T : Finset ℕ, S ⊆ A → T ⊆ A → same S T →
    (∀ i, (S ∩ U i).card % 2 = (T ∩ U i).card % 2) → G S = G T) → 4 ≤ r) := by
  refine solve left right leftSound rightSound leftSep rightSep ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact flen0
    · exact flen1
    · exact flen2
    · exact flen3
  · intro i
    fin_cases i
    · exact fvis0
    · exact fvis1
    · exact fvis2
    · exact fvis3
  · intro i
    fin_cases i
    · exact fprime0
    · exact fprime1
    · exact fprime2
    · exact fprime3
