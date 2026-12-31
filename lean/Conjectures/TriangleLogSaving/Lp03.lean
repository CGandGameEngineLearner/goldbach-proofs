import Conjectures.TriangleLogSaving.Lp03.Assemble
import Conjectures.TriangleLogSaving.Lp03.Evidence

theorem Conjectures.TriangleLogSaving.Lp03 : (open scoped Classical in
let N : ℕ := 82990547640
let k : ℕ := 3^20
let col := fun j : ℕ => (Finset.range 3).image (fun i => N/4 + 1 + 2*(j+k*i))
let A := (Finset.range k).filter fun j => ∀ x ∈ col j,
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
let rows := fun S : Finset ℕ => S.biUnion col
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 9218586,
  ((rows S).filter fun x => d ∣ x).card = ((rows T).filter fun x => d ∣ x).card
let G := fun S : Finset ℕ => ((rows S).filter Nat.Prime).card
let Z : Finset ℕ := {248669423, 1044418559, 1116589593, 1707097634, 1993661154, 2139177194, 2297620964, 2502733319, 2678781569, 3017106918, 3026398274, 3104715213, 3125554089, 3131935959, 3164091663, 3191292143, 3197595809, 3251560233, 3260450529, 3311913903, 3323788844, 3332305478, 3348382343, 3349562388, 3375163584}
let word := fun (r : ℕ) (Q : Fin r → Finset ℕ) (u : Finset (Fin r)) =>
  (Finset.univ.biUnion Q).filter fun j => Odd (u.filter fun i => j ∈ Q i).card
let split := fun (U : Finset ℕ) (d : ℕ) =>
  ∃ S T : Finset ℕ, Disjoint S T ∧ S ∪ T = U ∧ same S T ∧ G S = G T + d
∃ (Q : Fin 8 → Finset ℕ) (R : Fin 6 → Finset ℕ),
  let V := Finset.univ.biUnion Q
  V ⊆ A ∧ V.card ≤ 1900 ∧ (V ∩ Z).card = 12 ∧
  (∀ u : Finset (Fin 8), u ≠ ∅ → split (word 8 Q u) 1 ∨ split (word 8 Q u) 2) ∧
  (∀ i, R i ⊆ A ∧ Disjoint (R i) V ∧ split (R i) 1) ∧
  ∀ i j, i ≠ j → Disjoint (R i) (R j)) := by
  exact BandProof.assembleCode BandProof.data
