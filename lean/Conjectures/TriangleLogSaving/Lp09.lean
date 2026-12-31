import Mathlib
import Conjectures.TriangleLogSaving.Lp09.Choose
import Conjectures.TriangleLogSaving.Lp09.Complete

/-!
Proof of LP09. The witness actually changes the number of prime rows by one.

* Switch uses the disjoint pieces proved in the community module LP07.
  For any two distinct vertices, add both terminals, the oriented path
  between them and a double debit at the destination. Every divisor
  count cancels. The two linear parts of the parity probes take values
  in a group of order four.
* Scan, Sound and Routes bound the number of double debits a shift can
  touch by seven, using the community DN03 row masks. Each bit represents
  one displacement. The finite certificates use only kernel reduction.
* Choose uses the three or more untouched debits to find suitable endpoints.
  The independent unrestricted set is the set of columns of odd prime mass.
-/

theorem Conjectures.TriangleLogSaving.Lp09 : (open scoped Classical in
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
let I := Finset.Icc 1 (k/2)
let b := fun (S : Finset ℕ) (h : ℕ) => (C S h + C (A \ S) h) % 2
let p := fun S U : Finset ℕ => (S ∩ U).card % 2
(∀ h ∈ I, ∀ t ∈ I, ∃ S T : Finset ℕ, S ⊆ A ∧ T ⊆ A ∧ same S T ∧
  b S h = b T h ∧ b S t = b T t ∧ G S % 2 ≠ G T % 2) ∧
 (∃ U : Finset ℕ, U ⊆ A ∧ ∀ S : Finset ℕ, S ⊆ A → p S U = G S % 2)) := by
  intro N k col A rows same G C I b p
  refine ⟨?_, LP09.one_set⟩
  intro h hh t ht
  obtain ⟨S,T,sa,ta,hd,eh,et,gain⟩ := LP09.collision LP09.complete h t hh ht
  refine ⟨S,T,sa,ta,hd,eh,et,?_⟩
  change LP1446.mass S % 2 ≠ LP1446.mass T % 2
  omega
