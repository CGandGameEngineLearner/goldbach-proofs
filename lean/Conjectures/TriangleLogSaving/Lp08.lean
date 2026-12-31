import Mathlib
import Conjectures.TriangleLogSaving.Lp08.BigPrimes
import Conjectures.TriangleLogSaving.Lp08.Pairs
import Conjectures.TriangleLogSaving.Lp08.Full
import Conjectures.TriangleLogSaving.Lp08.Combine

namespace LP08

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem counted : countOK seats populated = true := by decide +kernel

end LP08

theorem Conjectures.TriangleLogSaving.Lp08 : (open scoped Classical in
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
∃ S T : Fin 12 → Finset ℕ,
  let R := fun i => S i ∪ T i
  let v := fun h => Finset.univ.filter fun i => b (S i) h ≠ b (T i) h
  let F := I.image v
  (∀ i, R i ⊆ A ∧ Disjoint (S i) (T i) ∧ same (S i) (T i) ∧ G (S i) = G (T i) + 1) ∧
  (∀ i j, i ≠ j → Disjoint (R i) (R j)) ∧ (Finset.univ.biUnion R).card = 2910 ∧
  F.card = 3117 ∧ ∅ ∈ F ∧ (∀ a ∈ F, a.card ≤ 10) ∧ (∃ a ∈ F, a.card = 10) ∧
  (∀ t : Finset (Fin 12), ∃ a ∈ F, ∃ c ∈ F, t = (a \ c) ∪ (c \ a)) ∧
  v 46605 = Finset.univ \ v 381763200) := by
  intro N k col A rows same G C I b
  obtain ⟨hc,hs⟩ := LP08.switches LP08.bigPrimes
  exact ⟨LP08.lhs,LP08.rhs,hs.1,hs.2.1,hs.2.2,
    LP08.finish (LP08.Adata_ok LP08.bigPrimes) hc LP08.complete LP08.counted⟩
