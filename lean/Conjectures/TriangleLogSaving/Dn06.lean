import Conjectures.TriangleLogSaving.Dn06.Scoring

open JDN

theorem Conjectures.TriangleLogSaving.Dn06 : (open scoped Classical in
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
let b := fun (S : Finset ℕ) (h : ℕ) => (C S h + C (A \ S) h) % 2
let I := Finset.Icc 1 (k/2)
(∃ H : Finset ℕ, H ⊆ I ∧ H.card = 24 ∧ (∀ h ∈ H, C A h = 1) ∧
  ∀ S T : Finset ℕ, S ⊆ A → T ⊆ A → same S T →
    (∀ h ∈ H, b S h = b T h) → G S = G T) ∧
(∃ H : Finset ℕ, H ⊆ I ∧ H.card = 75 ∧
  ∀ S T : Finset ℕ, S ⊆ A → T ⊆ A → same S T →
    6 * Nat.dist (G S) (G T) ≤ (H.filter fun h => b S h ≠ b T h).card)) := by
  exact finish target.toFinset shortPlan.toFinset fullPlan.toFinset selects
    (range_ok shortInside) shortCard
    (fun h hm => short_unique h (List.mem_toFinset.mp hm))
    (range_ok longInside) longCard JDN.sub
    (fun h hm => full_reads h (List.mem_toFinset.mp hm)) loss three limit_inequality
