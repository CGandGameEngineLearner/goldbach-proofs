import Mathlib

theorem Conjectures.Goldbach.CentralRoughChenComplementSplit : (∀ N : ℕ,
  Finset.card ((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧
      (Nat.Prime (N - p) ∨ ((N - p).minFac.Prime ∧ Nat.Prime ((N - p) / (N - p).minFac) ∧
        N < (N - p).minFac ^ 6)))) =
    Finset.card ((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧
      Nat.Prime (N - p))) +
    Finset.card ((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧
      ((N - p).minFac.Prime ∧ Nat.Prime ((N - p) / (N - p).minFac) ∧
        N < (N - p).minFac ^ 6)))) := by
  intro N
  have hdis : Disjoint
      ((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧
        Nat.Prime (N - p)))
      ((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧
        ((N - p).minFac.Prime ∧ Nat.Prime ((N - p) / (N - p).minFac) ∧
          N < (N - p).minFac ^ 6))) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_range] at hp1 hp2
    obtain ⟨-, -, -, -, hB⟩ := hp1
    obtain ⟨-, -, -, -, hC1, hC2, -⟩ := hp2
    have hmin : (N - p).minFac = N - p := by
      have hdvd : (N - p).minFac ∣ N - p := Nat.minFac_dvd _
      rcases (Nat.dvd_prime hB).mp hdvd with h | h
      · rw [h] at hC1; exact absurd hC1 (by norm_num)
      · exact h
    rw [hmin, Nat.div_self hB.pos] at hC2
    exact absurd hC2 (by norm_num)
  have hunion :
      (Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧
          (Nat.Prime (N - p) ∨ ((N - p).minFac.Prime ∧ Nat.Prime ((N - p) / (N - p).minFac) ∧
            N < (N - p).minFac ^ 6))) =
        ((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧
          Nat.Prime (N - p))) ∪
        ((Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧
          ((N - p).minFac.Prime ∧ Nat.Prime ((N - p) / (N - p).minFac) ∧
            N < (N - p).minFac ^ 6))) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    tauto
  rw [hunion, Finset.card_union_of_disjoint hdis]
