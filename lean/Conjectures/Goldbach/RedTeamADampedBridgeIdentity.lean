import Mathlib

open scoped BigOperators

theorem Conjectures.Goldbach.RedTeamADampedBridgeIdentity :
    ∀ (C : Finset ℕ) (N : ℕ),
      (∀ p ∈ C, 1 < N - p ∧ N - p < (N - p).minFac ^ 5) →
      (256 : ℝ) * (∑ p ∈ C, (-1/4 : ℝ) ^ (N - p).primeFactorsList.length)
        = -24 * (C.card : ℝ)
          + 40 * (∑ p ∈ C, (-1 : ℝ) ^ (N - p).primeFactorsList.length)
          + 60 * ((C.filter (fun p => (N - p).primeFactorsList.length = 3)).card : ℝ)
          - 15 * ((C.filter (fun p => (N - p).primeFactorsList.length = 4)).card : ℝ) := by
  intro C N hC
  have hterm : ∀ p ∈ C, (256 : ℝ) * (-1/4 : ℝ) ^ (N - p).primeFactorsList.length
      = -24 + 40 * (-1 : ℝ) ^ (N - p).primeFactorsList.length
        + 60 * (if (N - p).primeFactorsList.length = 3 then 1 else 0)
        - 15 * (if (N - p).primeFactorsList.length = 4 then 1 else 0) := by
    intro p hp
    obtain ⟨h1, h5⟩ := hC p hp
    have hm0 : N - p ≠ 0 := by omega
    have hmem : ∀ q ∈ (N - p).primeFactorsList, (N - p).minFac ≤ q := by
      intro q hq
      have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactorsList hq
      have hdvd : q ∣ N - p := ((Nat.mem_primeFactorsList hm0).mp hq).2
      exact Nat.minFac_le_of_dvd hqprime.two_le hdvd
    have hlen : (N - p).primeFactorsList.length ≤ 4 := by
      by_contra h
      have h5le : 5 ≤ (N - p).primeFactorsList.length := by omega
      have hpow : (N - p).minFac ^ 5 ≤ (N - p).minFac ^ (N - p).primeFactorsList.length :=
        pow_le_pow_right₀ (Nat.minFac_pos (N - p)) h5le
      have hprod : (N - p).minFac ^ (N - p).primeFactorsList.length ≤ (N - p).primeFactorsList.prod := by
        have hle := List.prod_le_prod (l := (N - p).primeFactorsList)
          (f := fun _ => (N - p).minFac) (g := fun q => q) (by intro q hq; exact hmem q hq)
        simpa [List.map_const, List.prod_replicate] using hle
      rw [Nat.prod_primeFactorsList hm0] at hprod
      omega
    have hpos : 0 < (N - p).primeFactorsList.length := by
      rcases Nat.eq_zero_or_pos (N - p).primeFactorsList.length with h | h
      · exfalso
        have hnil : (N - p).primeFactorsList = [] := List.eq_nil_of_length_eq_zero h
        have hprod1 : (N - p).primeFactorsList.prod = 1 := by simp [hnil]
        rw [Nat.prod_primeFactorsList hm0] at hprod1
        omega
      · exact h
    have hcases : (N - p).primeFactorsList.length = 1 ∨ (N - p).primeFactorsList.length = 2 ∨
        (N - p).primeFactorsList.length = 3 ∨ (N - p).primeFactorsList.length = 4 := by omega
    rcases hcases with h | h | h | h <;> simp [h] <;> norm_num
  calc (256 : ℝ) * (∑ p ∈ C, (-1/4 : ℝ) ^ (N - p).primeFactorsList.length)
      = ∑ p ∈ C, (256 : ℝ) * (-1/4 : ℝ) ^ (N - p).primeFactorsList.length := by
          rw [Finset.mul_sum]
    _ = ∑ p ∈ C, ((-24 : ℝ) + 40 * (-1 : ℝ) ^ (N - p).primeFactorsList.length
          + 60 * (if (N - p).primeFactorsList.length = 3 then 1 else 0)
          - 15 * (if (N - p).primeFactorsList.length = 4 then 1 else 0)) := by
          exact Finset.sum_congr rfl hterm
    _ = -24 * (C.card : ℝ) + 40 * (∑ p ∈ C, (-1 : ℝ) ^ (N - p).primeFactorsList.length)
          + 60 * ((C.filter (fun p => (N - p).primeFactorsList.length = 3)).card : ℝ)
          - 15 * ((C.filter (fun p => (N - p).primeFactorsList.length = 4)).card : ℝ) := by
          have h1 : (∑ p ∈ C, ((-24 : ℝ) + 40 * (-1 : ℝ) ^ (N - p).primeFactorsList.length
              + 60 * (if (N - p).primeFactorsList.length = 3 then 1 else 0)
              - 15 * (if (N - p).primeFactorsList.length = 4 then 1 else 0)))
              = (∑ p ∈ C, (-24 : ℝ))
                + (∑ p ∈ C, 40 * (-1 : ℝ) ^ (N - p).primeFactorsList.length)
                + (∑ p ∈ C, 60 * (if (N - p).primeFactorsList.length = 3 then 1 else 0))
                - (∑ p ∈ C, 15 * (if (N - p).primeFactorsList.length = 4 then 1 else 0)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have h2 : (∑ p ∈ C, (-24 : ℝ)) = -24 * (C.card : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
          have h3 : (∑ p ∈ C, 40 * (-1 : ℝ) ^ (N - p).primeFactorsList.length)
              = 40 * (∑ p ∈ C, (-1 : ℝ) ^ (N - p).primeFactorsList.length) := by
            rw [Finset.mul_sum]
          have h4 : (∑ p ∈ C, 60 * (if (N - p).primeFactorsList.length = 3 then 1 else 0))
              = 60 * ((C.filter (fun p => (N - p).primeFactorsList.length = 3)).card : ℝ) := by
            rw [← Finset.mul_sum, Finset.sum_boole]
          have h5 : (∑ p ∈ C, 15 * (if (N - p).primeFactorsList.length = 4 then 1 else 0))
              = 15 * ((C.filter (fun p => (N - p).primeFactorsList.length = 4)).card : ℝ) := by
            rw [← Finset.mul_sum, Finset.sum_boole]
          rw [h1, h2, h3, h4, h5]
