import Mathlib

theorem Conjectures.Goldbach.BlueDyadicRoughDampedOmegaClassification : (∀ N p : ℕ, Nat.Prime p → N < 3 * p → 3 * p < 2 * N →
  1 < N - p → N < (N - p).minFac ^ 5 →
  (ArithmeticFunction.cardFactors (N - p) = 1 ∨
    ArithmeticFunction.cardFactors (N - p) = 2 ∨
    ArithmeticFunction.cardFactors (N - p) = 3 ∨
    ArithmeticFunction.cardFactors (N - p) = 4) ∧
  (Nat.Prime (N - p) ↔ ArithmeticFunction.cardFactors (N - p) = 1) ∧
  (¬ Nat.Prime (N - p) →
    (-1 / 64 : ℝ) ≤ (-1 / 4 : ℝ) ^ ArithmeticFunction.cardFactors (N - p) ∧
    (-1 / 4 : ℝ) ^ ArithmeticFunction.cardFactors (N - p) ≤ 1 / 16)) := by
  intro N p hp _h1 _h2 hm hrough
  set m := N - p with hmdef
  set k := ArithmeticFunction.cardFactors m with hkdef
  have hmN : m < N := by
    have hp2 := hp.two_le
    omega
  have hpos : 0 < k :=
    ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hm
  have hmin2 : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
  have hkey : ∀ l : List ℕ, (∀ x ∈ l, m.minFac ≤ x) →
      m.minFac ^ l.length ≤ l.prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro h
      have ha : m.minFac ≤ a := h a (by simp)
      have hl : m.minFac ^ l.length ≤ l.prod :=
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul ha hl
  have hle_prod : m.minFac ^ k ≤ m := by
    have hlen : k = m.primeFactorsList.length :=
      ArithmeticFunction.cardFactors_apply
    rw [hlen]
    have h := hkey m.primeFactorsList (fun x hx => by
      have hxp : Nat.Prime x := Nat.prime_of_mem_primeFactorsList hx
      have hxd : x ∣ m := Nat.dvd_of_mem_primeFactorsList hx
      exact Nat.minFac_le_of_dvd hxp.two_le hxd)
    rwa [Nat.prod_primeFactorsList (by omega : m ≠ 0)] at h
  have hlt5 : m.minFac ^ k < m.minFac ^ 5 :=
    lt_of_le_of_lt (le_trans hle_prod (le_of_lt hmN)) hrough
  have hk4 : k ≤ 4 := by
    by_contra h
    have h5 : 5 ≤ k := by omega
    have h5k : m.minFac ^ 5 ≤ m.minFac ^ k :=
      pow_le_pow_right₀ (by omega) h5
    omega
  refine ⟨by omega, ArithmeticFunction.cardFactors_eq_one_iff_prime.symm, ?_⟩
  intro hnp
  have hk1 : k ≠ 1 := by
    intro h
    exact hnp (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h)
  have hcases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hcases with h | h | h <;> rw [h] <;> norm_num
