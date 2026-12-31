import Mathlib

theorem Conjectures.Goldbach.MsxxTentCenteredVariance : (by
  classical
  exact let W (u : ℝ) := max 0 (1 - 6 * |u - 1 / 2|)
    let L : ℕ → ℝ := ArithmeticFunction.vonMangoldt
    let A (n : ℕ) := (∑ j ∈ (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n),
      L j * L (n - j) * W ((j : ℝ) / n) ^ 2) / (n : ℝ)
    let P (n : ℕ) := ∏ q ∈ n.primeFactors.filter (fun q => 2 < q),
      ((q : ℝ) - 1) / ((q : ℝ) - 2)
    let D (x : ℕ) := (Finset.Ico x (2 * x)).filter Even
    let c (x : ℕ) := (∑ n ∈ D x, A n) / (∑ n ∈ D x, P n)
    ∀ x : ℕ, 2 ≤ x →
      (∑ n ∈ D x, (A n - c x * P n) ^ 2 / P n) =
        (∑ n ∈ D x, A n ^ 2 / P n) -
          (∑ n ∈ D x, A n) ^ 2 / (∑ n ∈ D x, P n)) := by
  classical
  intro W L A P D c x hx
  have hp (n : ℕ) : 0 < P n := by
    apply Finset.prod_pos
    intro q hq
    have h : (2 : ℝ) < q := by exact_mod_cast (Finset.mem_filter.mp hq).2
    exact div_pos (by linarith) (by linarith)
  have h (n : ℕ) : (A n - c x * P n) ^ 2 / P n =
      A n ^ 2 / P n - 2 * c x * A n + c x ^ 2 * P n := by
    have := (hp n).ne'
    field_simp
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold c
  by_cases e : (∑ n ∈ D x, P n) = 0
  · simp [e]
  · field_simp
    ring
