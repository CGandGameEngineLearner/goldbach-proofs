import Mathlib

set_option maxHeartbeats 1600000

/-!
# Cut of `L-quadratic-primes-middle-prime-saving`

The frozen statement asks for a fixed `δ > 0` and unbounded scales `x` with

`middle x ≤ (1 - δ) · x · log x`,

where `middle x` collects, over `n ∈ (x, 2x]`, the primes `p` dividing `n² + 1` with `x < p`
and `p^100000 ≤ n^132301`, each counted with multiplicity and weighted by `log p`.

The single internal threshold `p^20 ≤ n^23` splits those primes into two bands which exhaust
the middle range. The two children are the registered tasks
`L-quadratic-primes-mid-small-uniform` (lower band, uniform budget `46/100`) and
`L-quadratic-primes-mid-high-recurrent` (upper band, recurrent budget `53/100`).
Since `46/100 + 53/100 = 99/100 = 1 - 1/100`, the two budgets together give the frozen
statement with `δ = 1/100`. The two bands are attacked by genuinely different methods: a
uniform mean-value estimate on the lower band, and a recurrence along unbounded scales on the
upper band, so neither premise alone reaches the full budget of `1`.
-/

-- child 1 zh: 存在阈值 X，使所有 x ≥ X 的区间 (x, 2x] 中，满足 x < p、p^100000 ≤ n^132301 且 p^20 ≤ n^23 的
--   中段素因子贡献（按 log p 计重数）至多 (46/100)·x·log x。
-- child 1 en: There is a threshold X such that for every x ≥ X the lower band p^20 ≤ n^23 of the middle
--   prime-factor contribution over the block (x, 2x] is at most (46/100)·x·log x.
-- child 2 zh: 沿无界多个尺度 x，满足 x < p、p^100000 ≤ n^132301 且 n^23 < p^20 的上带中段素因子贡献至多
--   (53/100)·x·log x。
-- child 2 en: Along unbounded scales x, the upper band n^23 < p^20 of the middle prime-factor contribution
--   is at most (53/100)·x·log x.

theorem Conjectures.Cuts.Cut8b5e6fcaae5feffd36003f21
    (hLower : ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
      Finset.sum (Finset.Ioc x (2 * x)) (fun n : ℕ =>
          Finset.sum ((n ^ 2 + 1).primeFactors.filter
              (fun p : ℕ => x < p ∧ p ^ 100000 ≤ n ^ 132301 ∧ p ^ 20 ≤ n ^ 23))
            (fun p : ℕ => (((n ^ 2 + 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)))
        ≤ (46 / 100 : ℝ) * (x : ℝ) * Real.log (x : ℝ))
    (hUpper : ∀ B : ℕ, ∃ x : ℕ, B < x ∧
      Finset.sum (Finset.Ioc x (2 * x)) (fun n : ℕ =>
          Finset.sum ((n ^ 2 + 1).primeFactors.filter
              (fun p : ℕ => x < p ∧ p ^ 100000 ≤ n ^ 132301 ∧ n ^ 23 < p ^ 20))
            (fun p : ℕ => (((n ^ 2 + 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)))
        ≤ (53 / 100 : ℝ) * (x : ℝ) * Real.log (x : ℝ)) :
    (let w := fun (n p : ℕ) => (((n^2+1).factorization p : ℕ) : ℝ) * Real.log (p:ℝ); let middle := fun (x : ℕ) => Finset.sum (Finset.Ioc x (2*x)) (fun n => Finset.sum ((n^2+1).primeFactors.filter (fun p => x < p ∧ p^100000 ≤ n^132301)) (w n)); ∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, ∃ x : ℕ, B < x ∧ middle x ≤ (1-d)*(x:ℝ)*Real.log (x:ℝ)) := by
  classical
  obtain ⟨X, hX⟩ := hLower
  dsimp only
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro B
  obtain ⟨x, hxB, hx⟩ := hUpper (max B X)
  refine ⟨x, lt_of_le_of_lt (le_max_left B X) hxB, ?_⟩
  have hxX : X ≤ x := le_of_lt (lt_of_le_of_lt (le_max_right B X) hxB)
  have hlow := hX x hxX
  -- the threshold `p ^ 20 ≤ n ^ 23` partitions every block into the two bands
  have key : ∀ n : ℕ,
      Finset.sum ((n ^ 2 + 1).primeFactors.filter
          (fun p : ℕ => x < p ∧ p ^ 100000 ≤ n ^ 132301))
        (fun p : ℕ => (((n ^ 2 + 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ))
      = Finset.sum ((n ^ 2 + 1).primeFactors.filter
          (fun p : ℕ => x < p ∧ p ^ 100000 ≤ n ^ 132301 ∧ p ^ 20 ≤ n ^ 23))
        (fun p : ℕ => (((n ^ 2 + 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ))
      + Finset.sum ((n ^ 2 + 1).primeFactors.filter
          (fun p : ℕ => x < p ∧ p ^ 100000 ≤ n ^ 132301 ∧ n ^ 23 < p ^ 20))
        (fun p : ℕ => (((n ^ 2 + 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)) := by
    intro n
    set W : ℕ → ℝ := fun p => (((n ^ 2 + 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ) with hW
    have hT : ((n ^ 2 + 1).primeFactors.filter
          (fun p : ℕ => x < p ∧ p ^ 100000 ≤ n ^ 132301)).filter (fun p : ℕ => p ^ 20 ≤ n ^ 23)
        = (n ^ 2 + 1).primeFactors.filter
          (fun p : ℕ => x < p ∧ p ^ 100000 ≤ n ^ 132301 ∧ p ^ 20 ≤ n ^ 23) := by
      rw [Finset.filter_filter]
      refine Finset.filter_congr (fun p _ => ?_)
      simp only [and_assoc]
    have hF : ((n ^ 2 + 1).primeFactors.filter
          (fun p : ℕ => x < p ∧ p ^ 100000 ≤ n ^ 132301)).filter (fun p : ℕ => ¬ p ^ 20 ≤ n ^ 23)
        = (n ^ 2 + 1).primeFactors.filter
          (fun p : ℕ => x < p ∧ p ^ 100000 ≤ n ^ 132301 ∧ n ^ 23 < p ^ 20) := by
      rw [Finset.filter_filter]
      refine Finset.filter_congr (fun p _ => ?_)
      simp only [and_assoc, not_le]
    have h := Finset.sum_filter_add_sum_filter_not
      ((n ^ 2 + 1).primeFactors.filter (fun p : ℕ => x < p ∧ p ^ 100000 ≤ n ^ 132301))
      (fun p : ℕ => p ^ 20 ≤ n ^ 23) W
    rw [hT, hF] at h
    exact h.symm
  have hsplit : Finset.sum (Finset.Ioc x (2 * x)) (fun n : ℕ =>
          Finset.sum ((n ^ 2 + 1).primeFactors.filter
              (fun p : ℕ => x < p ∧ p ^ 100000 ≤ n ^ 132301))
            (fun p : ℕ => (((n ^ 2 + 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)))
      = Finset.sum (Finset.Ioc x (2 * x)) (fun n : ℕ =>
          Finset.sum ((n ^ 2 + 1).primeFactors.filter
              (fun p : ℕ => x < p ∧ p ^ 100000 ≤ n ^ 132301 ∧ p ^ 20 ≤ n ^ 23))
            (fun p : ℕ => (((n ^ 2 + 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)))
        + Finset.sum (Finset.Ioc x (2 * x)) (fun n : ℕ =>
          Finset.sum ((n ^ 2 + 1).primeFactors.filter
              (fun p : ℕ => x < p ∧ p ^ 100000 ≤ n ^ 132301 ∧ n ^ 23 < p ^ 20))
            (fun p : ℕ => (((n ^ 2 + 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => key n)
  rw [hsplit]
  refine le_trans (add_le_add hlow hx) (le_of_eq ?_)
  ring
