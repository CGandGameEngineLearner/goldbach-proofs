import Mathlib

/-!
# Cut of `L-goldbach-rough-fifth-triples`

The frozen task counts central rough candidates `p` (so `N - p` has no prime factor
`<= N^(1/5)`) whose complement has exactly three prime factors, and asks for a `3/10`
sieve bound relative to the actual candidate count.

Two independent inputs are isolated.

* `h1` (analytic): the same `3/10` bound, but for the parametrized set of candidates whose
  complement is a product of three primes.  This is the upper-bound sieve content and is
  the true obstruction.  The decidability instance is supplied explicitly with
  `Classical.decPred` because the parametrization is an unbounded existential.
* `h2` (combinatorial): every `m` with `ArithmeticFunction.cardFactors m = 3` is a product
  of three primes.  This only rearranges the prime-factorization list and is provable from
  Mathlib alone.

The bridge uses that a subset of the candidate set has at most as many elements.
-/

-- child 1 zh: 解析输入：中央粗糙候选中，补数为三个素数之积的那部分至多占实际候选数的 3/10；即上界筛给出的估计。
-- child 1 en: Analytic input: among the central rough candidates, those whose complement is a product of three primes are at most three tenths of the actual candidate count; this is the upper-bound sieve estimate.
-- child 2 zh: 组合提取：若自然数 m 的素因子计数（计重数）为 3，则 m 是三个素数之积。
-- child 2 en: Combinatorial extraction: a natural number with exactly three prime factors counted with multiplicity is a product of three primes.

theorem Conjectures.Cuts.Cutbbd0c890fbccc3f07e4489b3
    (h1 : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      10 * (@Finset.filter ℕ (fun p => ∃ u v w : ℕ,
          Nat.Prime u ∧ Nat.Prime v ∧ Nat.Prime w ∧ N - p = u*v*w)
        (Classical.decPred _)
        ((Finset.range N).filter
          (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5))).card
        ≤ 3 * (((Finset.range N).filter
          (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5))).card)
    (h2 : ∀ m : ℕ, ArithmeticFunction.cardFactors m = 3 →
      ∃ u v w : ℕ, Nat.Prime u ∧ Nat.Prime v ∧ Nat.Prime w ∧ m = u * v * w) :
    (let C := fun N : ℕ => (Finset.range N).filter
        (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5);
     ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
       10*((C N).filter (fun p => ArithmeticFunction.cardFactors (N-p) = 3)).card ≤ 3*(C N).card) := by
  classical
  change ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    10 * ((((Finset.range N).filter
        (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5))).filter
      (fun p => ArithmeticFunction.cardFactors (N - p) = 3)).card
    ≤ 3 * (((Finset.range N).filter
        (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5))).card
  obtain ⟨N₀, hN⟩ := h1
  refine ⟨N₀, fun N hN' hEven => ?_⟩
  have hsub :
      (((Finset.range N).filter
          (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5))).filter
        (fun p => ArithmeticFunction.cardFactors (N - p) = 3)
      ⊆ (((Finset.range N).filter
          (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5))).filter
        (fun p => ∃ u v w : ℕ, Nat.Prime u ∧ Nat.Prime v ∧ Nat.Prime w ∧ N - p = u*v*w) := by
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    obtain ⟨u, v, w, hu, hv, hw, he⟩ := h2 (N - p) hp.2
    exact ⟨hp.1, u, v, w, hu, hv, hw, he⟩
  exact le_trans (Nat.mul_le_mul_left 10 (Finset.card_le_card hsub)) (hN N hN' hEven)
