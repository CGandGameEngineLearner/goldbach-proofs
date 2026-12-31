import Mathlib

theorem Conjectures.Goldbach.CenteredTriangleConvolutionReindex : (∀ N : ℕ, 2 ≤ N →
  (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a),
      (ArithmeticFunction.vonMangoldt a - 1) *
        (ArithmeticFunction.vonMangoldt b - 1)) =
    ∑ s ∈ Finset.Icc 2 N, ∑ a ∈ Finset.Icc 1 (s - 1),
      (ArithmeticFunction.vonMangoldt a - 1) *
        (ArithmeticFunction.vonMangoldt (s - a) - 1)) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
      norm_num [Finset.sum_Icc_succ_top]
  | succ n hn ih =>
      have hL : (∑ a ∈ Finset.Icc 1 (n + 1), ∑ b ∈ Finset.Icc 1 (n + 1 - a),
            (ArithmeticFunction.vonMangoldt a - 1) *
              (ArithmeticFunction.vonMangoldt b - 1)) =
          (∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n - a),
            (ArithmeticFunction.vonMangoldt a - 1) *
              (ArithmeticFunction.vonMangoldt b - 1)) +
            ∑ a ∈ Finset.Icc 1 n,
              (ArithmeticFunction.vonMangoldt a - 1) *
                (ArithmeticFunction.vonMangoldt (n + 1 - a) - 1) := by
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
        have htop : (∑ b ∈ Finset.Icc 1 (n + 1 - (n + 1)),
              (ArithmeticFunction.vonMangoldt (n + 1) - 1) *
                (ArithmeticFunction.vonMangoldt b - 1)) = 0 := by
          simp
        rw [htop, add_zero]
        have hsplit : ∀ a ∈ Finset.Icc 1 n,
            (∑ b ∈ Finset.Icc 1 (n + 1 - a),
              (ArithmeticFunction.vonMangoldt a - 1) *
                (ArithmeticFunction.vonMangoldt b - 1)) =
              (∑ b ∈ Finset.Icc 1 (n - a),
                (ArithmeticFunction.vonMangoldt a - 1) *
                  (ArithmeticFunction.vonMangoldt b - 1)) +
                (ArithmeticFunction.vonMangoldt a - 1) *
                  (ArithmeticFunction.vonMangoldt (n + 1 - a) - 1) := by
          intro a ha
          simp only [Finset.mem_Icc] at ha
          have he : n + 1 - a = (n - a) + 1 := by omega
          rw [he, Finset.sum_Icc_succ_top (by omega : 1 ≤ (n - a) + 1)]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      have hR : (∑ s ∈ Finset.Icc 2 (n + 1), ∑ a ∈ Finset.Icc 1 (s - 1),
            (ArithmeticFunction.vonMangoldt a - 1) *
              (ArithmeticFunction.vonMangoldt (s - a) - 1)) =
          (∑ s ∈ Finset.Icc 2 n, ∑ a ∈ Finset.Icc 1 (s - 1),
            (ArithmeticFunction.vonMangoldt a - 1) *
              (ArithmeticFunction.vonMangoldt (s - a) - 1)) +
            ∑ a ∈ Finset.Icc 1 n,
              (ArithmeticFunction.vonMangoldt a - 1) *
                (ArithmeticFunction.vonMangoldt (n + 1 - a) - 1) := by
        rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1)]
        have he : n + 1 - 1 = n := by omega
        rw [he]
      rw [hL, hR, ih]
