import Mathlib

/-!
# 拆题：L-goldbach-balanced-chen-prime-pairs

父题要的是：在 `n % 6 = 4` 的偶数里，除开两侧都带陈素因子（`p+2`、`q+2` 各至多两个素因子）
且两因子接近（`(p−q)² ≤ n`）的平衡陈表示之外，坏集的密度是 `X^(1−δ)`。

拆法把「存在某个 admissible 的 δ」与「具体在 δ = 1/2 处的计数估计」分开：

* `child 1` 是硬核：δ = 1/2 这一具体指数下的坏集计数界；
* `child 2` 只是 `0 < 1/2 ∧ 1/2 < 1`，用于从 `child 1` 组装出父题的 `∃ δ ∧ 0<δ ∧ δ<1`。
-/

-- child 1 zh: δ = 1/2 时平衡陈素数对例外集的计数界：存在 X₀，所有 X ≥ X₀ 有 |bad ∩ [4,X]| ≤ X^(1/2)。
-- child 1 en: The counting bound at the explicit exponent δ = 1/2: for all large X, the balanced Chen exception set in [4, X] has at most X^(1/2) elements.
-- child 2 zh: 显式常数核对 0 < 1/2 ∧ 1/2 < 1。
-- child 2 en: The elementary constant check 0 < 1/2 and 1/2 < 1.

theorem Conjectures.Cuts.Cut0dd05dbab511021ca169e071
    (hMain : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (let bad := fun n : ℕ => n % 6 = 4 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧
          (p + 2).primeFactorsList.length ≤ 2 ∧ (q + 2).primeFactorsList.length ≤ 2 ∧
          (p - q) ^ 2 ≤ n ∧ (q - p) ^ 2 ≤ n
       ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ) ≤
         (X : ℝ) ^ (1 - (1 / 2 : ℝ))))
    (hConst : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1) :
    (let bad := fun n : ℕ => n%6=4 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (p+2).primeFactorsList.length ≤ 2 ∧ (q+2).primeFactorsList.length ≤ 2 ∧ (p-q)^2 ≤ n ∧ (q-p)^2 ≤ n
     ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
       ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ) ≤
         (X : ℝ) ^ (1 - δ)) := by
  obtain ⟨X₀, hX₀⟩ := hMain
  exact ⟨1 / 2, hConst.1, hConst.2, X₀, hX₀⟩
