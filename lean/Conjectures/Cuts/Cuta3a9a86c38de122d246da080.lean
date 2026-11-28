import Mathlib

/-!
# 拆题：L-goldbach-two-gaussian-norm-prime-exceptions

父题断言：在满足 `p = a² + b² + 1` 的高斯范数型素数对之外，坏偶数在 `[2, X]` 中的密度是 `X^(1−δ)` 级别。
拆法把「存在某个 admissible 的 δ」与「具体在 δ = 1/2 处的计数估计」分开：

* `child 1` 是硬核：δ = 1/2 这一具体指数下的坏集计数界（乘性筛 + 例外字符误差的真正内容）；
* `child 2` 只是 `0 < 1/2 ∧ 1/2 < 1`，用于从 `child 1` 组装出父题的 `∃ δ ∧ 0<δ ∧ δ<1`。

所以父题 ⇐ (δ = 1/2 的显式计数) ∧ (1/2 落在 (0,1) 内)。
-/

-- child 1 zh: 在 δ = 1/2 时坏偶数的计数界：存在 X₀，使所有 X ≥ X₀ 有 |bad ∩ [2,X]| ≤ X^(1/2)。
-- child 1 en: The counting bound at the explicit exponent δ = 1/2: for all large X, the bad set in [2, X] has at most X^(1/2) elements.
-- child 2 zh: 显式常数核对 0 < 1/2 ∧ 1/2 < 1。
-- child 2 en: The elementary constant check 0 < 1/2 and 1/2 < 1.

theorem Conjectures.Cuts.Cuta3a9a86c38de122d246da080
    (hMain : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (let lp := fun p : ℕ => Nat.Prime p ∧ ∃ a b : ℕ, p = a ^ 2 + b ^ 2 + 1
       let bad := fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧
         ¬ ∃ p q : ℕ, lp p ∧ lp q ∧ p + q = n
       ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 2 X)).card : ℝ) ≤
         (X : ℝ) ^ (1 - (1 / 2 : ℝ))))
    (hConst : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1) :
    (let lp := fun p : ℕ => Nat.Prime p ∧ ∃ a b : ℕ, p=a^2+b^2+1
     let bad := fun n : ℕ => Even n ∧ n%9 ≠ 5 ∧ n%9 ≠ 8 ∧ ¬ ∃ p q : ℕ, lp p ∧ lp q ∧ p+q=n
     ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
       ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 2 X)).card : ℝ) ≤
         (X : ℝ) ^ (1 - δ)) := by
  obtain ⟨X₀, hX₀⟩ := hMain
  exact ⟨1 / 2, hConst.1, hConst.2, X₀, hX₀⟩
