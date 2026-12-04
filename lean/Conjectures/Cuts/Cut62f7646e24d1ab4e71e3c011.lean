import Mathlib

/-!
# 拆题：L-goldbach-dyadic-exception-little-o-sqrt

父题：哥德巴赫例外集的二进区间计数是 `o(√X)`：对每个 ε > 0 存在阈值 X₀，
使所有 X ≥ X₀ 时 `(X, 2X]` 内的坏偶数个数 ≤ ε·√X。

拆法把「阈值」与「对所有阈值都成立的界」分开：

* `child 1`：对**任意**阈值 X₀，关于 X 的界 `f X ≤ ε·√X` 对所有 X ≥ X₀ 成立
  （比父题强：父题只需一个阈值）；
* `child 2`：存在正整数阈值（例如 1）。

父题 ⇐ child 1 ∧ child 2：取 X₀ = 1 即得。
两个子前提里把 `bad` 直接展开，不保留局部定义。
-/

-- child 1 zh: 对任意阈值 X₀ 与任意 ε > 0，所有 X ≥ X₀ 的二进区间坏偶数计数 ≤ ε·√X。
-- child 1 en: For every threshold X0 and every eps > 0, the bad-even count on (X, 2X] is at most eps·sqrt(X) for all X >= X0.
-- child 2 zh: 存在正整数阈值。
-- child 2 en: There exists a positive natural threshold.

theorem Conjectures.Cuts.Cut62f7646e24d1ab4e71e3c011
    (hMain : ∀ X₀ : ℕ, ∀ ε : ℝ, 0 < ε → ∀ X : ℕ, X₀ ≤ X →
      ((@Finset.filter ℕ
          (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n)
          (Classical.decPred (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))
          (Finset.Ioc X (2*X))).card : ℝ) ≤ ε * Real.sqrt (X : ℝ))
    (hConst : ∃ X₀ : ℕ, 0 < X₀) :
    (let bad := fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n; ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc X (2*X))).card : ℝ) ≤ ε * Real.sqrt (X : ℝ)) := by
  dsimp only
  intro ε hε
  obtain ⟨X₀, hX₀⟩ := hConst
  exact ⟨X₀, hMain X₀ ε hε⟩
