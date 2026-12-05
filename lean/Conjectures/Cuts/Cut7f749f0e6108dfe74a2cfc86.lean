import Mathlib

/-!
# 拆题：L-goldbach-dyn-ultrashort-restricted-hit

父题：存在阈值 X₀，使所有 X ≥ X₀ 与所有满足 `y + W y ≤ 2X` 的 `y`，在 `[y, y+W y]` 中存在偶数 n，
它有一个不超过 `2√X` 的素数加数。

拆法把「阈值」与「对所有阈值都成立的命中」分开：

* `child 1`：对**任意**阈值 X₀ 都成立（比父题强：父题只需一个阈值）；
* `child 2`：存在正整数阈值（例如 1）。

父题 ⇐ child 1 ∧ child 2：取 X₀ = 1 即得。`W` 在子前提里直接展开，不保留局部定义。
-/

-- child 1 zh: 对任意阈值 X₀ 与所有 X ≥ X₀，满足 y + W y ≤ 2X 的 y 都在 [y, y+W y] 内命中一个带小素数加数的偶数。
-- child 1 en: For every threshold X0 and every X >= X0, each y with y + W y <= 2X hits an even number in [y, y + W y] having a small prime summand.
-- child 2 zh: 存在正整数阈值。
-- child 2 en: There exists a positive natural threshold.

theorem Conjectures.Cuts.Cut7f749f0e6108dfe74a2cfc86
    (hMain : ∀ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ y : ℕ, X ≤ y →
      y + Nat.floor ((y : ℝ) ^ ((26 : ℝ) / 1075)) ≤ 2 * X →
      ∃ n : ℕ, y ≤ n ∧ n ≤ y + Nat.floor ((y : ℝ) ^ ((26 : ℝ) / 1075)) ∧ Even n ∧
        (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.sqrt X ≤ p ∧ p ≤ 2 * Nat.sqrt X ∧ p + q = n))
    (hConst : ∃ X₀ : ℕ, 0 < X₀) :
    (let W := fun y : ℕ => Nat.floor ((y : ℝ) ^ ((26 : ℝ) / 1075)); ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ y : ℕ, X ≤ y → y + W y ≤ 2 * X → ∃ n : ℕ, y ≤ n ∧ n ≤ y + W y ∧ Even n ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.sqrt X ≤ p ∧ p ≤ 2 * Nat.sqrt X ∧ p + q = n)) := by
  dsimp only
  obtain ⟨X₀, hX₀⟩ := hConst
  exact ⟨X₀, hMain X₀⟩
