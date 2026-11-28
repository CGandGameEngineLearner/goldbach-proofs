import Mathlib

/-!
# 拆题：L-goldbach-dyn-short-restricted-power-saving

父题：存在常数 C, δ > 0 与阈值 X₀，使长度为 W(y) 的滚动窗口里，
「没有小素数加数的偶数」的密度以 `C·(W y + 1)·X^(−δ)` 衰减。

拆法把「常数」与「对任意 admissible 常数都成立的阈值」分开：

* `child 1`：对**任意** C, δ > 0 都存在阈值 X₀ 使该界成立（比父题强：父题只需一对常数）；
* `child 2`：存在正实数 C 与 δ（例如 1 与 1）。

父题 ⇐ child 1 ∧ child 2：先取出 child 2 的常数，再交给 child 1。
-/

-- child 1 zh: 对任意正实数 C、δ，存在阈值 X₀，使所有 X ≥ X₀ 的滚动窗口例外计数 ≤ C·(W y + 1)·X^(−δ)。
-- child 1 en: For every positive real C and delta there is a threshold X0 beyond which the rolling-window exception count is at most C·(W y + 1)·X^(-delta).
-- child 2 zh: 存在正实数 C 与 δ。
-- child 2 en: There exist positive real constants C and delta.

theorem Conjectures.Cuts.Cutcc6599a2c041442e967ccf65
    (hMain : let W := fun y : ℕ => Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225))
      let P := fun X : ℕ => (Finset.Icc (Nat.sqrt X) (2 * Nat.sqrt X)).filter Nat.Prime
      let R := fun (X n : ℕ) => ((P X).filter (fun p => p ≤ n ∧ Nat.Prime (n-p))).card
      ∀ C δ : ℝ, 0 < C → 0 < δ → ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ y : ℕ, X ≤ y →
        y + W y ≤ 2 * X →
        (((Finset.Icc y (y + W y)).filter (fun n => Even n ∧ R X n = 0)).card : ℝ) ≤
          C * ((W y : ℝ) + 1) * (X : ℝ) ^ (-δ))
    (hConst : ∃ C δ : ℝ, 0 < C ∧ 0 < δ) :
    (let W := fun y : ℕ => Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225)); let P := fun X : ℕ => (Finset.Icc (Nat.sqrt X) (2 * Nat.sqrt X)).filter Nat.Prime; let R := fun (X n : ℕ) => ((P X).filter (fun p => p ≤ n ∧ Nat.Prime (n-p))).card; ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ y : ℕ, X ≤ y → y + W y ≤ 2 * X → (((Finset.Icc y (y + W y)).filter (fun n => Even n ∧ R X n = 0)).card : ℝ) ≤ C * ((W y : ℝ) + 1) * (X : ℝ) ^ (-δ)) := by
  dsimp only
  obtain ⟨C, δ, hC, hδ⟩ := hConst
  exact ⟨C, δ, hC, hδ, hMain C δ hC hδ⟩
