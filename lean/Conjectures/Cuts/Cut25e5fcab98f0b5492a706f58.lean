import Mathlib

/-!
# 拆题：L-goldbach-chen-square-targets

父题断言：某类例外集在 `[1, X]` 内的计数是 `X^(1−δ)` 级别。
拆法把「存在某个 admissible 的 δ」与「具体在 δ = 1/2 处的计数估计」分开：

* `child 1` 是硬核：δ = 1/2 这一具体指数下的例外集计数界；
* `child 2` 只是 `0 < 1/2 ∧ 1/2 < 1`，用于从 `child 1` 组装出父题的 `∃ δ ∧ 0<δ ∧ δ<1`。
-/

-- child 1 zh: δ = 1/2 时例外集的计数界：存在 X₀，使所有足够大的 X 有计数 ≤ X^(1/2)。
-- child 1 en: The counting bound at the explicit exponent delta = 1/2: for all large X the exceptional count is at most X^(1/2).
-- child 2 zh: 显式常数核对 0 < 1/2 ∧ 1/2 < 1。
-- child 2 en: The elementary constant check 0 < 1/2 and 1/2 < 1.

theorem Conjectures.Cuts.Cut25e5fcab98f0b5492a706f58
    (hMain : by
  classical
  let chen := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2
  let good := fun n : ℕ => ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n
  exact ∃ T : ℕ, ∀ X : ℕ, T ≤ X → (((Finset.Icc 1 X).filter (fun t => ¬good (6*t^2+4))).card:ℝ) ≤ (X:ℝ)^(1 - (1 / 2 : ℝ)))
    (hConst : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1) :
    (by
  classical
  let chen := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2
  let good := fun n : ℕ => ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n
  exact ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → (((Finset.Icc 1 X).filter (fun t => ¬good (6*t^2+4))).card:ℝ) ≤ (X:ℝ)^(1-δ)) := by
  dsimp only at hMain
  obtain ⟨X₀, hX₀⟩ := hMain
  exact ⟨1 / 2, hConst.1, hConst.2, X₀, hX₀⟩
