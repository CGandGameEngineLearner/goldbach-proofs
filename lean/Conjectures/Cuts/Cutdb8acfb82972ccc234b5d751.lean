import Mathlib

/-!
# 拆题：L-goldbach-beatty-common-exceptions

父题对无理数 `α ∈ (1,2)`（满足一个 Diophantine 下界假设）断言：Beatty 型公共例外集
在 `[4, X]` 中的计数被某个常数 `C` 乘 `√X` 控制，阈值 `X₀` 可以依赖 `α`。

拆法把「常数」与「对任意常数都成立的阈值」分开：

* `child 1`：对**任意**正常数 C，存在阈值 X₀，使所有 X ≥ X₀ 时计数 ≤ C·√X（比父题强：父题只需一个 C）；
* `child 2`：存在正实数 C（例如 1）。

父题 ⇐ child 1 ∧ child 2：先取出 child 2 的 C，再交给 child 1 得到阈值。
-/

-- child 1 zh: 对任意正实数 C，存在阈值 X₀，使所有 X ≥ X₀ 时 Beatty 公共例外集在 [4,X] 的计数 ≤ C·√X。
-- child 1 en: For every positive real C there is a threshold X0 beyond which the Beatty common-exception count on [4,X] is at most C·sqrt(X).
-- child 2 zh: 存在正实数 C。
-- child 2 en: There exists a positive real constant C.

theorem Conjectures.Cuts.Cutdb8acfb82972ccc234b5d751
    (hUniform : let bt := fun (u v : ℝ) (p : ℕ) => ∃ j : ℤ, ⌊u*(j : ℝ)+v⌋ = (p : ℤ)
      ∀ α : ℝ, 1 < α → α < 2 → Irrational α →
      (∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ ∀ q : ℕ, 0 < q → ∀ a : ℤ, c/(q : ℝ)^τ ≤ |α-(a : ℝ)/(q : ℝ)|) →
      ∀ C : ℝ, 0 < C → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        let bad := fun n : ℕ => Even n ∧ ∃ β : ℝ, ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ bt α β p ∧ bt α β q
        ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ) ≤ C*Real.sqrt (X : ℝ))
    (hConst : ∃ C : ℝ, 0 < C) :
    (let bt := fun (u v : ℝ) (p : ℕ) => ∃ j : ℤ, ⌊u*(j : ℝ)+v⌋ = (p : ℤ); ∀ α : ℝ, 1 < α → α < 2 → Irrational α → (∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ ∀ q : ℕ, 0 < q → ∀ a : ℤ, c/(q : ℝ)^τ ≤ |α-(a : ℝ)/(q : ℝ)|) → ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → let bad := fun n : ℕ => Even n ∧ ∃ β : ℝ, ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ bt α β p ∧ bt α β q; ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ) ≤ C*Real.sqrt (X : ℝ)) := by
  dsimp only
  intro α h1 h2 hirr hd
  dsimp only at hUniform
  obtain ⟨C, hC⟩ := hConst
  exact ⟨C, hC, hUniform α h1 h2 hirr hd C hC⟩
