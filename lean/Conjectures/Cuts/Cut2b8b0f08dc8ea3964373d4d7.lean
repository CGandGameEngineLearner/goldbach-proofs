import Mathlib

/-!
# 拆题：L-goldbach-digit-set-intrinsic-square-root

父题要的是「存在常数 C > 0（以及阈值 X₀）」，使十进制/`b` 进制数字集受限的集合 A 中的坏偶数计数
被 `C · √|A|` 控制。拆法把「常数」与「对任意常数都成立的阈值」分开：

* `child 1`：对**任意**正常数 C，存在阈值 X₀，使所有 X ≥ X₀ 时该计数 ≤ C·√|A|（比父题强：父题只需一个 C）；
* `child 2`：存在正实数 C（例如 1）。

父题 ⇐ child 1 ∧ child 2：先取出 child 2 的 C，再交给 child 1 得到阈值。
-/

-- child 1 zh: 对任意正实数 C，存在阈值 X₀，使所有 X ≥ X₀ 时受限数字集 A 中的坏偶数计数 ≤ C·√|A|。
-- child 1 en: For every positive real C there is a threshold X0 beyond which the bad-even count inside the digit-restricted set A is at most C·sqrt(|A|).
-- child 2 zh: 存在正实数 C。
-- child 2 en: There exists a positive real constant C.

theorem Conjectures.Cuts.Cut2b8b0f08dc8ea3964373d4d7
    (hUniform : ∀ (b : ℕ), 2 ≤ b → ∀ (D : Finset ℕ), D ⊆ Finset.range b → 2 ≤ D.card →
      ∀ C : ℝ, 0 < C → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        let A := (Finset.Icc 1 X).filter (fun n => (b.digits n).all (fun d => decide (d ∈ D)))
        let bad := fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n
        ((@Finset.filter ℕ bad (Classical.decPred bad) A).card : ℝ) ≤ C * Real.sqrt (A.card : ℝ))
    (hConst : ∃ C : ℝ, 0 < C) :
    (∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card → ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → let A := (Finset.Icc 1 X).filter (fun n => (b.digits n).all (fun d => decide (d ∈ D))); let bad := fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n; ((@Finset.filter ℕ bad (Classical.decPred bad) A).card : ℝ) ≤ C * Real.sqrt (A.card : ℝ)) := by
  intro b hb D hD hc
  obtain ⟨C, hC⟩ := hConst
  exact ⟨C, hC, hUniform b hb D hD hc C hC⟩
