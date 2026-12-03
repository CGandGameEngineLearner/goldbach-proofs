import Mathlib

/-!
# 拆题：四元组无共享指标碰撞，按次数两分

三次情形可用"固定 5 个坐标 + 一元三次方程至多 3 根"直接数出 3|A|⁵；
次数 ≥ 4 时需要真正的幂节省（这是本题的深水区）。两支工具不同，值得各自成题。
-/

-- child 1 zh: 三次多项式时，无共享指标的四元组等和碰撞数 ≤ C·M^ε·|A|⁵。
-- child 2 zh: 次数 ≥ 4 时，同一碰撞数 ≤ C·M^ε·|A|⁴。

theorem Conjectures.Cuts.Cut6d985527cc287e690470a939
    (h₁ : ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree → x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   let x11 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (4 : ℕ) → ℕ) => ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11 x12) : ℤ) x1;                   have x12 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∀ (x13 : Equiv.Perm (Fin (4 : ℕ))), x12.2 ≠ x12.1 ∘ (⇑x13 : Fin (4 : ℕ) → Fin (4 : ℕ))};                   (↑{x13 ∈ x12 | ∀ (x14 x15 : Fin (4 : ℕ)), x13.1 x14 ≠ x13.2 x15}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ))
    (h₂ : ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree → x1.natDegree ≠ (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   let x11 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (4 : ℕ) → ℕ) => ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11 x12) : ℤ) x1;                   have x12 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∀ (x13 : Equiv.Perm (Fin (4 : ℕ))), x12.2 ≠ x12.1 ∘ (⇑x13 : Fin (4 : ℕ) → Fin (4 : ℕ))};                   (↑{x13 ∈ x12 | ∀ (x14 x15 : Fin (4 : ℕ)), x13.1 x14 ≠ x13.2 x15}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ))
    : ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   let x11 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (4 : ℕ) → ℕ) => ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11 x12) : ℤ) x1;                   have x12 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∀ (x13 : Equiv.Perm (Fin (4 : ℕ))), x12.2 ≠ x12.1 ∘ (⇑x13 : Fin (4 : ℕ) → Fin (4 : ℕ))};                   (↑{x13 ∈ x12 | ∀ (x14 x15 : Fin (4 : ℕ)), x13.1 x14 ≠ x13.2 x15}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ) := by
  intro P h3 eps heps
  by_cases hdeg : P.natDegree = (3 : ℕ)
  · obtain ⟨C, hC, H⟩ := h₁ P h3 hdeg eps heps
    refine ⟨C, hC, ?_⟩
    intro M hM A hA
    rw [if_pos hdeg]
    exact H M hM A hA
  · obtain ⟨C, hC, H⟩ := h₂ P h3 hdeg eps heps
    refine ⟨C, hC, ?_⟩
    intro M hM A hA
    rw [if_neg hdeg]
    exact H M hM A hA