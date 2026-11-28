import Mathlib

-- child 1 zh: 多项式 P 在 A 上单射的情形：六元两两不同的三元组等和碰撞数不超过 C M^ε |A|^3。
-- child 1 en: Case where P is injective on A: the number of collinear, index-disjoint triples is at most C M^eps |A|^3.
-- child 2 zh: 多项式 P 在 A 上不单射的情形（存在纤维）：同一上界。
-- child 2 en: Case where P is not injective on A (a fibre exists): the same bound C M^eps |A|^3.

theorem Cut63075e1745d54afbfd05bde4
    (h1 : ∀ (P : Polynomial ℤ), (3 : ℕ) ≤ P.natDegree → ∀ (eps : ℝ), (0 : ℝ) < eps → ∃ (C : ℝ), (0 : ℝ) < C ∧ ∀ (M : ℕ), (2 : ℕ) ≤ M → ∀ A ⊆ Finset.Icc (1 : ℕ) M, Function.Injective (fun x : ↥A => Polynomial.eval ((x : ℕ) : ℤ) P) →
      have x10 : (Fin (3 : ℕ) → ↥A) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥A) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) P;                   have x11 : Finset ((Fin (3 : ℕ) → ↥A) × (Fin (3 : ℕ) → ↥A)) := Finset.univ;                   have x12 : Finset ((Fin (3 : ℕ) → ↥A) × (Fin (3 : ℕ) → ↥A)) := {x12 ∈ x11 | x10 x12.1 = x10 x12.2};                   ↑{x13 ∈ x12 | ∀ (x14 x15 : Fin (3 : ℕ)), x13.1 x14 ≠ x13.2 x15}.card ≤ C * ↑M ^ eps * ↑A.card ^ (3 : ℕ))
    (h2 : ∀ (P : Polynomial ℤ), (3 : ℕ) ≤ P.natDegree → ∀ (eps : ℝ), (0 : ℝ) < eps → ∃ (C : ℝ), (0 : ℝ) < C ∧ ∀ (M : ℕ), (2 : ℕ) ≤ M → ∀ A ⊆ Finset.Icc (1 : ℕ) M, ¬ (Function.Injective (fun x : ↥A => Polynomial.eval ((x : ℕ) : ℤ) P)) →
      have x10 : (Fin (3 : ℕ) → ↥A) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥A) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) P;                   have x11 : Finset ((Fin (3 : ℕ) → ↥A) × (Fin (3 : ℕ) → ↥A)) := Finset.univ;                   have x12 : Finset ((Fin (3 : ℕ) → ↥A) × (Fin (3 : ℕ) → ↥A)) := {x12 ∈ x11 | x10 x12.1 = x10 x12.2};                   ↑{x13 ∈ x12 | ∀ (x14 x15 : Fin (3 : ℕ)), x13.1 x14 ≠ x13.2 x15}.card ≤ C * ↑M ^ eps * ↑A.card ^ (3 : ℕ))
    : (
∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1;                   have x11 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ;                   have x12 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := {x12 ∈ x11 | x10 x12.1 = x10 x12.2};                   ↑{x13 ∈ x12 | ∀ (x14 x15 : Fin (3 : ℕ)), x13.1 x14 ≠ x13.2 x15}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ)) := by
  intro P hdeg eps heps
  obtain ⟨c1, hc1, hb1⟩ := h1 P hdeg eps heps
  obtain ⟨c2, hc2, hb2⟩ := h2 P hdeg eps heps
  refine ⟨c1 + c2, by linarith [hc1, hc2], ?_⟩
  intro M hM A hA
  by_cases hI : Function.Injective (fun x : ↥A => Polynomial.eval ((x : ℕ) : ℤ) P)
  · have hmain := hb1 M hM A hA hI
    have hK : (0 : ℝ) ≤ (M : ℝ) ^ eps * (↑A.card) ^ (3 : ℕ) := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hr : (0 : ℝ) < (M : ℝ) ^ eps := Real.rpow_pos_of_pos hMpos eps
      positivity
    have hstep : c1 * (M : ℝ) ^ eps * (↑A.card) ^ (3 : ℕ)
        ≤ (c1 + c2) * (M : ℝ) ^ eps * (↑A.card) ^ (3 : ℕ) := by
      nlinarith [mul_nonneg (le_of_lt hc2) hK]
    linarith
  · have hmain := hb2 M hM A hA hI
    have hK : (0 : ℝ) ≤ (M : ℝ) ^ eps * (↑A.card) ^ (3 : ℕ) := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hr : (0 : ℝ) < (M : ℝ) ^ eps := Real.rpow_pos_of_pos hMpos eps
      positivity
    have hstep : c2 * (M : ℝ) ^ eps * (↑A.card) ^ (3 : ℕ)
        ≤ (c1 + c2) * (M : ℝ) ^ eps * (↑A.card) ^ (3 : ℕ) := by
      nlinarith [mul_nonneg (le_of_lt hc1) hK]
    linarith
