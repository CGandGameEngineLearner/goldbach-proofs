import Mathlib

private lemma hb : ((2 : ℕ) * 2) ^ (132301 : ℕ) = (2 : ℕ) ^ (264602 : ℕ) := by
  rw [show (2 : ℕ) * 2 = 4 by norm_num, show (4 : ℕ) = (2 : ℕ) ^ 2 by norm_num]
  rw [(pow_mul 2 2 132301).symm]

private lemma le_1 : (1 : ℕ) ^ (100000 : ℕ) ≤ ((2 : ℕ) * 2) ^ (132301 : ℕ) := by
  rw [Nat.one_pow]
  exact Nat.one_le_pow _ _ (by norm_num)

private lemma le_2 : (2 : ℕ) ^ (100000 : ℕ) ≤ ((2 : ℕ) * 2) ^ (132301 : ℕ) := by
  rw [hb]
  exact Nat.pow_le_pow_right (n := 2) (by norm_num) (by norm_num)

private lemma h5pow : (5 : ℕ) ^ (100000 : ℕ) = ((5 : ℕ) ^ 4) ^ (25000 : ℕ) := by
  rw [← show (4 : ℕ) * 25000 = 100000 by norm_num, pow_mul]

private lemma h17pow : (17 : ℕ) ^ (100000 : ℕ) = ((17 : ℕ) ^ 4) ^ (25000 : ℕ) := by
  rw [← show (4 : ℕ) * 25000 = 100000 by norm_num, pow_mul]

private lemma le_5 : (5 : ℕ) ^ (100000 : ℕ) ≤ ((2 : ℕ) * 2) ^ (132301 : ℕ) := by
  rw [hb]
  have h1 : (5 : ℕ) ^ 4 ≤ (2 : ℕ) ^ 10 := by norm_num
  have h2 : ((5 : ℕ) ^ 4) ^ (25000 : ℕ) ≤ ((2 : ℕ) ^ 10) ^ (25000 : ℕ) :=
    Nat.pow_le_pow_left h1 25000
  have h3 : ((2 : ℕ) ^ 10) ^ (25000 : ℕ) = (2 : ℕ) ^ (250000 : ℕ) := by
    rw [(pow_mul 2 10 25000).symm]
  have h4 : (2 : ℕ) ^ (250000 : ℕ) ≤ (2 : ℕ) ^ (264602 : ℕ) :=
    Nat.pow_le_pow_right (n := 2) (by norm_num) (by norm_num)
  rw [h5pow]
  omega

private lemma nle_17 : ¬ ((17 : ℕ) ^ (100000 : ℕ) ≤ ((2 : ℕ) * 2) ^ (132301 : ℕ)) := by
  rw [hb]
  have h1 : (2 : ℕ) ^ 16 < (17 : ℕ) ^ 4 := by norm_num
  have h2 : ((2 : ℕ) ^ 16) ^ (25000 : ℕ) < ((17 : ℕ) ^ 4) ^ (25000 : ℕ) :=
    Nat.pow_lt_pow_left h1 (by norm_num)
  have h3 : ((2 : ℕ) ^ 16) ^ (25000 : ℕ) = (2 : ℕ) ^ (400000 : ℕ) := by
    rw [(pow_mul 2 16 25000).symm]
  have h4 : (2 : ℕ) ^ (264602 : ℕ) < (2 : ℕ) ^ (400000 : ℕ) :=
    Nat.pow_lt_pow_right (a := 2) (by norm_num) (by norm_num)
  rw [h17pow]
  omega

theorem Conjectures.Cuts.Task3b829caea1fc767c18490302 :
    ∀ (x1 : ℕ),   x1 = (0 : ℕ) →     have x3 : ℕ → ℝ := fun (x3 : ℕ) => ∑ x4 ∈ Finset.Ioc x3 ((2 : ℕ) * x3), ∑ x5 ∈ (x4 ^ (2 : ℕ) + (1 : ℕ)).divisors with x5 ^ (100000 : ℕ) ≤ ((2 : ℕ) * x3) ^ (132301 : ℕ) ∨ ¬Nat.Prime x5, ArithmeticFunction.vonMangoldt x5;     ∃ (x4 : ℕ), Max.max x1 (1 : ℕ) ≤ x4 ∧ x3 x4 < (2 : ℝ) * ↑x4 * Real.log ↑x4 := by
  intro x1 hx1
  subst hx1
  refine ⟨2, by decide, ?_⟩
  dsimp only []
  have hIoc : Finset.Ioc (2 : ℕ) ((2 : ℕ) * 2) = {3, 4} := by decide
  rw [hIoc, Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)]
  have hd10 : ((3 : ℕ) ^ (2 : ℕ) + (1 : ℕ)).divisors = ({1, 2, 5, 10} : Finset ℕ) := by
    have h : (3 : ℕ) ^ (2 : ℕ) + (1 : ℕ) = 10 := by norm_num
    rw [h]; decide
  have hd17 : ((4 : ℕ) ^ (2 : ℕ) + (1 : ℕ)).divisors = ({1, 17} : Finset ℕ) := by
    have h : (4 : ℕ) ^ (2 : ℕ) + (1 : ℕ) = 17 := by norm_num
    rw [h]; decide
  have hf10 : (({1, 2, 5, 10} : Finset ℕ).filter
      (fun x5 => x5 ^ (100000 : ℕ) ≤ ((2 : ℕ) * 2) ^ (132301 : ℕ) ∨ ¬Nat.Prime x5)) =
      {1, 2, 5, 10} := by
    refine Finset.filter_true_of_mem ?_
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact Or.inl le_1
    · exact Or.inl le_2
    · exact Or.inl le_5
    · exact Or.inr (by decide)
  have hf17 : (({1, 17} : Finset ℕ).filter
      (fun x5 => x5 ^ (100000 : ℕ) ≤ ((2 : ℕ) * 2) ^ (132301 : ℕ) ∨ ¬Nat.Prime x5)) = {1} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, hc⟩
      rcases hd with rfl | rfl
      · rfl
      · exfalso
        rcases hc with hc | hc
        · exact nle_17 hc
        · exact hc (by norm_num : Nat.Prime 17)
    · rintro rfl
      exact ⟨Or.inl rfl, Or.inl le_1⟩
  rw [hd10, hd17, hf10, hf17]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton]
  have hL1 : ArithmeticFunction.vonMangoldt 1 = 0 := ArithmeticFunction.vonMangoldt_apply_one
  have hL2 : ArithmeticFunction.vonMangoldt 2 = Real.log 2 :=
    ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)
  have hL5 : ArithmeticFunction.vonMangoldt 5 = Real.log 5 :=
    ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)
  have hL10 : ArithmeticFunction.vonMangoldt 10 = 0 := by
    rw [ArithmeticFunction.vonMangoldt_apply]
    have h : ¬ IsPrimePow 10 := by decide
    simp [h]
  rw [hL1, hL2, hL5, hL10]
  have hsum : Real.log 2 + Real.log 5 = Real.log 10 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hrhs : (2 : ℝ) * ↑(2 : ℕ) * Real.log ↑(2 : ℕ) = Real.log 16 := by
    push_cast
    rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]
    ring
  rw [hrhs]
  linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 10) (by norm_num : (10 : ℝ) < 16)]
