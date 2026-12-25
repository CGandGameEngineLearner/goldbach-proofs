import Mathlib

open Finset

theorem Conjectures.Goldbach.RoughFallingFactorialAndCompletionProb : (by
  classical
  exact
    (∀ q j : ℕ, 1 ≤ j → Nat.descFactorial (q + 1) j ≤ (q + 1) * q ^ (j - 1)) ∧
    (∀ (q eH : ℕ) (V : Finset ℕ) (deg : ℕ → ℕ),
      1 ≤ q → (∀ x ∈ V, 1 ≤ deg x) → 2 * eH = (∑ x ∈ V, deg x) → V.card ≤ eH →
      let d : ℕ := q + 1;
      (∏ x ∈ V, (Nat.descFactorial d (deg x) : ℝ)) / ((d : ℝ) ^ eH) ≤
        (d : ℝ) ^ ((V.card : ℤ) - (eH : ℤ)) * (q : ℝ) ^ (2 * eH - V.card) ∧
      (d : ℝ) ^ ((V.card : ℤ) - (eH : ℤ)) * (q : ℝ) ^ (2 * eH - V.card) ≤ (q : ℝ) ^ eH) ∧
    (let f : ℕ → ℕ → ℝ := fun p l => ∏ i ∈ Finset.range p, (1 / ((l - 2 * i - 1 : ℕ) : ℝ));
      (∀ p l : ℕ, 2 * p ≤ l → 0 < f p l) ∧
      (∀ p l : ℕ, 2 * (p + 1) ≤ l → f (p + 1) l = f p l / ((l - 2 * p - 1 : ℕ) : ℝ)) ∧
      (∀ p l l1 : ℕ, 2 * p ≤ l → l ≤ l1 → f p l1 ≤ f p l)) ∧
    (∀ k : ℕ, 1 ≤ k →
      (Nat.factorial k : ℝ) ≤ (k : ℝ) ^ k ∧
      (k : ℝ) ^ k ≤ Real.exp (k : ℝ) * (Nat.factorial k : ℝ))) := by
  have step (q j : ℕ) (hj : 1 ≤ j) : (q+1).descFactorial j ≤ (q+1)*q^(j-1) := by
    cases j with
    | zero => omega
    | succ i =>
      rw [Nat.succ_descFactorial_succ,Nat.add_sub_cancel]
      exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow q i)
  refine ⟨step,?_,?_,?_⟩
  · intro q e V g hq hg h he d
    have pd : 0 < (d:ℝ) := by unfold d;positivity
    have b : (∏ x ∈ V, ((d.descFactorial (g x)):ℝ)) ≤
        ∏ x ∈ V, ((d:ℝ)*(q:ℝ)^(g x-1)) := by
      refine prod_le_prod₀ (fun _ _ => by positivity) fun x hx => ?_
      exact_mod_cast (show d.descFactorial (g x) ≤ d*q^(g x-1) from step q _ (hg x hx))
    rw [prod_mul_distrib,prod_const,prod_pow_eq_pow_sum,sum_tsub_distrib _ hg,
      ← h, sum_const,smul_eq_mul,mul_one] at b
    rw [zpow_sub₀ pd.ne',zpow_natCast,zpow_natCast,div_mul_eq_mul_div]
    refine ⟨div_le_div_of_nonneg_right b (by positivity),?_⟩
    rw [div_le_iff₀ (by positivity),show 2*e-V.card=e+(e-V.card) by omega,pow_add]
    have a : (q:ℝ)^(e-V.card) ≤ (d:ℝ)^(e-V.card) := by
      apply pow_le_pow_left₀ (by positivity)
      unfold d
      exact_mod_cast Nat.le_succ q
    calc
      _ ≤ (d:ℝ)^V.card * ((q:ℝ)^e * (d:ℝ)^(e-V.card)) := by gcongr
      _ = _ := by rw [mul_left_comm,← pow_add,Nat.add_sub_of_le he]
  · intro f
    refine ⟨?_,?_,?_⟩
    · intro p l h
      refine prod_pos fun i hi => ?_
      have le := mem_range.mp hi
      have : 0 < l-2*i-1 := by omega
      positivity
    · intro p l _
      unfold f
      rw [prod_range_succ,mul_one_div]
    · intro p l t h e
      refine prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_
      have le := mem_range.mp hi
      have a : 0 < l-2*i-1 := by omega
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show l-2*i-1 ≤ t-2*i-1 by omega))
  · intro k _
    exact ⟨by exact_mod_cast Nat.factorial_le_pow k,
      (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp k (by positivity) k)⟩
