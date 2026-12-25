import Mathlib
set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.RoughLinnikPadicRecurrenceAndDvpConstant : (by
  classical
  exact
    (∀ k : ℕ, 2 ≤ k →
      let K : ℝ := (k * (k + 1) / 2 : ℕ)
      let eps : ℕ → ℝ := fun t => K * (1 - 1 / (k : ℝ)) ^ t
      eps 0 = K ∧
      (∀ t : ℕ, eps (t + 1) = (1 - 1 / (k : ℝ)) * eps t) ∧
      (∀ t : ℕ, eps t ≤ K * Real.exp (-(t : ℝ) / (k : ℝ))) ∧
      (∀ s es : ℝ,
        let Es : ℝ := 2 * s - K + es
        (k : ℝ) + Es + ((k : ℝ) ^ 2 - es) / (k : ℝ) =
          2 * (s + (k : ℝ)) - K + (1 - 1 / (k : ℝ)) * es) ∧
      (∀ es : ℝ, 0 ≤ es → es ≤ K → 0 < 2 * (k : ℝ) - es / (k : ℝ))) ∧
    (∀ J a b : ℝ, 0 ≤ J → 0 ≤ a → 0 ≤ b → J ≤ a * Real.sqrt J + b → J ≤ 2 * a ^ 2 + 2 * b) ∧
    (∀ k r : ℕ, 1 ≤ k → ∏ j ∈ Finset.Icc 1 k, r ^ (k - j) = r ^ (k * (k - 1) / 2)) ∧
    ((∀ θ : ℝ, 3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 ∧
      0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ)) ∧
      (∀ c : ℝ, 0 < c →
        3 / (20 * c) - 4 / (21 * c) = -(17 / (420 * c)) ∧
        3 / (20 * c) - 4 / (21 * c) < 0))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk K eps
    have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hp : 0 < (k : ℝ) := by linarith
    refine ⟨by simp [eps], ?_, ?_, ?_, ?_⟩
    · intro t
      dsimp only [eps]
      rw [pow_succ]
      ring
    · intro t
      apply mul_le_mul_of_nonneg_left _ (show 0 ≤ K by unfold K; positivity)
      rw [show -(t : ℝ) / k = (t : ℝ) * (-(1 / (k : ℝ))) by ring, Real.exp_nat_mul]
      have hn : 0 ≤ 1 - 1 / (k : ℝ) := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
      exact pow_le_pow_left₀ hn (by linarith [Real.add_one_le_exp (-(1 / (k : ℝ)))]) t
    · intro s es Es
      unfold Es
      field_simp <;> ring
    · intro es _ he
      have hb : K ≤ (k : ℝ) * (k + 1) := by
        unfold K
        exact_mod_cast Nat.div_le_self (k * (k + 1)) 2
      apply sub_pos.mpr
      apply (div_lt_iff₀ hp).mpr
      nlinarith [mul_pos hp (show 0 < (k : ℝ) - 1 by linarith)]
  · intro J a b hJ _ _ h
    nlinarith [Real.sq_sqrt hJ, sq_nonneg (a - Real.sqrt J), sq_nonneg a]
  · intro k r _
    rw [Finset.prod_pow_eq_pow_sum]
    apply congrArg (fun n : ℕ => r ^ n)
    calc
      _ = ∑ i ∈ Finset.range k, i := by
        refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ (fun _ _ => rfl)
        · simp only [Finset.mem_Icc, Finset.mem_range]; intros; omega
        · simp only [Finset.mem_Icc]; intros; omega
        · intro i hi
          rw [Finset.mem_range] at hi
          exact ⟨k-i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      _ = _ := Finset.sum_range_id k
  · intro θ
    rw [Real.cos_two_mul]
    constructor
    · ring
    · nlinarith [sq_nonneg (1 + Real.cos θ)]
  · intro c hc
    have he : 3 / (20 * c) - 4 / (21 * c) = -(17 / (420 * c)) := by
      field_simp <;> ring
    exact ⟨he, he.trans_lt (neg_neg_of_pos (by positivity))⟩
