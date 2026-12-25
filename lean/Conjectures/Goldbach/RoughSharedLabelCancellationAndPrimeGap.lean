import Mathlib

open Finset Filter

theorem Conjectures.Goldbach.RoughSharedLabelCancellationAndPrimeGap : (by
  classical
  exact
    ((∀ D R w w1 C : ℕ, 1 ≤ D → 1 ≤ R → D * R * w1 = D * R * w + D * R * D * C → w1 = w + D * C) ∧
      (∀ (D R w M : ℕ) (Pact : Finset ℕ),
        (∀ p ∈ Pact, Nat.Prime p) → (∀ p ∈ Pact, p ∣ D * R → ¬ p ∣ w) →
        let t : ℕ := (Pact.filter (fun p : ℕ => p ∣ D * R)).card
        ((Pact.filter (fun p : ℕ => p ∣ D * R * w)).card : ℤ) - (M : ℤ) =
          ((Pact.filter (fun p : ℕ => p ∣ w)).card : ℤ) - ((M : ℤ) - (t : ℤ)))) ∧
    (∀ (S : Finset ℕ) (W Z F : ℕ → ℝ), (∀ u ∈ S, 0 ≤ W u) →
      |∑ u ∈ S, W u * Z u * F u| ≤
        Real.sqrt (∑ u ∈ S, W u * (Z u) ^ 2) * Real.sqrt (∑ u ∈ S, W u * (F u) ^ 2)) ∧
    (∀ E C₁ C₂ c₀ : ℝ, 0 ≤ E → 0 ≤ C₁ → 0 ≤ C₂ → 0 < c₀ →
      (∀ h : ℕ, 1 ≤ h → Even h → ∀ b : ℕ, 1 ≤ b →
        E ≤ C₁ * ((4 * (h : ℝ) + 3) / c₀) * Real.exp (-(h : ℝ)) + C₂ / Real.sqrt (b : ℝ)) →
      E = 0) ∧
    (∀ a L : ℝ, 0 < L →
      Real.log (Real.log (Real.exp (2 * L ^ a))) - Real.log (Real.log (Real.exp (L ^ a))) = Real.log 2)) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro D R w v C hd hr e
    apply Nat.eq_of_mul_eq_mul_left (show 0 < D*R by positivity)
    rw [e,mul_add,mul_assoc (D*R) D C]
  · intro D R w M S hp hn t
    have e : S.filter (fun p => p ∣ D*R*w) =
        (S.filter fun p => p ∣ D*R) ∪ (S.filter fun p => p ∣ w) := by
      ext p
      by_cases h : p ∈ S
      · simp [h,(hp p h).dvd_mul]
      · simp [h]
    have d : Disjoint (S.filter fun p => p ∣ D*R) (S.filter fun p => p ∣ w) := by
      exact disjoint_left.mpr fun i hi hj =>
        hn i (mem_filter.mp hi).1 (mem_filter.mp hi).2 (mem_filter.mp hj).2
    rw [e,card_union_of_disjoint d]
    unfold t
    omega
  · intro S W Z F hw
    let f (g : ℕ → ℝ) := fun i => Real.sqrt (W i) * |g i|
    have eq (g : ℕ → ℝ) : (∑ i ∈ S, (f g i)^2) = ∑ i ∈ S, W i * g i ^2 := by
      apply sum_congr rfl
      intro i hi
      simp only [f,mul_pow,Real.sq_sqrt (hw i hi),sq_abs]
    rw [← eq Z, ← eq F]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (Real.sum_mul_le_sqrt_mul_sqrt S (f Z) (f F)))
    apply sum_le_sum
    intro i hi
    simp only [f,abs_mul,abs_of_nonneg (hw i hi)]
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (hw i hi),mul_assoc]
  · intro E A B c he _ _ hc bound
    have g : Tendsto (fun n : ℕ => ((n*2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (show Tendsto (fun n : ℕ => n*2) atTop atTop from tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by omega) tendsto_id)
    have l := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp g
    have r := Real.tendsto_exp_neg_atTop_nhds_zero.comp g
    have s := (Real.tendsto_sqrt_atTop.comp g).inv_tendsto_atTop
    have lim := (((l.const_mul 4).add (r.const_mul 3)).const_mul (A/c)).add (s.const_mul B)
    simp only [mul_zero,add_zero,Function.comp_def,pow_one] at lim
    refine le_antisymm (ge_of_tendsto lim ?_) he
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply le_trans (bound (n*2) (by omega) (by simp) (n*2) (by omega))
    exact le_of_eq (by simp only [Pi.inv_apply]; ring)
  · intro a L h
    rw [Real.log_exp,Real.log_exp,Real.log_mul (by norm_num) (by positivity)]
    ring
