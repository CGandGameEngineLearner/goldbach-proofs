import Mathlib

theorem Conjectures.Cuts.Refutef2611b866666737fafb46025 : ¬ (letI := Classical.propDecidable;
(∀ (N n : ℕ), 2 ≤ N → 1 ≤ n →
  ∀ (S : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ S, Nat.Prime p ∧ p ∣ N) →
    (∀ p ∈ S, 1 ≤ e p ∧ e p ∣ n) →
    S.sum (fun p => (1 - 1 / (e p : ℝ) + (padicValNat p (e p) : ℝ)) * Real.log (p : ℝ)) ≤
      Real.log (N : ℝ) + Real.log (n : ℝ)) ∧
(∀ (N X : ℕ), 2 ≤ N → 2 ≤ X →
  ∀ (C Cpow : ℕ → Prop),
    (∀ p : ℕ, Nat.Prime p → (Cpow p ↔ C p)) →
    ∀ (t : ℕ), t = X ∨ t = 2 * X →
      let ψC : ℝ := (Finset.range (t + 1)).sum (fun m =>
        if ∃ p k : ℕ, Nat.Prime p ∧ 1 ≤ k ∧ m = p ^ k ∧ Cpow m
        then Real.log (m.minFac : ℝ) else 0)
      let θNC : ℝ := (Finset.range (t + 1)).sum (fun q =>
        if Nat.Prime q ∧ ¬ q ∣ N ∧ C q then Real.log (q : ℝ) else 0)
      0 ≤ ψC - θNC ∧
      ψC - θNC ≤ Real.sqrt (t : ℝ) * Real.log (t : ℝ) + Real.log (N : ℝ) ∧
      ψC - θNC ≤ 2 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ)) + Real.log (N : ℝ)) ∧
(∀ (N n X : ℕ), 2 ≤ N → 1 ≤ n → 2 ≤ X →
  let B : ℝ := Real.log (2 * (N : ℝ) * (X : ℝ))
  (1000 * (n : ℝ)) ^ 2 * B ^ 4 ≤ (X : ℝ) →
  n ≤ X ∧
  Real.log (N : ℝ) + Real.log (n : ℝ) ≤ B ∧
  Real.sqrt (2 * (X : ℝ)) *
    ((B / (2 * Real.pi) + 2) * ((n : ℝ) * B) + (B ^ 2 / (8 * Real.pi) + 2) * (n : ℝ)) +
    (n : ℝ) * (2 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ)) + Real.log (N : ℝ)) ≤
    100 * (n : ℝ) * Real.sqrt (X : ℝ) * B ^ 2 ∧
  ∀ (δ : ℝ), 1 / (n : ℝ) ≤ δ →
    ∀ (C Cpow : ℕ → Prop),
      (∀ p : ℕ, Nat.Prime p → (Cpow p ↔ C p)) →
      ∀ (t : ℕ), t = X ∨ t = 2 * X →
        let ψC : ℝ := (Finset.range (t + 1)).sum (fun m =>
          if ∃ p k : ℕ, Nat.Prime p ∧ 1 ≤ k ∧ m = p ^ k ∧ Cpow m
          then Real.log (m.minFac : ℝ) else 0)
        let θNC : ℝ := (Finset.range (t + 1)).sum (fun q =>
          if Nat.Prime q ∧ ¬ q ∣ N ∧ C q then Real.log (q : ℝ) else 0)
        |ψC - δ * (t : ℝ)| ≤
          Real.sqrt (2 * (X : ℝ)) *
            ((B / (2 * Real.pi) + 2) * ((n : ℝ) * B) + (B ^ 2 / (8 * Real.pi) + 2) * (n : ℝ)) →
        |θNC / δ - (t : ℝ)| ≤ 100 * (n : ℝ) * Real.sqrt (X : ℝ) * B ^ 2)) := by
  intro h
  let n : ℕ := 2^32
  let X : ℕ := 2^128
  let B := Real.log (2 * (↑(2:ℕ):ℝ) * X)
  have hb : 0 ≤ B := Real.log_nonneg (by norm_num [X])
  have hB : B ≤ 130 := by
    have e : 2 * (↑(2:ℕ):ℝ) * X = (2:ℝ)^130 := by norm_num [X]
    unfold B
    rw [e,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ : (1000*(n:ℝ))^2 * B^4 ≤ (X:ℝ) := by
    apply le_trans (b := (1000*(n:ℝ))^2 * 130^4)
    · gcongr
    norm_num [X,n]
  have b := (h.2.2 2 n X le_rfl (by norm_num [n]) (by norm_num [X]) h₁).2.2.2
  have a := b (1 / (n:ℝ)) le_rfl (fun _ => False) (fun _ => False)
    (fun _ _ => Iff.rfl) X (Or.inl rfl)
  simp only [and_false,exists_false,ite_false,Finset.sum_const_zero,zero_div,zero_sub,
    abs_neg, Nat.abs_cast,abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ) * X)] at a
  have big : (↑(X:ℕ):ℝ) ≤ 100 * (n:ℝ) * Real.sqrt X * B^2 := by
    apply a
    apply le_trans (b := ((2:ℝ)^64) * (0 + 2*n))
    · norm_num [X,n]
    have hs : (2:ℝ)^64 ≤ Real.sqrt (2 * X) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      norm_num [X]
    apply mul_le_mul hs _ (by positivity) (by positivity)
    exact add_le_add (by positivity) (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by positivity))
  have hs : Real.sqrt X ≤ (2:ℝ)^64 := by
    rw [Real.sqrt_le_iff]
    norm_num [X]
  have small : 100 * (n:ℝ) * Real.sqrt X * B^2 < (X:ℝ) := by
    apply lt_of_le_of_lt (b := 100 * (n:ℝ) * (2:ℝ)^64 * 130^2)
    · gcongr
    norm_num [X,n]
  exact small.not_ge big
