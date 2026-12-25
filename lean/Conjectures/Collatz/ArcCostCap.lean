import Mathlib

theorem Conjectures.Collatz.ArcCostCap : (by
  classical
  exact (let seg : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun n x a =>
      (∀ i : ℕ, i ≤ n → x i % 2 = 1) ∧
      (∀ i : ℕ, i < n → 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    let arc : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun K x a =>
      0 < K ∧ seg (K - 1) x a ∧ Set.InjOn x (Set.Iio K);
    let E : ℕ → (ℕ → ℕ) → ℕ := fun K a => ∑ i ∈ Finset.range (K - 1), (a i - 2);
    let b : ℕ → (ℕ → ℕ) → ℕ := fun K a =>
      ((Finset.range (K - 1)).filter fun i => 3 ≤ a i).card;
    ∀ (K : ℕ) (x a : ℕ → ℕ) (m M : ℕ), arc K x a →
      0 < m → (∀ i : ℕ, i < K → m ≤ x i ∧ x i ≤ M) →
      2 ^ E K a * m ^ b K a ≤ M ^ b K a)) := by
  classical
  dsimp only
  intro K x a m M hK hm hbounds
  rcases hK with ⟨hKpos, hseg, hinj⟩
  rcases hseg with ⟨hodd, hrec⟩
  let S := (Finset.range (K - 1)).filter (fun i => 3 ≤ a i)
  have hE_eq : (∑ i ∈ Finset.range (K - 1), (a i - 2)) = ∑ i ∈ S, (a i - 2) := by
    dsimp [S]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h3 : 3 ≤ a i
    · simp [h3]
    · have hle : a i ≤ 2 := by omega
      simp [h3, Nat.sub_eq_zero_of_le hle]
  have hstep : ∀ i ∈ S, 2 ^ (a i - 2) * x (i + 1) ≤ x i := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_range] at hi
    rcases hi with ⟨hilt, ha3⟩
    rcases hrec i hilt with ⟨ha_pos, heq⟩
    have hiK : i < K := by omega
    have h1xi : 1 ≤ x i := by have := (hbounds i hiK).1; omega
    have hupper : 3 * x i + 1 ≤ 4 * x i := by nlinarith
    have hpow : 2 ^ a i = 4 * 2 ^ (a i - 2) := by
      have hsplit : a i = (a i - 2) + 2 := by omega
      rw [hsplit, pow_add]
      norm_num
      ring
    have hmul : 4 * (2 ^ (a i - 2) * x (i + 1)) ≤ 4 * x i := by
      calc
        4 * (2 ^ (a i - 2) * x (i + 1)) = 2 ^ a i * x (i + 1) := by rw [hpow]; ring
        _ = 3 * x i + 1 := heq
        _ ≤ 4 * x i := hupper
    exact Nat.le_of_mul_le_mul_left hmul (by norm_num : 0 < 4)
  have hprod_step : (∏ i ∈ S, (2 ^ (a i - 2) * x (i + 1))) ≤ (∏ i ∈ S, x i) := by
    exact Finset.prod_le_prod (fun i hi => hstep i hi)
  have hlower : m ^ S.card ≤ ∏ i ∈ S, x (i + 1) := by
    have h' : (∏ i ∈ S, m) ≤ ∏ i ∈ S, x (i + 1) := by
      apply Finset.prod_le_prod
      intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_range] at hi
      have hi1K : i + 1 < K := by omega
      exact (hbounds (i + 1) hi1K).1
    simpa [Finset.prod_const] using h'
  have hupper : (∏ i ∈ S, x i) ≤ M ^ S.card := by
    have h' : (∏ i ∈ S, x i) ≤ ∏ i ∈ S, M := by
      apply Finset.prod_le_prod
      intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_range] at hi
      have hiK : i < K := by omega
      exact (hbounds i hiK).2
    simpa [Finset.prod_const] using h'
  have hprod_all : 2 ^ (∑ i ∈ S, (a i - 2)) * m ^ S.card ≤ M ^ S.card := by
    have h1 : 2 ^ (∑ i ∈ S, (a i - 2)) * (∏ i ∈ S, x (i + 1)) ≤ (∏ i ∈ S, x i) := by
      calc
        2 ^ (∑ i ∈ S, (a i - 2)) * (∏ i ∈ S, x (i + 1))
            = ∏ i ∈ S, (2 ^ (a i - 2) * x (i + 1)) := by
              rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib]
        _ ≤ ∏ i ∈ S, x i := hprod_step
    exact le_trans (Nat.mul_le_mul_left _ hlower) (le_trans h1 hupper)
  simpa [hE_eq, S] using hprod_all
