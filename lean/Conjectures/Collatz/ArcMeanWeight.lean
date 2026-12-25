import Mathlib

theorem Conjectures.Collatz.ArcMeanWeight : (by
  classical
  exact (∀ (K : ℕ) (a : ℕ → ℕ) (α : ℝ), 0 < K →
      (15849 : ℝ) / 10000 ≤ α → α ≤ (15850 : ℝ) / 10000 →
      (∀ i : ℕ, i < K → 0 < a i) → a (K - 1) = 1 →
      (∑ i ∈ Finset.range K, (a i : ℝ)) ≤ (α + 1 / 1000) * K →
      let E := ∑ i ∈ Finset.range K, (a i - 2);
      let D := (3 * α - (∑ i ∈ Finset.range K, max ((a i : ℝ) - α) 0) / K) / 4;
      (100 * E ≤ K → 1 + (6 : ℝ) / 10000000 < 888 / 1000 * D) ∧
      (50 * E ≤ K → 1 + (6 : ℝ) / 10000000 < 89 / 100 * D))) := by
  intro K a α hK hlo hhi hp _ hs
  dsimp only
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have av : (∑ i ∈ Finset.range K, (a i:ℝ)) ≤ (1586:ℝ)/1000*K :=
    hs.trans (mul_le_mul_of_nonneg_right (by linarith) hk.le)
  have point (i:ℕ) (hi:i ∈ Finset.range K) :
      max ((a i:ℝ)-α) 0 ≤ 4151/10000*((a i:ℝ)-1) + 585/1000*((a i-2:ℕ):ℝ) := by
    have ha := hp i (Finset.mem_range.mp hi)
    by_cases one:a i=1
    · rw [one]
      norm_num
      linarith
    have big : 2 ≤ a i := by omega
    have ge : (2:ℝ) ≤ (a i:ℝ) := by exact_mod_cast big
    rw [Nat.cast_sub big]
    push_cast
    exact max_le (by linarith) (by linarith)
  have z := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_sub_distrib] at z
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at z
  constructor
  · intro h
    have e : 100 * (∑ i ∈ Finset.range K, ((a i-2:ℕ):ℝ)) ≤ (K:ℝ) := by exact_mod_cast h
    have t : (∑ i ∈ Finset.range K, max ((a i:ℝ)-α) 0) / K ≤ 2491/10000 :=
      (div_le_iff₀ hk).mpr (by linarith)
    linarith
  · intro h
    have e : 50 * (∑ i ∈ Finset.range K, ((a i-2:ℕ):ℝ)) ≤ (K:ℝ) := by exact_mod_cast h
    have t : (∑ i ∈ Finset.range K, max ((a i:ℝ)-α) 0) / K ≤ 255/1000 :=
      (div_le_iff₀ hk).mpr (by linarith)
    linarith
