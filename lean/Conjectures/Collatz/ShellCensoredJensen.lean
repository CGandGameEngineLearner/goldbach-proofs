import Mathlib

open Finset

private lemma two_tangent (a x : ℝ) :
    (2 : ℝ) ^ a + (2 : ℝ) ^ a * Real.log 2 * (x - a) ≤ (2 : ℝ) ^ x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log 2 * (x - a)))
    (show 0 ≤ (2 : ℝ) ^ a by positivity)
  rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    show a + (x - a) = x by ring] at h
  linarith only [h]

/-- Sum a common supporting line, using only a lower bound on the first moment. -/
private lemma sum_tangent (I : Finset ℕ) (p X : ℕ → ℕ → ℝ)
    (hp : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ p i j)
    (L : ℝ) (hL : L ≤ ∑ i ∈ I, ∑ j ∈ I, p i j * X i j) (a : ℝ) :
    let P := ∑ i ∈ I, ∑ j ∈ I, p i j
    P * (2 : ℝ) ^ a + (2 : ℝ) ^ a * Real.log 2 * (L - P * a) ≤
      ∑ i ∈ I, ∑ j ∈ I, p i j * (2 : ℝ) ^ X i j := by
  intro P
  have hs : 0 ≤ (2 : ℝ) ^ a * Real.log 2 :=
    mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  refine le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub hL le_rfl) hs)) ?_
  simp only [P, sum_mul, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  linarith only [mul_le_mul_of_nonneg_left (two_tangent a (X i j)) (hp i hi j hj)]

/-- For the second bound the tangent at -B / T has slope at most one.
Its value at C therefore costs at most 1 + C per unit of missing mass. -/
private lemma complete_mass {T P U B C : ℝ} (hP : 0 ≤ P) (hPT : P ≤ T)
    (hU : 0 ≤ U) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ht : ∀ a : ℝ, P * (2 : ℝ) ^ a + (2 : ℝ) ^ a * Real.log 2 *
      (-(B + C * (T - P)) - P * a) ≤ U) :
    P * (2 : ℝ) ^ (-(B + C * (T - P)) / P) ≤ U ∧
    T * (2 : ℝ) ^ (-B / T) ≤ U + (1 + C) * (T - P) := by
  constructor
  · by_cases h : P = 0
    · simpa only [h, zero_mul] using hU
    simpa only [mul_div_cancel₀ _ h, sub_self, mul_zero, add_zero] using
      ht (-(B + C * (T - P)) / P)
  by_cases h : T = 0
  · rw [h, zero_mul]
    exact add_nonneg hU (mul_nonneg (by positivity) (sub_nonneg.mpr (h ▸ hPT)))
  let a := -B / T
  have ha : a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB) (hP.trans hPT)
  have hTa : T * a = -B := mul_div_cancel₀ _ h
  have hlog : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs : (2 : ℝ) ^ a * Real.log 2 ≤ 1 :=
    (mul_le_of_le_one_left (Real.log_nonneg (by norm_num))
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ha)).trans hlog
  have hzero := two_tangent a 0
  rw [Real.rpow_zero] at hzero
  have hcost : (2 : ℝ) ^ a + (2 : ℝ) ^ a * Real.log 2 * (C - a) ≤ 1 + C := by
    linarith only [hzero, mul_le_mul_of_nonneg_right hs hC]
  have hmiss := mul_le_mul_of_nonneg_right hcost (sub_nonneg.mpr hPT)
  linear_combination ht a + hmiss + ((2 : ℝ) ^ a * Real.log 2) * hTa

/-- Charge each row by its height and each column by its distance from the ceiling.
Outside S the column charge vanishes, so the combined charge is at most N times T. -/
private lemma capacity_bound (I S : Finset ℕ) (v h : ℕ → ℝ) (p : ℕ → ℕ → ℝ)
    (N : ℝ) (hSI : S ⊆ I)
    (hv : ∀ i ∈ I, 0 ≤ v i ∧ 0 ≤ h i ∧ h i ≤ N ∧ (i ∉ S → h i = N))
    (hr : ∀ i ∈ I, (∑ j ∈ I, p i j) ≤ (if i ∈ S then v i else 0))
    (hc : ∀ j ∈ I, (∑ i ∈ I, p i j) ≤ v j) :
    let T := ∑ i ∈ S, v i
    let P := ∑ i ∈ I, ∑ j ∈ I, p i j
    P ≤ T ∧ -(N * (T - P)) ≤ ∑ i ∈ I, ∑ j ∈ I, p i j * (h j - h i) := by
  intro T P
  have hsum : (∑ i ∈ I, if i ∈ S then v i else 0) = T := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hSI]
  refine ⟨(sum_le_sum hr).trans_eq hsum, ?_⟩
  have hrow (i : ℕ) (hi : i ∈ I) :=
    mul_le_mul_of_nonneg_right (hr i hi) (hv i hi).2.1
  have hcol (i : ℕ) (hi : i ∈ I) :=
    mul_le_mul_of_nonneg_right (hc i hi) (sub_nonneg.mpr (hv i hi).2.2.1)
  have he (i : ℕ) (hi : i ∈ I) :
      v i * (N - h i) = (if i ∈ S then v i else 0) * (N - h i) := by
    by_cases hs : i ∈ S
    · simp [hs]
    simp [(hv i hi).2.2.2 hs]
  have hcap (i : ℕ) (hi : i ∈ I) :
      (∑ j ∈ I, p i j) * h i + (∑ j ∈ I, p j i) * (N - h i) ≤
        (if i ∈ S then v i else 0) * N := by
    linarith only [hrow i hi, hcol i hi, he i hi]
  have hbound := sum_le_sum hcap
  simp only [sum_add_distrib, mul_sub, sum_sub_distrib, ← sum_mul, hsum] at hbound
  simp only [mul_sub, sum_sub_distrib]
  rw [sum_comm]
  simp only [← sum_mul]
  rw [sum_comm (f := fun i j => p j i)] at hbound
  linarith only [hbound]

theorem Conjectures.Collatz.ShellCensoredJensen : (by
  classical
  exact (∀ (I S : Finset ℕ) (v h : ℕ → ℝ) (p D : ℕ → ℕ → ℝ) (N c B : ℝ),
      S ⊆ I → 0 ≤ N → 0 ≤ c → 0 ≤ B →
      (∀ i ∈ I, 0 ≤ v i ∧ 0 ≤ h i ∧ h i ≤ N ∧ (i ∉ S → h i = N)) →
      (∀ i ∈ I, ∀ j ∈ I, 0 ≤ p i j) →
      (∀ i ∈ I, (∑ j ∈ I, p i j) ≤ (if i ∈ S then v i else 0)) →
      (∀ j ∈ I, (∑ i ∈ I, p i j) ≤ v j) →
      (∑ i ∈ I, ∑ j ∈ I, p i j * D i j) ≤ B →
      let T := ∑ i ∈ S, v i;
      let P := ∑ i ∈ I, ∑ j ∈ I, p i j;
      let U := ∑ i ∈ I, ∑ j ∈ I, p i j * (2 : ℝ) ^ (c * (h j - h i) - D i j);
      P * (2 : ℝ) ^ (-(B + c * N * (T - P)) / P) ≤ U ∧
        T * (2 : ℝ) ^ (-B / T) ≤ U + (1 + c * N) * (T - P))) := by
  intro I S v h p D N c B hSI hN hc hB hv hp hr hcol hD T P U
  obtain ⟨hPT, hheight⟩ := capacity_bound I S v h p N hSI hv hr hcol
  have hP : 0 ≤ P := sum_nonneg fun i hi => sum_nonneg fun j hj => hp i hi j hj
  have hU : 0 ≤ U := sum_nonneg fun i hi => sum_nonneg fun j hj =>
    mul_nonneg (hp i hi j hj) (by positivity)
  apply complete_mass hP hPT hU hB (mul_nonneg hc hN)
  refine sum_tangent I p (fun i j => c * (h j - h i) - D i j) hp _ ?_
  simp only [mul_sub (p _ _) (c * _), sum_sub_distrib, mul_left_comm (p _ _) c, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hheight hc, hD]
