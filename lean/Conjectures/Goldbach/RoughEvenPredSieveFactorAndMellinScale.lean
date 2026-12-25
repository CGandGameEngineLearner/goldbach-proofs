import Mathlib

open Finset

theorem Conjectures.Goldbach.RoughEvenPredSieveFactorAndMellinScale : (by
  classical
  exact
    (∀ (P : Finset ℕ) (p : ℕ) (q0 : ℝ), (∀ r ∈ P, Nat.Prime r) → p ∈ P → 0 ≤ q0 →
      let Z : Finset ℕ → ℝ := fun S => ∏ r ∈ S, (1 + q0 / ((r : ℝ) - 1))
      let dZ : Finset ℕ → ℝ := fun S =>
        ∑ r ∈ S, (1 / ((r : ℝ) - 1)) * ∏ r2 ∈ S.erase r, (1 + q0 / ((r2 : ℝ) - 1))
      let Q : Finset ℕ := P.erase p
      (Z Q + q0 * dZ Q) / ((p : ℝ) - 1) =
        Z Q * (1 + q0 * (∑ r ∈ Q, (1 : ℝ) / ((r : ℝ) - 1 + q0))) / ((p : ℝ) - 1) ∧
      Z Q * (1 + q0 * (∑ r ∈ Q, (1 : ℝ) / ((r : ℝ) - 1 + q0))) / ((p : ℝ) - 1) ≤
        Z P * (1 + q0 * (∑ r ∈ Q, (1 : ℝ) / ((r : ℝ) - 1 + q0))) / ((p : ℝ) - 1)) ∧
    (∀ P R F : ℝ, 0 < P → 0 < R → 0 < F →
      (1 / F) * Real.sqrt ((P + F ^ 2) * (R + F ^ 2) * P * R) ≤
        P * R * (1 / F + 1 / Real.sqrt P + 1 / Real.sqrt R + F / Real.sqrt (P * R))) ∧
    (∀ (D : ℕ) (M1 M2 D1 : ℝ), 0 ≤ M1 → 0 ≤ M2 → 0 ≤ D1 →
      (∑ d ∈ Finset.Icc 1 D, ((d.divisors.card : ℝ) ^ 2) * (M1 + M2 + D1 * (d : ℝ))) ≤
        (M1 + M2 + D1 * (D : ℝ)) * (∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ) ^ 2)) ∧
    (∀ (P : Finset ℕ) (hne : P.Nonempty), (∀ p ∈ P, 1 ≤ p) →
      let V : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
      (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2 * V ^ 2)) ≤ 1 / (((P.min' hne : ℕ) : ℝ) * V))) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro P p q hr hp hq Z dZ Q
    have pos (r) (h : r ∈ P) : 0 < (r:ℝ)-1 := by
      exact sub_pos.mpr (by exact_mod_cast (hr r h).one_lt)
    have inc (r) (h : r ∈ P) : 1 ≤ 1 + q/((r:ℝ)-1) :=
      le_add_of_nonneg_right (div_nonneg hq (pos r h).le)
    have hQP : Q ⊆ P := erase_subset _ _
    have d : dZ Q = Z Q * ∑ r ∈ Q, 1 / ((r:ℝ)-1+q) := by
      rw [mul_sum]
      refine sum_congr rfl fun r h => ?_
      have t := pos r (hQP h)
      have u := add_pos_of_pos_of_nonneg t hq
      unfold Z
      rw [← mul_prod_erase Q _ h]
      field_simp
      <;> ring
    constructor
    · rw [d]; ring
    · have z : Z Q ≤ Z P := by
        have f : Z P = (1 + q / ((p:ℝ)-1)) * Z Q := (mul_prod_erase _ _ hp).symm
        rw [f]
        exact le_mul_of_one_le_left (prod_nonneg fun r h => zero_le_one.trans (inc r (hQP h))) (inc p hp)
      have b : 0 ≤ ∑ r ∈ Q, (1:ℝ) / ((r:ℝ)-1+q) :=
        sum_nonneg fun r h => by have := pos r (hQP h); positivity
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right z (by positivity)) (pos p hp).le
  · intro P R F hp hr hf
    have root (x : ℝ) (h : 0 < x) : Real.sqrt (x+F^2) ≤ Real.sqrt x+F :=
      (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith [Real.sq_sqrt h.le, mul_nonneg (Real.sqrt_nonneg x) hf.le]⟩
    simp only [Real.sqrt_mul (by positivity : (0:ℝ) ≤ P),
      Real.sqrt_mul (by positivity : 0 ≤ P+F^2),
      Real.sqrt_mul (by positivity : 0 ≤ (P+F^2)*(R+F^2)),
      Real.sqrt_mul (by positivity : 0 ≤ (P+F^2)*(R+F^2)*P)]
    calc
      _ ≤ 1/F * (((Real.sqrt P+F)*(Real.sqrt R+F))*Real.sqrt P*Real.sqrt R) := by
        gcongr <;> apply root <;> assumption
      _ = _ := by
        have a := Real.sqrt_pos.mpr hp
        have b := Real.sqrt_pos.mpr hr
        conv_rhs =>
          lhs
          rw [← Real.sq_sqrt hp.le,← Real.sq_sqrt hr.le]
        field_simp
        <;> ring
  · intro D a b c ha hb hc
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    rw [mul_comm (a+b+c*(D:ℝ))]
    have := (mem_Icc.mp hd).2
    gcongr
  · intro P h g V
    have pos (p) (hp : p ∈ P) : 0 < (p:ℝ) := by exact_mod_cast g p hp
    have hv : 0 < V := sum_pos (fun p hp => one_div_pos.mpr (pos p hp)) h
    have hm := pos _ (min'_mem P h)
    calc
      _ ≤ ∑ p ∈ P, (1 / (p:ℝ)) / ((P.min' h:ℝ)*V^2) := by
        refine sum_le_sum fun p hp => ?_
        have := pos p hp
        field_simp
        exact_mod_cast P.min'_le p hp
      _ = _ := by
        rw [← sum_div]
        change V / _ = _
        field_simp
