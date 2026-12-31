import Mathlib

theorem Conjectures.EdgePublic.GeoHexagonSlipGauge : (by
  classical
  exact (let u := fun t : ℝ => (Real.cos t:ℂ)+Complex.I*(Real.sin t:ℂ)
let d := fun i : Fin 6 => u ((i.val:ℝ)*Real.pi/3)
∀ t : ℝ, 0 ≤ t → t ≤ Real.pi/6 →
 let ok := fun a : Fin 6 → ℝ => (∀ i, 0 ≤ a i) ∧ (∑ i, (a i:ℂ)*d i) = u t
 let H := Real.cos (Real.pi/6-t)/Real.cos (Real.pi/6)
 (∀ a, ok a → H ≤ ∑ i, a i) ∧
 ∃ a, ok a ∧ (∑ i, a i) = H ∧ ∀ i : Fin 6, 2 ≤ i.val → a i = 0)) := by
  classical
  intro u d t ht ht' ok H
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hc : 0 < Real.cos (Real.pi/6) := by rw [Real.cos_pi_div_six]; positivity
  constructor
  · rintro a ⟨ha, eq⟩
    have e := congrArg Complex.re eq
    have f := congrArg Complex.im eq
    simp [Complex.re_sum,Complex.im_sum,d,u,-Complex.ofReal_cos,-Complex.ofReal_sin] at e f
    apply (div_le_iff₀ hc).mpr
    rw [Real.cos_sub, mul_comm (Real.cos _), mul_comm (Real.sin _), ← e, ← f,
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_assoc,mul_assoc,← mul_add,← Real.cos_sub]
    apply mul_le_mul_of_nonneg_left _ (ha i)
    fin_cases i <;> norm_num
    · rw [show Real.pi / 3 - Real.pi / 6 = Real.pi/6 by ring,Real.cos_pi_div_six]
    · rw [show 2 * Real.pi / 3 - Real.pi / 6 = Real.pi/2 by ring, Real.cos_pi_div_two]
      positivity
    · positivity
    · rw [show 4 * Real.pi / 3 - Real.pi / 6 = Real.pi/6 + Real.pi by ring, Real.cos_add_pi]
      linarith
    · rw [show 5 * Real.pi / 3 - Real.pi / 6 = 2 * Real.pi - Real.pi/2 by ring,
        Real.cos_two_pi_sub, Real.cos_pi_div_two]
      positivity
  · have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith [Real.pi_pos])
    have hsub := Real.sin_nonneg_of_nonneg_of_le_pi
      (show 0 ≤ Real.pi/3-t by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [Real.sin_sub,Real.sin_pi_div_three,Real.cos_pi_div_three] at hsub
    have h0 : 0 ≤ Real.cos t - Real.sin t / Real.sqrt 3 := by
      rw [sub_nonneg, div_le_iff₀ h3]
      linarith
    let a : Fin 6 → ℝ := ![Real.cos t - Real.sin t / Real.sqrt 3,
      2 * Real.sin t / Real.sqrt 3,0,0,0,0]
    refine ⟨a,⟨?_,?_⟩,?_,?_⟩
    · intro i
      fin_cases i <;> first | exact h0 | exact div_nonneg (mul_nonneg (by norm_num) hs) h3.le | exact le_rfl
    · apply Complex.ext <;>
        norm_num [a,d,u,-Complex.ofReal_cos,-Complex.ofReal_sin,Fin.sum_univ_succ,Real.cos_pi_div_three,Real.sin_pi_div_three] <;>
        field_simp
      ring
    · norm_num [a,H,Fin.sum_univ_succ,Real.cos_sub,Real.cos_pi_div_six,Real.sin_pi_div_six]
      field_simp
      ring
    · intro i hi
      fin_cases i <;> norm_num [a] at *
