import Mathlib

theorem Conjectures.Tfc.SharedPohozaevMomentRecovery :
  (by
    classical
    exact ∀ (n α p q A B D E : ℝ), 0 < n → 0 < α → 0 < p → 2 < q →
      D = A + B →
      n * (A / 2 + B / q) = (n + α) * D / (2*p) →
      E = A / 2 + B / q - D / (2*p) →
      D = 2*n*p*E/α ∧
      A = ((n+α)*q-2*n*p)*D/(n*p*(q-2)) ∧
      B = q*(n*p-(n+α))*D/(n*p*(q-2))) := by
  intro n α p q A B D E hn ha hp hq hN hP hE
  have hq0 : 0 < q := by linarith
  have hdiff : 0 < q-2 := by linarith
  have hid := hP
  field_simp [hp.ne', hq0.ne'] at hid
  have henergy := hE
  field_simp [hp.ne', hq0.ne'] at henergy
  have hA : n*p*(q-2)*A = ((n+α)*q-2*n*p)*D := by
    linear_combination hid + 2*n*p*hN
  have hB : n*p*(q-2)*B = q*(n*p-(n+α))*D := by
    linear_combination -hA - (n*p*(q-2))*hN
  constructor
  · apply (eq_div_iff ha.ne').2
    apply mul_left_cancel₀ hq0.ne'
    linear_combination -hid - n*henergy
  · exact ⟨(eq_div_iff (mul_ne_zero (mul_ne_zero hn.ne' hp.ne') hdiff.ne')).2
            (by linear_combination hA),
          (eq_div_iff (mul_ne_zero (mul_ne_zero hn.ne' hp.ne') hdiff.ne')).2
            (by linear_combination hB)⟩

#print axioms Conjectures.Tfc.SharedPohozaevMomentRecovery
