import Mathlib

theorem Conjectures.Tfc.SharedPohozaevRestoringScale :
  (by
    classical
    exact ∀ (n α p C D : ℝ), 0 < n → 0 < α → 0 < p → 0 < C → 0 < D →
      let ratio := 2*p*n*C/((n+α)*D)
      let t := ratio^(α⁻¹)
      let P := fun s : ℝ => n*(s^n*C) - (n+α)*(s^(n+α)*D)/(2*p)
      let E := fun s : ℝ => s^n*C - s^(n+α)*D/(2*p)
      0 < t ∧ P t = 0 ∧ (∀ s : ℝ, 0 < s → P s = 0 → s = t) ∧
        E t = α/(n+α)*C*ratio^(n/α)) := by
  intro n α p C D hn ha hp hC hD
  dsimp only
  let ratio := 2*p*n*C/((n+α)*D)
  let t := ratio^(α⁻¹)
  have hratio : 0 < ratio := by dsimp [ratio]; positivity
  have ht : 0 < t := Real.rpow_pos_of_pos hratio _
  have hta : t ^ α = ratio := Real.rpow_inv_rpow hratio.le ha.ne'
  have hs : n + α ≠ 0 := (add_pos hn ha).ne'
  have fac (s : ℝ) (h : 0 < s) :
      n*(s^n*C)-(n+α)*(s^(n+α)*D)/(2*p)=0 ↔ s^α=ratio := by
    rw [Real.rpow_add h]
    have hsN := (Real.rpow_pos_of_pos h n).ne'
    change _ ↔ _ = 2*p*n*C/((n+α)*D)
    rw [eq_div_iff (mul_ne_zero hs hD.ne')]
    constructor
    · intro hP
      field_simp [hp.ne'] at hP
      apply mul_left_cancel₀ hsN
      linear_combination -hP
    · intro hP
      field_simp [hp.ne']
      linear_combination -(s^n)*hP
  have hP := (fac t ht).2 hta
  refine ⟨ht, hP, ?_, ?_⟩
  · intro s hspos hzero
    exact (Real.rpow_left_inj hspos.le ht.le ha.ne').1 (((fac s hspos).1 hzero).trans hta.symm)
  · have htn : t^n = ratio^(n/α) := by
      dsimp [t]
      rw [← Real.rpow_mul hratio.le]
      congr 1
      ring
    change t^n*C-t^(n+α)*D/(2*p)=α/(n+α)*C*ratio^(n/α)
    rw [← htn]
    field_simp [hp.ne', hs] at hP ⊢
    linear_combination hP

#print axioms Conjectures.Tfc.SharedPohozaevRestoringScale
