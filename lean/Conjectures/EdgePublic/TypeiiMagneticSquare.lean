import Mathlib

theorem Conjectures.EdgePublic.TypeiiMagneticSquare : (by
  classical
  exact (∀ F p X b s g gp K Kp f v w : ℝ, 0 < F → |K| < 1 → 1 < s →
  let u := fun y : ℝ => (1-y^2)/2
  let D := (F^2-f^2)/2
  let q := 1-K^2
  let J := X-K*p-Kp*D/F
  let V := (K*J+g/F)/q
  let Λ := s-K^2-Kp^2/(F^2*q)
  K*X = p-g/F →
  2*gp = p^2+s*(u F)^2-b^2-X^2 →
  X*Kp/F = -s*u F+K*b-2*(gp-g*p/F)/F^2 →
  Kp^2 ≤ s*F^2*q^2 →
  (v^2+w^2+s*(u f)^2-(b+K*D)^2-((J+K*v)^2+(K*w)^2)
   -2*(gp-g*p/F)*f^2/F^2-2*(g/F)*v =
   q*((v-V)^2+w^2)+Λ*D^2) ∧ (s-1)*K^2 ≤ Λ)) := by
  intro F p X b s g gp K Kp f v w hF hK hs
  dsimp only
  intro h1 h2 h3 hbound
  have hF0 : F ≠ 0 := ne_of_gt hF
  have hq : 0 < 1 - K ^ 2 := by
    have hh := mul_self_lt_mul_self (abs_nonneg K) hK
    nlinarith [sq_abs K]
  have hq0 : 1 - K ^ 2 ≠ 0 := ne_of_gt hq
  have hg : g = F * (p - K * X) := by
    have hh : g / F = p - K * X := by linarith [h1]
    have he := (div_eq_iff hF0).mp hh
    nlinarith
  have hgp : gp = (p ^ 2 + s * ((1 - F ^ 2) / 2) ^ 2 - b ^ 2 - X ^ 2) / 2 := by
    linarith [h2]
  have hz : X * Kp / F + s * ((1 - F ^ 2) / 2) - K * b +
      2 * (gp - g * p / F) / F ^ 2 = 0 := by linarith [h3]
  constructor
  · apply sub_eq_zero.mp
    calc
      _ = (F ^ 2 - f ^ 2) * (X * Kp / F + s * ((1 - F ^ 2) / 2) - K * b +
          2 * (gp - g * p / F) / F ^ 2) := by
        rw [hg, hgp]
        field_simp [hF0, hq0]
        ring
      _ = 0 := by rw [hz, mul_zero]
  · have hden : 0 < F ^ 2 * (1 - K ^ 2) := mul_pos (sq_pos_of_pos hF) hq
    have hfrac : Kp ^ 2 / (F ^ 2 * (1 - K ^ 2)) ≤ s * (1 - K ^ 2) := by
      apply (div_le_iff₀ hden).mpr
      nlinarith [hbound]
    nlinarith [hfrac]
