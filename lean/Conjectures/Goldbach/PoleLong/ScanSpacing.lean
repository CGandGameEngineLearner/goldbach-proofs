import Conjectures.Goldbach.PoleLong.PrimePower

/-! Separation of distinct real labels, including opposite signs and zeros.
No nonvanishing conjecture about Ramanujan's coefficients is required. -/
noncomputable section
namespace HeckeShadow.Scan

theorem integer_lower {x : ℝ} (hx : x ≠ 0) (hi : ∃ a : ℤ, x = a) : 1 ≤ |x| := by
  obtain ⟨a,rfl⟩ := hi
  exact_mod_cast Int.one_le_abs (by exact_mod_cast hx : a ≠ 0)

theorem real_spacing {x y C : ℝ} (hp : 0 < C) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hi : ∃ a : ℤ, C*x^2 = a) (hj : ∃ b : ℤ, C*y^2 = b) (hne : x ≠ y) :
    1 ≤ 2*C*|x-y| := by
  rcases eq_or_ne (x^2) (y^2) with he|he
  · have hxy : x = -y := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left hne
    have hn : x ≠ 0 := fun hz => hne (by linarith)
    have h := integer_lower (mul_ne_zero hp.ne' (pow_ne_zero 2 hn)) hi
    rw [abs_of_pos (by positivity : 0 < C*x^2)] at h
    rw [show x-y = 2*x by linarith, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have ht : x^2 ≤ |x| := by nlinarith [sq_abs x,abs_nonneg x]
    nlinarith [mul_le_mul_of_nonneg_left ht hp.le, mul_nonneg hp.le (abs_nonneg x)]
  · have hz := integer_lower (mul_ne_zero hp.ne' (sub_ne_zero.mpr he)) (by
      obtain ⟨a,ha⟩ := hi
      obtain ⟨b,hb⟩ := hj
      exact ⟨a-b, by rw [mul_sub,ha,hb,Int.cast_sub]⟩)
    rw [sq_sub_sq,abs_mul,abs_of_pos hp,abs_mul] at hz
    have hb : |x+y| ≤ 2 := by linarith [abs_add_le x y]
    nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C*|x-y|)]

theorem clears {p : ℕ} (hp : 0 < p) (q : ℕ) :
    ∃ a : ℤ, (4*(p:ℝ)^11*q^11)*value p^2 = a := by
  refine ⟨coeffTau p ^ 2 * (q:ℤ)^11,?_⟩
  have hpow : ((p:ℝ)^(11/2:ℝ))^2 = (p:ℝ)^11 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    norm_num
  unfold value
  rw [div_pow,mul_pow,hpow]
  push_cast
  field_simp
  ring

def gap (N : ℕ) := (8 * (N:ℝ)^22)⁻¹

theorem gap_pos {N : ℕ} (hN : 1 ≤ N) : 0 < gap N := by unfold gap; positivity

theorem gap_le {N : ℕ} (hN : 1 ≤ N) : gap N ≤ 1 := by
  have hx : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  exact inv_le_one_of_one_le₀ (by linarith [one_le_pow₀ (n:=22) hx] : 1 ≤ 8*(N:ℝ)^22)

theorem value_gap {N p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp' : p ≤ N) (hq' : q ≤ N)
    (hne : value p ≠ value q) : gap N ≤ |value p - value q| := by
  have h₁ := hp.pos
  have h₂ := hq.pos
  have h₃ := h₁.trans_le hp'
  have hi := clears h₁ q
  have hj := clears h₂ p
  rw [mul_right_comm (4:ℝ)] at hj
  have hh := real_spacing (by positivity) (prime_value_bound hp) (prime_value_bound hq) hi hj hne
  rw [gap,← one_div,div_le_iff₀ (by positivity),mul_comm]
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [show 8*(N:ℝ)^22 = 2*(4*(N:ℝ)^11*N^11) by ring]
  gcongr

end HeckeShadow.Scan
