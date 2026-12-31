import Conjectures.EdgePublic.GeoGreenExtremalLimit.EulerAvg

noncomputable section
namespace GLim
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n m : ℕ} {p : ℝ} {x : Fin n → Y}

lemma upper_mass {j : ℕ} {t s : ℝ} (ht : t ≤ 1) (hs : 0 ≤ s)
    (he : j*t = m*s) : (1-t)^j * (1+s)^m ≤ 1 := by
  have h₁ : 1-t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h₂ : 1+s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  refine (mul_le_mul (pow_le_pow_left₀ (by linarith) h₁ j)
    (pow_le_pow_left₀ (by linarith) h₂ m) (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,mul_neg,he,neg_add_cancel,Real.exp_zero]

lemma log_down {t : ℝ} (ht : t ≤ 1/2) : -t - 2*t^2 ≤ Real.log (1-t) := by
  have hp : 0 < 1-t := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have hu : (1-t)⁻¹ ≤ 1+t+2*t^2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-2*t by linarith)]
  linarith

lemma lower_mass {j : ℕ} {t s R δ : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (he : j*t = m*s) (hm : (0:ℝ) < m) (h₁ : j*t ≤ R) (h₂ : m*t ≤ R)
    (hR : 2*R ≤ m) (hd : 4*R^2 ≤ δ*m) :
    1 - δ ≤ (1-t)^j * (1+s)^m := by
  have ht1 : t ≤ 1/2 := by nlinarith
  have hR0 : 0 ≤ R := le_trans (by positivity) h₂
  have aux {k a : ℝ} (ha : 0 ≤ a) (hk : k*a ≤ R) (hb : m*a ≤ R) :
      k*a^2 ≤ R^2/m := by
    rw [le_div_iff₀ hm]
    nlinarith only [mul_le_mul hk hb (by positivity) hR0]
  have e₁ := aux ht h₁ h₂
  have e₂ := aux hs (he ▸ h₁) (show m*s ≤ R by rw [← he]; exact h₁)
  have e₃ : 4*(R^2/m) ≤ δ := by rw [← mul_div_assoc,div_le_iff₀ hm]; exact hd
  have l₁ := mul_le_mul_of_nonneg_left (log_down ht1) (Nat.cast_nonneg (α := ℝ) j)
  have l₂ := mul_le_mul_of_nonneg_left (log_down (show -s ≤ 1/2 by linarith)) hm.le
  rw [sub_neg_eq_add] at l₂
  have ha : 0 < 1-t := by linarith
  have hb : 0 < 1+s := by linarith
  have hh : -δ ≤ Real.log ((1-t)^j * (1+s)^m) := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    linarith only [he,e₁,e₂,e₃,l₁,l₂]
  linarith only [hh,Real.log_le_sub_one_of_pos (show 0 < (1-t)^j * (1+s)^m by positivity)]

lemma mass_bounds (hm : 1 ≤ m) (hn : m ≤ n) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a^2 = 1-t)
    (hb' : b^2 = (1-t) + (n:ℝ)/m*t) :
    a^(n-m)*b^m ≤ 1 ∧ ∀ R δ : ℝ, n*t ≤ R → 2*R ≤ m → 4*R^2 ≤ δ*m →
    1 - δ ≤ a^(n-m)*b^m := by
  let s := ((n-m:ℕ):ℝ)*t/m
  have hm' := np hm
  have hs : 0 ≤ s := by unfold s; positivity
  have he : ((n-m:ℕ):ℝ)*t = m*s := by unfold s; field_simp
  have hb₂ : b^2 = 1+s := by
    unfold s
    rw [hb',Nat.cast_sub hn]
    field_simp
    ring
  have e : (a^(n-m)*b^m)^2 = (1-t)^(n-m)*(1+s)^m := by
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm (n-m),mul_comm m,pow_mul,pow_mul,ha',hb₂]
  have h := upper_mass ht1 hs he
  rw [← e] at h
  have h' : a^(n-m)*b^m ≤ 1 := by nlinarith
  refine ⟨h',fun R δ hR h₁ h₂ => ?_⟩
  have hj : ((n-m:ℕ):ℝ)*t ≤ R :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n m : ((n-m:ℕ):ℝ) ≤ n) ht).trans hR
  have hk : m*t ≤ R :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (m:ℝ) ≤ n) ht).trans hR
  refine (lower_mass ht hs he hm' hj hk h₁ h₂).trans ?_
  rw [← e,sq]
  exact mul_le_of_le_one_right (by positivity) h'

end GLim
end
