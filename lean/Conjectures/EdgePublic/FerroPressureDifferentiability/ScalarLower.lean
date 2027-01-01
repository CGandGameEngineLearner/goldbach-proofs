import Conjectures.EdgePublic.FerroPressureDifferentiability.ScalarGate

noncomputable section
namespace FTOD.Press.Sample.Slot

variable {t α x : ℝ} {A B : Slot}

lemma abs_prod {a b v w : ℝ} (h₁ : |a| ≤ v) (h₂ : |b| ≤ w) :
    |a*b| ≤ v*w := by
  rw [abs_mul]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)

lemma abs_plus {a b v w : ℝ} (h₁ : |a| ≤ v) (h₂ : |b| ≤ w) :
    |a+b| ≤ v+w := (abs_add_le a b).trans (add_le_add h₁ h₂)

lemma abs_minus {a b v w : ℝ} (h₁ : |a| ≤ v) (h₂ : |b| ≤ w) :
    |a-b| ≤ v+w := (abs_sub a b).trans (add_le_add h₁ h₂)

private lemma exp_minor {u : ℝ} (hu : -(1/2) ≤ u) :
    Real.exp (u - 2*u^2) ≤ 1+u := by
  have h : 0 < 1+u := by linarith
  rw [← Real.le_log_iff_exp_le h]
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h)
  rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ h]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg u)]

private def rem (A B : Slot) (α x : ℝ) :=
  A.sum * (-(x * B.c) - 2*B.prod) + B.sum * (x*A.c - 2*A.prod) -
    α * ((x*A.c)*(x*B.c) + 4*A.prod*B.prod)

private theorem same_expand (A B : Slot) (t α x : ℝ) :
    same t α A B x = 1 + t*α*(A.sum+B.sum) + t*α^2*x*(A.c-B.c) +
      t*α^3*rem A B α x := by
  unfold same skew rem
  ring

private theorem rem_bound (hA : A.Ok) (hB : B.Ok) (ha : |α| ≤ 1) (hx : |x| ≤ 1) :
    |rem A B α x| ≤ 20 := by
  have ha' := abs_prod hx hA.2.2
  have hb' := abs_prod hx hB.2.2
  have h₂ : |(2:ℝ)| ≤ 2 := by norm_num
  have h₄ : |(4:ℝ)| ≤ 4 := by norm_num
  have hv := abs_minus (abs_plus
    (abs_prod hA.sum_le (abs_minus ((abs_neg _).le.trans hb') (abs_prod h₂ hB.prod_le)))
    (abs_prod hB.sum_le (abs_minus ha' (abs_prod h₂ hA.prod_le))))
    (abs_prod ha (abs_plus (abs_prod ha' hb') (abs_prod (abs_prod h₄ hA.prod_le) hB.prod_le)))
  exact hv.trans (by norm_num)

theorem lower (hA : A.Ok) (hB : B.Ok) (ht : 0 < t) (hta : t ≤ α) (ha : α ≤ 1/1000)
    (hx : |x| ≤ 1) :
    Real.exp (t*α^2*x*(A.c-B.c) - 100*t*α^3) ≤
      same t α A B x * Real.exp (-t*α*A.sum) * Real.exp (-t*α*B.sum) := by
  have hα := ht.trans_le hta
  have hα' : |α| ≤ 1/1000 := (abs_of_pos hα).le.trans ha
  let u := t*α*(A.sum+B.sum+α*x*(A.c-B.c)-20*α*α)
  have hu : |u| ≤ t*α*5 := by
    unfold u
    rw [abs_mul,abs_of_pos (mul_pos ht hα)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos ht hα).le
    exact (abs_minus (abs_plus (abs_plus hA.sum_le hB.sum_le)
      (abs_prod (abs_prod hα' hx) (abs_minus hA.2.2 hB.2.2)))
      (abs_prod (abs_prod (show |(20:ℝ)| ≤ 20 by norm_num) hα') hα')).trans (by norm_num)
  have hm : 1+u ≤ same t α A B x := by
    have hh := (abs_le.mp (rem_bound hA hB (hα'.trans (by norm_num)) hx)).1
    rw [same_expand]
    unfold u
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ t*α^3)]
  have hv : -(1/2) ≤ u := by
    have hh := mul_le_mul (hta.trans ha) ha hα.le (by norm_num)
    linarith only [hh,(abs_le.mp hu).1]
  have hu₂ : u^2 ≤ 25*t*α^3 := by
    have hh := pow_le_pow_left₀ (abs_nonneg u) hu 2
    rw [sq_abs] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right hta (by positivity : 0 ≤ t*α^2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((exp_minor hv).trans hm) (Real.exp_pos _).le) (Real.exp_pos _).le)
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  unfold u at *
  linarith only [hu₂, show 0 ≤ t*α^3 by positivity]

end FTOD.Press.Sample.Slot
