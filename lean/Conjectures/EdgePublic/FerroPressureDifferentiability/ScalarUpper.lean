import Conjectures.EdgePublic.FerroPressureDifferentiability.ScalarLower

noncomputable section
namespace FTOD.Press.Sample.Slot
open scoped ComplexConjugate
variable {t α : ℝ} {A B : Slot} {z : ℂ}

private def residue (A B : Slot) (α : ℝ) :=
  2 * (A.sum*B.prod + B.sum*A.prod) + 4*α*A.prod*B.prod

private lemma residue_bound (hA : A.Ok) (hB : B.Ok) (ha : |α| ≤ 1) :
    |residue A B α| ≤ 12 := by
  have hh := abs_plus
    (abs_prod (show |(2:ℝ)| ≤ 2 by norm_num)
      (abs_plus (abs_prod hA.sum_le hB.prod_le) (abs_prod hB.sum_le hA.prod_le)))
    (abs_prod (abs_prod (abs_prod (show |(4:ℝ)| ≤ 4 by norm_num) ha) hA.prod_le) hB.prod_le)
  exact hh.trans (by norm_num)

private lemma base_clip (hA : A.Ok) (hB : B.Ok) (ht : 0 < t) (hta : t ≤ α)
    (ha : α ≤ 1/1000) :
    ‖mixed t α A B 0‖ ≤ 1 + t*α*(A.sum+B.sum) + 2*t*α^2*A.sum*B.sum + 12*t*α^3 := by
  have hα := ht.trans_le hta
  have ha' := (abs_of_pos hα).le.trans ha
  have hh := residue_bound hA hB (ha'.trans (by norm_num))
  have he : base t α A B =
      1 + t*α*((A.sum+B.sum) + 2*α*(A.sum*B.sum) + α^2*residue A B α) := by
    unfold base skew residue
    ring
  have hs : 0 ≤ base t α A B := by
    have he' := abs_plus (abs_plus (abs_plus hA.sum_le hB.sum_le)
      (abs_prod (abs_prod (show |(2:ℝ)| ≤ 2 by norm_num) ha') (abs_prod hA.sum_le hB.sum_le)))
      (abs_prod (show |α^2| ≤ (1/1000:ℝ)^2 by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha' _) hh)
    have hv := abs_prod (abs_prod ((abs_of_pos ht).le.trans (hta.trans ha)) ha') he'
    rw [he]
    linarith only [(abs_le.mp hv).1]
  rw [mixed_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs, he]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hh).2 (by positivity : 0 ≤ t*α^3)]

private lemma core_change (hA : A.Ok) (hz : ‖z‖ ≤ 1) (α : ℝ) :
    ‖A.core α z - A.core α 0‖ ≤ α^2 := by
  simp only [core,mul_zero,zero_mul,add_zero,add_sub_cancel_left,norm_mul,norm_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ α^2*1*1 := by gcongr; exact hA.2.2
    _ = _ := by ring

private lemma core_zero (hA : A.Ok) (hα : 0 < α) (ha : α ≤ 1/1000) :
    ‖A.core α 0‖ ≤ 3/2 := by
  simp only [core,mul_zero,zero_mul,add_zero]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [mul_le_mul ((abs_of_pos hα).le.trans ha) hA.sum_le (abs_nonneg _) (by norm_num)]

private lemma mixed_change (hA : A.Ok) (hB : B.Ok) (ht : 0 < t) (hta : t ≤ α)
    (ha : α ≤ 1/1000) (hz : ‖z‖ ≤ 1) :
    ‖mixed t α A B z - mixed t α A B 0‖ ≤ 4*t*α^2 := by
  have hα := ht.trans_le hta
  have hc : ‖A.core α z‖ ≤ 2 := by
    have hm := norm_le_norm_sub_add (A.core α z) (A.core α 0)
    nlinarith only [hm,core_change hA hz α,core_zero hA hα ha, pow_le_pow_left₀ hα.le ha 2]
  have hb : ‖B.core α 0‖ ≤ 2 := (core_zero hB hα ha).trans (by norm_num)
  have hzc : ‖conj z‖ ≤ 1 := by simpa using hz
  have eq : mixed t α A B z - mixed t α A B 0 =
      t * (A.core α z * (B.core α (conj z) - B.core α 0) +
        (A.core α z - A.core α 0)*B.core α 0) := by
    rw [mixed,mixed,map_zero]
    ring
  rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  calc
    _ ≤ t*(2*α^2 + α^2*2) := by
      apply mul_le_mul_of_nonneg_left _ ht.le
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul hc (core_change hB hzc α) (norm_nonneg _) (by norm_num))
        (mul_le_mul (core_change hA hz α) hb (norm_nonneg _) (sq_nonneg _))
    _ = _ := by ring

theorem upper_zero (hA : A.Ok) (hB : B.Ok) (ht : 0 < t) (hta : t ≤ α)
    (ha : α ≤ 1/1000) :
    ‖mixed t α A B 0‖ * Real.exp (-t*α*A.sum) * Real.exp (-t*α*B.sum) ≤
      Real.exp (2*t*α^2*A.sum*B.sum + 12*t*α^3) := by
  have h := base_clip hA hB ht hta ha
  rw [mul_assoc, ← Real.exp_add, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
  refine h.trans (le_trans ?_ (Real.add_one_le_exp _))
  exact le_of_eq (by ring)

theorem upper_all (hA : A.Ok) (hB : B.Ok) (ht : 0 < t) (hta : t ≤ α)
    (ha : α ≤ 1/1000) (hz : ‖z‖ ≤ 1) :
    ‖mixed t α A B z‖ * Real.exp (-t*α*A.sum) * Real.exp (-t*α*B.sum) ≤
      Real.exp (24*t*α^2) := by
  rw [mul_assoc, ← Real.exp_add, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
  refine (norm_le_norm_sub_add _ (mixed t α A B 0)).trans (le_trans ?_ (Real.add_one_le_exp _))
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp (abs_prod hA.sum_le hB.sum_le)).2
    (by positivity : 0 ≤ t*α^2)
  have he := mul_le_mul_of_nonneg_left (ha.trans (by norm_num : (1:ℝ)/1000 ≤ 1))
    (by positivity : 0 ≤ t*α^2)
  linarith only [hm,he,base_clip hA hB ht hta ha,mixed_change hA hB ht hta ha hz]

end FTOD.Press.Sample.Slot
