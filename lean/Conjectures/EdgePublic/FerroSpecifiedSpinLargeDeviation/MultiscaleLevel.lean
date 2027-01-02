import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.MultiscaleEnergy

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

open scoped Classical BigOperators Matrix ComplexOrder

section MultiscaleLevel

noncomputable def unitOfVec (v : Vec3) : Vec3 :=
  if vnorm v = 0 then fun a => if a = 0 then 1 else 0
  else fun a => v a / vnorm v

lemma unitOfVec_normSq (v : Vec3) : ∑ a : Fin 3, unitOfVec v a ^ 2 = 1 := by
  unfold unitOfVec
  split_ifs with h0
  · simp [Fin.sum_univ_three]
  · have hpos : 0 < vnorm v := lt_of_le_of_ne (vnorm_nonneg v) (Ne.symm h0)
    have hsq : vnorm v ^ 2 = ∑ a : Fin 3, v a ^ 2 := by
      rw [vnorm_sq]; unfold vnormSq vdot
      exact Finset.sum_congr rfl fun a _ => (sq (v a)).symm
    have hdiv : ∑ a : Fin 3, (v a / vnorm v) ^ 2 = (∑ a : Fin 3, v a ^ 2) / vnorm v ^ 2 := by
      simp_rw [div_pow, ← Finset.sum_div]
    rw [hdiv, ← hsq, div_self (pow_ne_zero 2 hpos.ne')]

lemma unitOfVec_vnormSq (v : Vec3) : vnormSq (unitOfVec v) = 1 := by
  unfold vnormSq vdot
  calc ∑ a : Fin 3, unitOfVec v a * unitOfVec v a
      = ∑ a : Fin 3, unitOfVec v a ^ 2 := Finset.sum_congr rfl fun a _ => (sq _).symm
    _ = 1 := unitOfVec_normSq v

lemma vnormSq_sub_unitOfVec_eq (y : Vec3) :
    vnormSq (fun a => y a - unitOfVec y a) = (vnorm y - 1) ^ 2 := by
  unfold unitOfVec
  split_ifs with h0
  · rw [h0]
    have hysq : vnormSq y = 0 := by rw [← vnorm_sq, h0]; norm_num
    have hy0 : ∀ a : Fin 3, y a = 0 := fun a => by
      have ha : |y a| ≤ vnorm y := abs_coord_le_vnorm y a
      rw [h0] at ha
      exact abs_eq_zero.mp (le_antisymm ha (abs_nonneg _))
    unfold vnormSq vdot
    simp [Fin.sum_univ_three, hy0]
  · have hpos : 0 < vnorm y := lt_of_le_of_ne (vnorm_nonneg y) (Ne.symm h0)
    have hsq : ∑ a : Fin 3, y a * y a = vnorm y ^ 2 := (vnorm_sq y).symm
    unfold vnormSq vdot
    have hexp : ∀ a : Fin 3, (y a - y a / vnorm y) * (y a - y a / vnorm y) =
        (1 - 1 / vnorm y) ^ 2 * (y a * y a) := fun a => by
      field_simp [hpos.ne']
    simp_rw [hexp, ← Finset.mul_sum, hsq]
    field_simp [hpos.ne']

lemma vnormSq_sub_unitOfVec_le (y m : Vec3) (hm : vnormSq m ≤ 1) :
    vnormSq (fun a => y a - unitOfVec y a) ≤
      2 * vnormSq (fun a => y a - m a) + 2 * (1 - vnormSq m) := by
  rw [vnormSq_sub_unitOfVec_eq]
  have hm_le : vnorm m ≤ 1 := by
    have h1 : vnorm m ^ 2 ≤ 1 := by rw [vnorm_sq]; exact hm
    have hnn := vnorm_nonneg m
    nlinarith
  have hm_nn := vnorm_nonneg m
  have htri1 : vnorm y ≤ vnorm (fun a => y a - m a) + vnorm m := by
    have h := vnorm_add_le (fun a => y a - m a) m
    have heq : (fun a => (y a - m a) + m a) = y := funext fun a => by ring
    rw [heq] at h
    exact h
  have htri2 : vnorm m ≤ vnorm y + vnorm (fun a => y a - m a) := by
    have h := vnorm_add_le y (fun a => m a - y a)
    have heq : (fun a => y a + (m a - y a)) = m := funext fun a => by ring
    have hneg : vnorm (fun a => m a - y a) = vnorm (fun a => y a - m a) := by
      rw [← vnorm_neg (fun a => y a - m a)]
      congr 1; funext a; ring
    rw [heq, hneg] at h
    exact h
  have habs : |vnorm y - 1| ≤ vnorm (fun a => y a - m a) + (1 - vnorm m) := by
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hsq : (vnorm y - 1) ^ 2 ≤ (vnorm (fun a => y a - m a) + (1 - vnorm m)) ^ 2 := by
    rw [← sq_abs (vnorm y - 1)]
    have hnn : 0 ≤ vnorm (fun a => y a - m a) + (1 - vnorm m) := by
      linarith [vnorm_nonneg (fun a => y a - m a)]
    nlinarith [abs_nonneg (vnorm y - 1)]
  have hcs : (vnorm (fun a => y a - m a) + (1 - vnorm m)) ^ 2 ≤
      2 * vnorm (fun a => y a - m a) ^ 2 + 2 * (1 - vnorm m) ^ 2 := by
    nlinarith [sq_nonneg (vnorm (fun a => y a - m a) - (1 - vnorm m))]
  have h1m : (1 - vnorm m) ^ 2 ≤ 1 - vnormSq m := by
    rw [← vnorm_sq]
    nlinarith [hm_nn, hm_le]
  rw [vnorm_sq] at hcs
  linarith

lemma two_one_sub_vdot_eq {n : Vec3} (hn : vnormSq n = 1) (m : Vec3) :
    2 * (1 - vdot n m) = vnormSq (fun a => n a - m a) + (1 - vnormSq m) := by
  have hexp : vnormSq (fun a => n a - m a) = vnormSq n - 2 * vdot n m + vnormSq m := by
    unfold vnormSq vdot; simp only [Fin.sum_univ_three]; ring
  linarith

lemma align_and_unit_le (y m : Vec3) (hm : vnormSq m ≤ 1) :
    (1 - vdot (unitOfVec y) m) + vnormSq (fun a => y a - unitOfVec y a) ≤
      5 * vnormSq (fun a => y a - m a) + 5 * (1 - vnormSq m) := by
  have hyn := vnormSq_sub_unitOfVec_le y m hm
  have hnm : vnormSq (fun a => unitOfVec y a - m a) ≤
      2 * vnormSq (fun a => y a - unitOfVec y a) + 2 * vnormSq (fun a => y a - m a) := by
    have htri := vnorm_sub_le (unitOfVec y) y m
    have hsym : vnorm (fun a => unitOfVec y a - y a) = vnorm (fun a => y a - unitOfVec y a) := by
      rw [← vnorm_neg (fun a => y a - unitOfVec y a)]; congr 1; funext a; ring
    rw [hsym] at htri
    have hsq : vnorm (fun a => unitOfVec y a - m a) ^ 2 ≤
        (vnorm (fun a => y a - unitOfVec y a) + vnorm (fun a => y a - m a)) ^ 2 := by
      have hnn := vnorm_nonneg (fun a => unitOfVec y a - m a)
      nlinarith
    have h2 : (vnorm (fun a => y a - unitOfVec y a) + vnorm (fun a => y a - m a)) ^ 2 ≤
        2 * vnorm (fun a => y a - unitOfVec y a) ^ 2 + 2 * vnorm (fun a => y a - m a) ^ 2 := by
      nlinarith [sq_nonneg (vnorm (fun a => y a - unitOfVec y a) - vnorm (fun a => y a - m a))]
    rw [vnorm_sq] at hsq
    rw [vnorm_sq, vnorm_sq] at h2
    linarith
  have hdot := two_one_sub_vdot_eq (unitOfVec_vnormSq y) m
  have h1m_nn : 0 ≤ 1 - vnormSq m := by linarith
  linarith

lemma vnormSq_unit_sub_unit_le {n1 n2 m : Vec3}
    (hn1 : vnormSq n1 = 1) (hn2 : vnormSq n2 = 1) (hm : vnormSq m ≤ 1) :
    vnormSq (fun a => n1 a - n2 a) ≤ 4 * (1 - vdot n1 m) + 4 * (1 - vdot n2 m) := by
  have h1 := two_one_sub_vdot_eq hn1 m
  have h2 := two_one_sub_vdot_eq hn2 m
  have htri := vnorm_sub_le n1 m n2
  have hsym : vnorm (fun a => m a - n2 a) = vnorm (fun a => n2 a - m a) := by
    rw [← vnorm_neg (fun a => n2 a - m a)]; congr 1; funext a; ring
  rw [hsym] at htri
  have hsq : vnorm (fun a => n1 a - n2 a) ^ 2 ≤
      (vnorm (fun a => n1 a - m a) + vnorm (fun a => n2 a - m a)) ^ 2 := by
    nlinarith [vnorm_nonneg (fun a => n1 a - n2 a)]
  have hcs : (vnorm (fun a => n1 a - m a) + vnorm (fun a => n2 a - m a)) ^ 2 ≤
      2 * vnorm (fun a => n1 a - m a) ^ 2 + 2 * vnorm (fun a => n2 a - m a) ^ 2 := by
    nlinarith [sq_nonneg (vnorm (fun a => n1 a - m a) - vnorm (fun a => n2 a - m a))]
  rw [vnorm_sq] at hsq
  rw [vnorm_sq, vnorm_sq] at hcs
  linarith

lemma vnormSq_sub_le_two_sum (u v w : Vec3) :
    vnormSq (fun a => u a - w a) ≤
      2 * vnormSq (fun a => u a - v a) + 2 * vnormSq (fun a => v a - w a) := by
  have htri := vnorm_sub_le u v w
  have hsq : vnorm (fun a => u a - w a) ^ 2 ≤
      (vnorm (fun a => u a - v a) + vnorm (fun a => v a - w a)) ^ 2 := by
    nlinarith [vnorm_nonneg (fun a => u a - w a)]
  have hcs : (vnorm (fun a => u a - v a) + vnorm (fun a => v a - w a)) ^ 2 ≤
      2 * vnorm (fun a => u a - v a) ^ 2 + 2 * vnorm (fun a => v a - w a) ^ 2 := by
    nlinarith [sq_nonneg (vnorm (fun a => u a - v a) - vnorm (fun a => v a - w a))]
  rw [vnorm_sq] at hsq
  rw [vnorm_sq, vnorm_sq] at hcs
  linarith

lemma q_site_eq_one_sub_vdot (l : ℕ) {τ : Mat l} (hτ : IsDensity τ) (x : X l) (n : Vec3) :
    q_site l τ x n = 1 - vdot n (fun a => qExpR τ (sigma l x a)) := by
  unfold q_site qExpR sigmaDot vdot
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hτ.tr_one, Complex.sub_re, Complex.one_re,
    Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma q_site_transport_all (l : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    (x y : X l) {n : Vec3} (hn : ∑ a : Fin 3, n a ^ 2 = 1) :
    q_site l τ y n ≤ 2 * q_site l τ x n + 8 * qExpR τ (h_bond l x y) := by
  by_cases hxy : x = y
  · subst hxy
    linarith [q_site_nonneg l hτ x hn, qExpR_h_bond_nonneg hτ x x]
  · exact q_site_transport l hτ hxy hn

lemma qExpR_sigma_normSq_le_one (l : ℕ) {τ : Mat l} (hτ : IsDensity τ) (x : X l) :
    vnormSq (fun a => qExpR τ (sigma l x a)) ≤ 1 := by
  set m : Vec3 := fun a => qExpR τ (sigma l x a)
  by_cases h0 : vnorm m = 0
  · rw [← vnorm_sq, h0]; norm_num
  · have hpos : 0 < vnorm m := lt_of_le_of_ne (vnorm_nonneg m) (Ne.symm h0)
    have hq := q_site_nonneg l hτ x (unitOfVec_normSq m)
    rw [q_site_eq_one_sub_vdot l hτ x] at hq
    have hdot : vdot (unitOfVec m) m = vnorm m := by
      unfold unitOfVec vdot
      rw [if_neg h0]
      calc ∑ a : Fin 3, m a / vnorm m * m a
          = (∑ a : Fin 3, m a * m a) / vnorm m := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun a _ => by ring
        _ = vnorm m ^ 2 / vnorm m := by
              change vnormSq m / vnorm m = vnorm m ^ 2 / vnorm m
              rw [vnorm_sq]
        _ = vnorm m := by field_simp [hpos.ne']
    rw [hdot] at hq
    rw [← vnorm_sq]
    nlinarith

lemma qExpR_F_op_normSq_le_one (l : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    (w : X l → ℝ) (hw_nn : ∀ x, 0 ≤ w x) (hw_sum : ∑ x : X l, w x = 1) :
    vnormSq (fun a => qExpR τ (F_op l w a)) ≤ 1 := by
  have hm : ∀ a : Fin 3, qExpR τ (F_op l w a) = ∑ x : X l, w x * qExpR τ (sigma l x a) := fun a => by
    unfold F_op
    rw [qExpR_sum]
    exact Finset.sum_congr rfl fun x _ => qExpR_smul_real τ (sigma l x a) (w x)
  have hsq : ∀ a : Fin 3, (∑ x : X l, w x * qExpR τ (sigma l x a)) ^ 2 ≤
      ∑ x : X l, w x * qExpR τ (sigma l x a) ^ 2 := fun a => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (X l))
      (fun x => Real.sqrt (w x)) (fun x => Real.sqrt (w x) * qExpR τ (sigma l x a))
    have hl : ∀ x : X l, Real.sqrt (w x) * (Real.sqrt (w x) * qExpR τ (sigma l x a)) =
        w x * qExpR τ (sigma l x a) := fun x => by
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nn x)]
    have hr1 : ∀ x : X l, Real.sqrt (w x) ^ 2 = w x := fun x => Real.sq_sqrt (hw_nn x)
    have hr2 : ∀ x : X l, (Real.sqrt (w x) * qExpR τ (sigma l x a)) ^ 2 =
        w x * qExpR τ (sigma l x a) ^ 2 := fun x => by
      rw [mul_pow, Real.sq_sqrt (hw_nn x)]
    simp_rw [hl, hr1, hr2, hw_sum, one_mul] at hcs
    exact hcs
  unfold vnormSq vdot
  calc ∑ a : Fin 3, qExpR τ (F_op l w a) * qExpR τ (F_op l w a)
      = ∑ a : Fin 3, (∑ x : X l, w x * qExpR τ (sigma l x a)) ^ 2 :=
          Finset.sum_congr rfl fun a _ => by rw [hm a, sq]
    _ ≤ ∑ a : Fin 3, ∑ x : X l, w x * qExpR τ (sigma l x a) ^ 2 :=
          Finset.sum_le_sum fun a _ => hsq a
    _ = ∑ x : X l, w x * ∑ a : Fin 3, qExpR τ (sigma l x a) ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ x : X l, w x * 1 := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw_nn x)
          have h1 := qExpR_sigma_normSq_le_one l hτ x
          unfold vnormSq vdot at h1
          exact (Finset.sum_congr rfl fun a _ => sq (qExpR τ (sigma l x a))).le.trans h1
    _ = 1 := by simp [hw_sum]

lemma qExpR_sum_sigma_mul_ge (l : ℕ) {τ : Mat l} (hτ : IsDensity τ) (x y : X l) :
    1 - 4 * qExpR τ (h_bond l x y) ≤
      ∑ a : Fin 3, qExpR τ (sigma l x a * sigma l y a) := by
  by_cases hxy : x = y
  · subst hxy
    have h1 : ∀ a : Fin 3, qExpR τ (sigma l x a * sigma l x a) = 1 := fun a => by
      rw [sigma_sq]; unfold qExpR; rw [Matrix.mul_one, hτ.tr_one, Complex.one_re]
    simp_rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3]
    linarith [qExpR_h_bond_nonneg hτ x x]
  · have hmat : ∑ a : Fin 3, sigma l x a * sigma l y a = 1 - ((4 : ℝ) : ℂ) • h_bond l x y := by
      unfold h_bond
      rw [P_swap_eq_heisenberg l hxy]
      ext η ζ
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.add_apply,
        Matrix.sum_apply, smul_eq_mul]
      push_cast; ring
    have hq : ∑ a : Fin 3, qExpR τ (sigma l x a * sigma l y a) = 1 - 4 * qExpR τ (h_bond l x y) := by
      rw [← qExpR_sum, hmat]
      unfold qExpR
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        hτ.tr_one, smul_eq_mul, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul]
    linarith

lemma qExpR_F_op_sq_sum_ge (l : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    (w : X l → ℝ) (hw_nn : ∀ x, 0 ≤ w x) (hw_sum : ∑ x : X l, w x = 1) :
    1 - 4 * ∑ x : X l, ∑ y : X l, w x * w y * qExpR τ (h_bond l x y) ≤
      ∑ a : Fin 3, qExpR τ (F_op l w a * F_op l w a) := by
  have hF2 : ∀ a : Fin 3, qExpR τ (F_op l w a * F_op l w a) =
      ∑ x : X l, ∑ y : X l, (w x * w y) * qExpR τ (sigma l x a * sigma l y a) := fun a => by
    have hmat : F_op l w a * F_op l w a =
        ∑ x : X l, ∑ y : X l, ((w x * w y : ℝ) : ℂ) • (sigma l x a * sigma l y a) := by
      unfold F_op
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul]
    rw [hmat, qExpR_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [qExpR_sum]
    exact Finset.sum_congr rfl fun y _ => qExpR_smul_real τ _ _
  have hswap : ∑ a : Fin 3, qExpR τ (F_op l w a * F_op l w a) =
      ∑ x : X l, ∑ y : X l, (w x * w y) * ∑ a : Fin 3, qExpR τ (sigma l x a * sigma l y a) := by
    simp_rw [hF2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
  rw [hswap]
  have hge : ∑ x : X l, ∑ y : X l, (w x * w y) * (1 - 4 * qExpR τ (h_bond l x y)) ≤
      ∑ x : X l, ∑ y : X l, (w x * w y) * ∑ a : Fin 3, qExpR τ (sigma l x a * sigma l y a) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (qExpR_sum_sigma_mul_ge l hτ x y) (mul_nonneg (hw_nn x) (hw_nn y))
  have hlhs : ∑ x : X l, ∑ y : X l, (w x * w y) * (1 - 4 * qExpR τ (h_bond l x y)) =
      1 - 4 * ∑ x : X l, ∑ y : X l, w x * w y * qExpR τ (h_bond l x y) := by
    have h1 : ∀ x y : X l, (w x * w y) * (1 - 4 * qExpR τ (h_bond l x y)) =
        w x * w y - 4 * (w x * w y * qExpR τ (h_bond l x y)) := fun x y => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw_sum, mul_one]
  linarith

lemma qExpR_sub_scalar_sq_eq (l : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    {A : Mat l} (hA : A.IsHermitian) (y : ℝ) :
    qExpR τ ((A - (y : ℂ) • 1) * (A - (y : ℂ) • 1)) =
      (qExpR τ (A * A) - qExpR τ A ^ 2) + (y - qExpR τ A) ^ 2 := by
  have hexp : (A - (y : ℂ) • 1) * (A - (y : ℂ) • 1) =
      A * A - ((2 * y : ℝ) : ℂ) • A + ((y ^ 2 : ℝ) : ℂ) • 1 := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_smul]
    ext η ζ
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    push_cast; ring
  have h1 : qExpR τ ((((y ^ 2 : ℝ) : ℂ) • (1 : Mat l))) = y ^ 2 := by
    unfold qExpR; rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hτ.tr_one,
      smul_eq_mul, mul_one, Complex.ofReal_re]
  rw [hexp]
  have hadd : qExpR τ (A * A - ((2 * y : ℝ) : ℂ) • A + ((y ^ 2 : ℝ) : ℂ) • 1) =
      qExpR τ (A * A) - qExpR τ (((2 * y : ℝ) : ℂ) • A) + qExpR τ (((y ^ 2 : ℝ) : ℂ) • 1) := by
    unfold qExpR
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
      Complex.add_re, Complex.sub_re]
  rw [hadd, qExpR_smul_real, h1]
  have _ := hA
  ring

lemma qExpR_var_nonneg (l : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    {A : Mat l} (hA : A.IsHermitian) :
    0 ≤ qExpR τ (A * A) - qExpR τ A ^ 2 := by
  have heq := qExpR_sub_scalar_sq_eq l hτ hA (qExpR τ A)
  rw [sub_self, zero_pow (by norm_num : 2 ≠ 0), add_zero] at heq
  rw [← heq]
  have hB : ((A - (qExpR τ A : ℂ) • 1)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hA.eq]
    simp
  have hpsd : ((A - (qExpR τ A : ℂ) • 1) * (A - (qExpR τ A : ℂ) • 1)).PosSemidef := by
    have hmul : (A - (qExpR τ A : ℂ) • 1) * (A - (qExpR τ A : ℂ) • 1) =
        (A - (qExpR τ A : ℂ) • 1)ᴴ * (A - (qExpR τ A : ℂ) • 1) := by rw [hB.eq]
    rw [hmul]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  exact qExpR_nonneg_of_posSemidef hτ.psd hpsd

lemma block_align_from_F_sq (l : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    (w : X l → ℝ) (hw_nn : ∀ x, 0 ≤ w x) (hw_sum : ∑ x : X l, w x = 1) (y : Vec3) :
    (∑ x : X l, w x * q_site l τ x (unitOfVec y)) + vnormSq (fun a => y a - unitOfVec y a) ≤
      10 * (∑ a : Fin 3, qExpR τ ((F_op l w a - (y a : ℂ) • 1) * (F_op l w a - (y a : ℂ) • 1))) +
      20 * (∑ x : X l, ∑ z : X l, w x * w z * qExpR τ (h_bond l x z)) := by
  set m : Vec3 := fun a => qExpR τ (F_op l w a)
  have hm_le : vnormSq m ≤ 1 := qExpR_F_op_normSq_le_one l hτ w hw_nn hw_sum
  have hq_eq : ∑ x : X l, w x * q_site l τ x (unitOfVec y) = 1 - vdot (unitOfVec y) m := by
    have h1 : ∀ x : X l, w x * q_site l τ x (unitOfVec y) =
        w x - ∑ a : Fin 3, unitOfVec y a * (w x * qExpR τ (sigma l x a)) := fun x => by
      rw [q_site_eq_one_sub_vdot l hτ x]
      unfold vdot
      rw [mul_sub, mul_one, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun a _ => by ring
    simp_rw [h1, Finset.sum_sub_distrib, hw_sum]
    rw [Finset.sum_comm]
    congr 1
    unfold vdot
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    dsimp only [m]
    unfold F_op
    rw [qExpR_sum]
    exact (Finset.sum_congr rfl fun x _ => qExpR_smul_real τ (sigma l x a) (w x)).symm
  rw [hq_eq]
  have hal := align_and_unit_le y m hm_le
  have hsq_exp : ∀ a : Fin 3,
      qExpR τ ((F_op l w a - (y a : ℂ) • 1) * (F_op l w a - (y a : ℂ) • 1)) =
      (qExpR τ (F_op l w a * F_op l w a) - m a ^ 2) + (y a - m a) ^ 2 := fun a =>
    qExpR_sub_scalar_sq_eq l hτ (F_op_herm l w a) (y a)
  have hvar_nn : ∀ a : Fin 3, 0 ≤ qExpR τ (F_op l w a * F_op l w a) - m a ^ 2 := fun a =>
    qExpR_var_nonneg l hτ (F_op_herm l w a)
  have hym_le : vnormSq (fun a => y a - m a) ≤
      ∑ a : Fin 3, qExpR τ ((F_op l w a - (y a : ℂ) • 1) * (F_op l w a - (y a : ℂ) • 1)) := by
    unfold vnormSq vdot
    refine Finset.sum_le_sum fun a _ => ?_
    rw [hsq_exp a, ← sq]
    linarith [hvar_nn a]
  have h1m_le : 1 - vnormSq m ≤
      (∑ a : Fin 3, qExpR τ ((F_op l w a - (y a : ℂ) • 1) * (F_op l w a - (y a : ℂ) • 1))) +
      4 * (∑ x : X l, ∑ z : X l, w x * w z * qExpR τ (h_bond l x z)) := by
    have hF2 := qExpR_F_op_sq_sum_ge l hτ w hw_nn hw_sum
    have hsum_var : ∑ a : Fin 3, qExpR τ (F_op l w a * F_op l w a) - vnormSq m ≤
        ∑ a : Fin 3, qExpR τ ((F_op l w a - (y a : ℂ) • 1) * (F_op l w a - (y a : ℂ) • 1)) := by
      have hm_sq : vnormSq m = ∑ a : Fin 3, m a ^ 2 := by
        unfold vnormSq vdot; exact Finset.sum_congr rfl fun a _ => (sq _).symm
      rw [hm_sq, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [hsq_exp a]
      linarith [sq_nonneg (y a - m a)]
    linarith
  linarith

noncomputable def levelEquiv (l s : ℕ) : Fin (Fintype.card (BIdx l s × Fin 3)) ≃ BIdx l s × Fin 3 :=
  (Fintype.equivFin (BIdx l s × Fin 3)).symm

noncomputable def levelList (l s : ℕ) : List ((X l → ℝ) × Fin 3) :=
  (List.finRange (Fintype.card (BIdx l s × Fin 3))).map fun i =>
    let Qa := levelEquiv l s i
    (wBlock l s Qa.1, Qa.2)

lemma levelList_length (l s : ℕ) :
    (levelList l s).length = Fintype.card (BIdx l s × Fin 3) := by
  simp [levelList]

noncomputable def idxOf (l s : ℕ) (Q : BIdx l s) (a : Fin 3) : Fin (levelList l s).length :=
  ((levelEquiv l s).symm (Q, a)).cast (levelList_length l s).symm

noncomputable def idxEquiv (l s : ℕ) : BIdx l s × Fin 3 ≃ Fin (levelList l s).length :=
  (levelEquiv l s).symm.trans (finCongr (levelList_length l s).symm)

lemma idxEquiv_apply (l s : ℕ) (Q : BIdx l s) (a : Fin 3) :
    idxEquiv l s (Q, a) = idxOf l s Q a := rfl

lemma levelList_get_idxOf (l s : ℕ) (Q : BIdx l s) (a : Fin 3) :
    (levelList l s).get (idxOf l s Q a) = (wBlock l s Q, a) := by
  unfold levelList idxOf
  change (List.map (fun i => let Qa := levelEquiv l s i; (wBlock l s Qa.1, Qa.2))
    (List.finRange (Fintype.card (BIdx l s × Fin 3))))[((levelEquiv l s).symm (Q, a)).val]'(by
      rw [List.length_map, List.length_finRange]; exact ((levelEquiv l s).symm (Q, a)).isLt) = (wBlock l s Q, a)
  rw [List.getElem_map, List.getElem_finRange]
  simp

lemma levelList_map_sum (l s : ℕ) (g : ((X l → ℝ) × Fin 3) → ℝ) :
    ((levelList l s).map g).sum = ∑ Q : BIdx l s, ∑ a : Fin 3, g (wBlock l s Q, a) := by
  unfold levelList
  rw [List.map_map]
  have hfin : ((List.finRange (Fintype.card (BIdx l s × Fin 3))).map
      (g ∘ fun i => let Qa := levelEquiv l s i; (wBlock l s Qa.1, Qa.2))).sum =
      ∑ i : Fin (Fintype.card (BIdx l s × Fin 3)),
        g (wBlock l s (levelEquiv l s i).1, (levelEquiv l s i).2) := by
    rw [← Fin.sum_univ_def]
    rfl
  rw [hfin, Fintype.sum_equiv (levelEquiv l s) _
    (fun Qa : BIdx l s × Fin 3 => g (wBlock l s Qa.1, Qa.2)) (fun _ => rfl),
    Fintype.sum_prod_type]

lemma levelList_mem_iff (l s : ℕ) (wa : (X l → ℝ) × Fin 3) :
    wa ∈ levelList l s ↔ ∃ Q : BIdx l s, ∃ a : Fin 3, wa = (wBlock l s Q, a) := by
  unfold levelList
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(levelEquiv l s i).1, (levelEquiv l s i).2, rfl⟩
  · rintro ⟨Q, a, rfl⟩
    exact ⟨(levelEquiv l s).symm (Q, a), by simp⟩

lemma levelList_length_le {l s : ℕ} (hs : 1 ≤ s) :
    ((levelList l s).length : ℝ) ≤ 3 * ((V l : ℝ) / (s : ℝ) ^ 3) := by
  rw [levelList_length, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
  exact mul_le_mul_of_nonneg_left (card_BIdx_le (by omega)) (by norm_num)

lemma levelList_site_l2_le {l s : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3) (x : X l) :
    ((levelList l s).map (fun wa => wa.1 x ^ 2)).sum ≤ 17 / (s : ℝ) ^ 6 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [levelList_map_sum]
  have hinner : ∀ Q : BIdx l s, ∑ _a : Fin 3, wBlock l s Q x ^ 2 = 3 * wBlock l s Q x ^ 2 := fun Q => by
    rw [Fin.sum_univ_three]; ring
  simp_rw [hinner, ← Finset.mul_sum]
  have hfilt : ∑ Q : BIdx l s, wBlock l s Q x ^ 2 =
      ∑ Q ∈ Finset.univ.filter (fun Q : BIdx l s => wBlock l s Q x ≠ 0), wBlock l s Q x ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun Q _ hQ => ?_
    have h0 : wBlock l s Q x = 0 := by
      by_contra hne; exact hQ (Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hne⟩)
    simp [h0]
  rw [hfilt]
  have hpt : ∀ Q : BIdx l s, wBlock l s Q x ^ 2 ≤ 1 / (64 * (s : ℝ) ^ 6) := fun Q => by
    have hle := wBlock_le hs Q x
    have hnn := wBlock_nonneg l s Q x
    rw [sq]
    have hsq := mul_le_mul hle hle hnn (by positivity)
    exact hsq.trans_eq (by field_simp [hs_pos.ne']; ring)
  calc 3 * ∑ Q ∈ Finset.univ.filter (fun Q : BIdx l s => wBlock l s Q x ≠ 0), wBlock l s Q x ^ 2
      ≤ 3 * ∑ _Q ∈ Finset.univ.filter (fun Q : BIdx l s => wBlock l s Q x ≠ 0), (1 / (64 * (s : ℝ) ^ 6)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Q _ => hpt Q) (by norm_num)
    _ = 3 * (((Finset.univ.filter (fun Q : BIdx l s => wBlock l s Q x ≠ 0)).card : ℝ) *
          (1 / (64 * (s : ℝ) ^ 6))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * (343 * (1 / (64 * (s : ℝ) ^ 6))) := by
        have hc : ((Finset.univ.filter (fun Q : BIdx l s => wBlock l s Q x ≠ 0)).card : ℝ) ≤ 343 := by
          exact_mod_cast wBlock_site_overlap hs hsl x
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) (by norm_num)
    _ ≤ 17 / (s : ℝ) ^ 6 := by
        rw [show 3 * (343 * (1 / (64 * (s : ℝ) ^ 6))) = (1029 / 64) / (s : ℝ) ^ 6 by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

lemma levelList_edge_grad_l2_le {l s : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3) (e : E l) :
    ((levelList l s).map (fun wa => (wa.1 e.1 - wa.1 (tip e)) ^ 2)).sum ≤ 9 / (s : ℝ) ^ 8 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [levelList_map_sum]
  have hinner : ∀ Q : BIdx l s,
      ∑ _a : Fin 3, (wBlock l s Q e.1 - wBlock l s Q (tip e)) ^ 2 =
        3 * (wBlock l s Q e.1 - wBlock l s Q (tip e)) ^ 2 := fun Q => by
    rw [Fin.sum_univ_three]; ring
  simp_rw [hinner, ← Finset.mul_sum]
  have hfilt : ∑ Q : BIdx l s, (wBlock l s Q e.1 - wBlock l s Q (tip e)) ^ 2 =
      ∑ Q ∈ Finset.univ.filter (fun Q : BIdx l s => wBlock l s Q e.1 ≠ 0 ∨ wBlock l s Q (tip e) ≠ 0),
        (wBlock l s Q e.1 - wBlock l s Q (tip e)) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun Q _ hQ => ?_
    have h0 : wBlock l s Q e.1 = 0 ∧ wBlock l s Q (tip e) = 0 := by
      have hnot : ¬ (wBlock l s Q e.1 ≠ 0 ∨ wBlock l s Q (tip e) ≠ 0) :=
        fun h => hQ (Finset.mem_filter.mpr ⟨Finset.mem_univ Q, h⟩)
      simp only [not_or, not_ne_iff] at hnot
      exact hnot
    simp [h0.1, h0.2]
  rw [hfilt]
  have hpt : ∀ Q : BIdx l s, (wBlock l s Q e.1 - wBlock l s Q (tip e)) ^ 2 ≤ 1 / (256 * (s : ℝ) ^ 8) := fun Q => by
    have hg : |wBlock l s Q e.1 - wBlock l s Q (tip e)| ≤ 1 / (16 * (s : ℝ) ^ 4) := by
      rw [abs_sub_comm]; exact wBlock_grad_le hs Q e
    rw [← sq_abs, sq]
    have hsq := mul_le_mul hg hg (abs_nonneg _) (by positivity)
    exact hsq.trans_eq (by field_simp [hs_pos.ne']; ring)
  calc 3 * ∑ Q ∈ Finset.univ.filter (fun Q : BIdx l s => wBlock l s Q e.1 ≠ 0 ∨ wBlock l s Q (tip e) ≠ 0),
        (wBlock l s Q e.1 - wBlock l s Q (tip e)) ^ 2
      ≤ 3 * ∑ _Q ∈ Finset.univ.filter (fun Q : BIdx l s => wBlock l s Q e.1 ≠ 0 ∨ wBlock l s Q (tip e) ≠ 0),
          (1 / (256 * (s : ℝ) ^ 8)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Q _ => hpt Q) (by norm_num)
    _ = 3 * (((Finset.univ.filter (fun Q : BIdx l s => wBlock l s Q e.1 ≠ 0 ∨ wBlock l s Q (tip e) ≠ 0)).card : ℝ) *
          (1 / (256 * (s : ℝ) ^ 8))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * (686 * (1 / (256 * (s : ℝ) ^ 8))) := by
        have hc : ((Finset.univ.filter (fun Q : BIdx l s =>
            wBlock l s Q e.1 ≠ 0 ∨ wBlock l s Q (tip e) ≠ 0)).card : ℝ) ≤ 686 := by
          exact_mod_cast wBlock_edge_overlap hs hsl e
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) (by norm_num)
    _ ≤ 9 / (s : ℝ) ^ 8 := by
        rw [show 3 * (686 * (1 / (256 * (s : ℝ) ^ 8))) = (2058 / 256) / (s : ℝ) ^ 8 by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

lemma levelList_edge_active_count_le {l s : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3) (e : E l) :
    ((levelList l s).filter (fun wa => decide (wa.1 e.1 ≠ 0 ∨ wa.1 (tip e) ≠ 0))).length ≤ 2058 := by
  have hcast : (((levelList l s).filter (fun wa => decide (wa.1 e.1 ≠ 0 ∨ wa.1 (tip e) ≠ 0))).length : ℝ) =
      ((levelList l s).map (fun wa => if wa.1 e.1 ≠ 0 ∨ wa.1 (tip e) ≠ 0 then (1 : ℝ) else 0)).sum := by
    generalize levelList l s = L
    induction L with
    | nil => simp
    | cons wa L' ih =>
      by_cases h : wa.1 e.1 ≠ 0 ∨ wa.1 (tip e) ≠ 0
      · simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq, h,
          ite_true, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
        ring
      · simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq, h,
          ite_false, ih, zero_add]
  have hle : (((levelList l s).filter (fun wa => decide (wa.1 e.1 ≠ 0 ∨ wa.1 (tip e) ≠ 0))).length : ℝ) ≤ 2058 := by
    rw [hcast, levelList_map_sum]
    have hinner : ∀ Q : BIdx l s,
        ∑ _a : Fin 3, (if wBlock l s Q e.1 ≠ 0 ∨ wBlock l s Q (tip e) ≠ 0 then (1 : ℝ) else 0) =
          3 * (if wBlock l s Q e.1 ≠ 0 ∨ wBlock l s Q (tip e) ≠ 0 then (1 : ℝ) else 0) := fun Q => by
      rw [Fin.sum_univ_three]; split_ifs <;> ring
    simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc : ((Finset.univ.filter (fun Q : BIdx l s =>
        wBlock l s Q e.1 ≠ 0 ∨ wBlock l s Q (tip e) ≠ 0)).card : ℝ) ≤ 686 := by
      exact_mod_cast wBlock_edge_overlap hs hsl e
    linarith
  exact_mod_cast hle

noncomputable def levelStep {l : ℕ} {Ω : Type*} [Fintype Ω] (s M : ℕ) (E : Ensemble l Ω) :
    Ensemble l (Ω × SeqRec M (levelList l s).length) :=
  applyList M (levelList l s) E

noncomputable def levelY (l s M : ℕ) (r : SeqRec M (levelList l s).length) (Q : BIdx l s) : Vec3 :=
  fun a => yGrid M (readRec r (idxOf l s Q a))

noncomputable def levelN (l s M : ℕ) (r : SeqRec M (levelList l s).length) (Q : BIdx l s) : Vec3 :=
  unitOfVec (levelY l s M r Q)

lemma levelStep_H_R_drift {l s M : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3)
    {Ω : Type*} [Fintype Ω] (Ens : Ensemble l Ω) :
    |(levelStep s M Ens).avgExpR (H_R l) - Ens.avgExpR (H_R l)| ≤
      27 * (V l : ℝ) * (M : ℝ) ^ 2 / (s : ℝ) ^ 8 := by
  refine (applyList_H_R_drift M (levelList l s) Ens).trans ?_
  have hsum : ∑ e : E l, ((levelList l s).map (fun wa => (wa.1 e.1 - wa.1 (tip e)) ^ 2)).sum ≤
      (3 * (V l : ℝ)) * (9 / (s : ℝ) ^ 8) := by
    calc ∑ e : E l, ((levelList l s).map (fun wa => (wa.1 e.1 - wa.1 (tip e)) ^ 2)).sum
        ≤ ∑ _e : E l, (9 / (s : ℝ) ^ 8) := Finset.sum_le_sum fun e _ => levelList_edge_grad_l2_le hs hsl e
      _ = (Fintype.card (E l) : ℝ) * (9 / (s : ℝ) ^ 8) := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
      _ = (3 * (V l : ℝ)) * (9 / (s : ℝ) ^ 8) := by
          have hc : (Fintype.card (E l) : ℝ) = 3 * (V l : ℝ) := by
            unfold E; rw [Fintype.card_prod, card_X, Fintype.card_fin]; push_cast; ring
          rw [hc]
  calc (M : ℝ) ^ 2 * ∑ e : E l, ((levelList l s).map (fun wa => (wa.1 e.1 - wa.1 (tip e)) ^ 2)).sum
      ≤ (M : ℝ) ^ 2 * ((3 * (V l : ℝ)) * (9 / (s : ℝ) ^ 8)) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = 27 * (V l : ℝ) * (M : ℝ) ^ 2 / (s : ℝ) ^ 8 := by ring

lemma levelStep_relEnt_uncond {l s M : ℕ} (hs : 1 ≤ s) (β : ℝ)
    {Ω : Type*} [Fintype Ω] (E : Ensemble l Ω) :
    (levelStep s M E).avgRelEnt β ≤
      E.avgRelEnt β + β * ((levelStep s M E).avgExpR (H_R l) - E.avgExpR (H_R l)) +
        3 * ((V l : ℝ) / (s : ℝ) ^ 3) * Real.log ((8 * M + 1 : ℕ) : ℝ) := by
  unfold levelStep
  refine (applyList_relEnt_uncond M β (levelList l s) E).trans ?_
  have hlog_nn : 0 ≤ Real.log ((8 * M + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 8 * M + 1 by omega))
  have hmul := mul_le_mul_of_nonneg_right (levelList_length_le (l := l) hs) hlog_nn
  linarith

lemma levelStep_relEnt_pred {l s M : ℕ} (hs : 1 ≤ s) (hM : 1 ≤ M) (β : ℝ)
    {Ω : Type*} [Fintype Ω] (E : Ensemble l Ω) (predQ : Ω → BIdx l s → Vec3) :
    (levelStep s M E).avgRelEnt β ≤
      E.avgRelEnt β + β * ((levelStep s M E).avgExpR (H_R l) - E.avgExpR (H_R l)) +
        3 * ((V l : ℝ) / (s : ℝ) ^ 3) * Real.log 10 +
        (M : ℝ) ^ 2 * ∑ Q : BIdx l s, ∑ ωr : Ω × SeqRec M (levelList l s).length,
          (levelStep s M E).prob ωr * vnormSq (fun a => levelY l s M ωr.2 Q a - predQ ωr.1 Q a) := by
  let pred : Fin (levelList l s).length → Ω → ℝ := fun i ω =>
    let Qa := (idxEquiv l s).symm i
    predQ ω Qa.1 Qa.2
  have hbase := applyList_relEnt_pred hM β (levelList l s) E pred
  have hlog10_nn : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hlen := mul_le_mul_of_nonneg_right (levelList_length_le (l := l) hs) hlog10_nn
  have hsum_eq : ∑ i : Fin (levelList l s).length, ∑ ωr : Ω × SeqRec M (levelList l s).length,
      (levelStep s M E).prob ωr * (yGrid M (readRec ωr.2 i) - pred i ωr.1) ^ 2 =
      ∑ Q : BIdx l s, ∑ ωr : Ω × SeqRec M (levelList l s).length,
        (levelStep s M E).prob ωr * vnormSq (fun a => levelY l s M ωr.2 Q a - predQ ωr.1 Q a) := by
    rw [← Fintype.sum_equiv (idxEquiv l s)
      (fun Qa : BIdx l s × Fin 3 => ∑ ωr : Ω × SeqRec M (levelList l s).length,
        (levelStep s M E).prob ωr * (yGrid M (readRec ωr.2 (idxEquiv l s Qa)) - pred (idxEquiv l s Qa) ωr.1) ^ 2)
      _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ωr _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    unfold vnormSq vdot levelY
    refine Finset.sum_congr rfl fun a _ => ?_
    have hp : pred (idxEquiv l s (Q, a)) ωr.1 = predQ ωr.1 Q a := by
      dsimp only [pred]; rw [Equiv.symm_apply_apply]
    rw [hp, idxEquiv_apply, sq]
  change (levelStep s M E).avgRelEnt β ≤
    E.avgRelEnt β + β * ((levelStep s M E).avgExpR (H_R l) - E.avgExpR (H_R l)) +
    ((levelList l s).length : ℝ) * Real.log 10 +
    (M : ℝ) ^ 2 * ∑ i : Fin (levelList l s).length, ∑ ωr : Ω × SeqRec M (levelList l s).length,
      (levelStep s M E).prob ωr * (yGrid M (readRec ωr.2 i) - pred i ωr.1) ^ 2 at hbase
  rw [hsum_eq] at hbase
  linarith

lemma levelStep_read_accuracy_sum {l s M : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3) (hM : 1 ≤ M)
    {Ω : Type*} [Fintype Ω] (E : Ensemble l Ω) :
    ∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
      ∑ Q : BIdx l s, ((block l s Q).card : ℝ) *
        ∑ a : Fin 3, qExpR ((levelStep s M E).state ωr)
          ((F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1) *
           (F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1)) ≤
      (V l : ℝ) * (144 / (M : ℝ) ^ 2 + 9792 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6) := by
  have hQ_acc : ∀ Q : BIdx l s, ∀ a : Fin 3,
      ∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
        qExpR ((levelStep s M E).state ωr)
          ((F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1) *
           (F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1)) ≤
        48 / (M : ℝ) ^ 2 + 3264 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6 := fun Q a => by
    have hacc := applyList_read_accuracy hM (levelList l s) E (idxOf l s Q a) (17 / (s : ℝ) ^ 6)
      (by rw [levelList_get_idxOf]; exact wBlock_nonneg l s Q)
      (by rw [levelList_get_idxOf]; exact wBlock_sum_one hs hsl Q)
      (fun x => levelList_site_l2_le hs hsl x)
    rw [levelList_get_idxOf] at hacc
    exact hacc.trans_eq (by ring)
  have hcard_sum : ∑ Q : BIdx l s, ((block l s Q).card : ℝ) = (V l : ℝ) := by
    have hnat : ∑ Q : BIdx l s, (block l s Q).card = V l := by
      rw [← Finset.card_biUnion (fun Q1 _ Q2 _ hne => block_disjoint (by omega) (by omega) hne),
        block_cover l s (by omega) (by omega), Finset.card_univ, card_X]
    exact_mod_cast hnat
  have hswap : ∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
      ∑ Q : BIdx l s, ((block l s Q).card : ℝ) *
        ∑ a : Fin 3, qExpR ((levelStep s M E).state ωr)
          ((F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1) *
           (F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1)) =
      ∑ Q : BIdx l s, ((block l s Q).card : ℝ) *
        ∑ a : Fin 3, ∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
          qExpR ((levelStep s M E).state ωr)
            ((F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1) *
             (F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1)) := by
    calc ∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
          ∑ Q : BIdx l s, ((block l s Q).card : ℝ) *
            ∑ a : Fin 3, qExpR ((levelStep s M E).state ωr)
              ((F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1) *
               (F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1))
        = ∑ ωr : Ω × SeqRec M (levelList l s).length, ∑ Q : BIdx l s, ∑ a : Fin 3,
            (levelStep s M E).prob ωr * ((block l s Q).card : ℝ) *
              qExpR ((levelStep s M E).state ωr)
                ((F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1) *
                 (F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1)) := by
          refine Finset.sum_congr rfl fun ωr _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Q _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ Q : BIdx l s, ∑ ωr : Ω × SeqRec M (levelList l s).length, ∑ a : Fin 3,
            (levelStep s M E).prob ωr * ((block l s Q).card : ℝ) *
              qExpR ((levelStep s M E).state ωr)
                ((F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1) *
                 (F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1)) := Finset.sum_comm
      _ = ∑ Q : BIdx l s, ∑ a : Fin 3, ∑ ωr : Ω × SeqRec M (levelList l s).length,
            (levelStep s M E).prob ωr * ((block l s Q).card : ℝ) *
              qExpR ((levelStep s M E).state ωr)
                ((F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1) *
                 (F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1)) :=
          Finset.sum_congr rfl fun Q _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun Q _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ωr _ => by ring
  rw [hswap]
  calc ∑ Q : BIdx l s, ((block l s Q).card : ℝ) *
        ∑ a : Fin 3, ∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
          qExpR ((levelStep s M E).state ωr)
            ((F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1) *
             (F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1))
      ≤ ∑ Q : BIdx l s, ((block l s Q).card : ℝ) *
          (3 * (48 / (M : ℝ) ^ 2 + 3264 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6)) := by
        refine Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        calc ∑ a : Fin 3, _ ≤ ∑ _a : Fin 3, (48 / (M : ℝ) ^ 2 + 3264 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6) :=
              Finset.sum_le_sum fun a _ => hQ_acc Q a
          _ = 3 * (48 / (M : ℝ) ^ 2 + 3264 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6) := by
              rw [Fin.sum_univ_three]; ring
    _ = (V l : ℝ) * (144 / (M : ℝ) ^ 2 + 9792 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6) := by
        rw [← Finset.sum_mul, hcard_sum]; ring

theorem levelStep_fl7_bound {l s M : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3) (hM : 1 ≤ M)
    {Ω : Type*} [Fintype Ω] (E : Ensemble l Ω) :
    ∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
      ∑ Q : BIdx l s,
        ((∑ z ∈ blockPlus l s Q, q_site l ((levelStep s M E).state ωr) z (levelN l s M ωr.2 Q)) +
         ((block l s Q).card : ℝ) * vnormSq (fun a => levelY l s M ωr.2 Q a - levelN l s M ωr.2 Q a)) ≤
      4320 * (V l : ℝ) * (144 / (M : ℝ) ^ 2 + 9792 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6) +
      35000000000 * (s : ℝ) ^ 2 * (levelStep s M E).avgExpR (H_R l) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpt : ∀ ωr : Ω × SeqRec M (levelList l s).length,
      ∑ Q : BIdx l s,
        ((∑ z ∈ blockPlus l s Q, q_site l ((levelStep s M E).state ωr) z (levelN l s M ωr.2 Q)) +
         ((block l s Q).card : ℝ) * vnormSq (fun a => levelY l s M ωr.2 Q a - levelN l s M ωr.2 Q a)) ≤
      4320 * ∑ Q : BIdx l s, ((block l s Q).card : ℝ) *
        ∑ a : Fin 3, qExpR ((levelStep s M E).state ωr)
          ((F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1) *
           (F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1)) +
      35000000000 * (s : ℝ) ^ 2 * qExpR ((levelStep s M E).state ωr) (H_R l) := fun ωr => by
    set τ := (levelStep s M E).state ωr
    have hτ := (levelStep s M E).state_dens ωr
    have hQ_trans : ∀ Q : BIdx l s,
        ∑ z ∈ blockPlus l s Q, q_site l τ z (levelN l s M ωr.2 Q) ≤
        432 * ((block l s Q).card : ℝ) * (∑ x : X l, wBlock l s Q x * q_site l τ x (levelN l s M ωr.2 Q)) +
        8 * ∑ x ∈ blockPlus l s Q, ∑ z ∈ blockPlus l s Q, wBlock l s Q x * qExpR τ (h_bond l x z) := fun Q => by
      have hz_le : ∀ z ∈ blockPlus l s Q,
          q_site l τ z (levelN l s M ωr.2 Q) ≤
          2 * (∑ x : X l, wBlock l s Q x * q_site l τ x (levelN l s M ωr.2 Q)) +
          8 * ∑ x ∈ blockPlus l s Q, wBlock l s Q x * qExpR τ (h_bond l x z) := fun z _ => by
        have hw1 : ∑ x ∈ blockPlus l s Q, wBlock l s Q x = 1 := by
          rw [← wBlock_sum_one hs hsl Q]
          refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
          by_contra hne; exact hx (wBlock_supp_blockPlus hs hsl hne)
        have hw_q : ∑ x ∈ blockPlus l s Q, wBlock l s Q x * q_site l τ x (levelN l s M ωr.2 Q) =
            ∑ x : X l, wBlock l s Q x * q_site l τ x (levelN l s M ωr.2 Q) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
          have h0 : wBlock l s Q x = 0 := by
            by_contra hne; exact hx (wBlock_supp_blockPlus hs hsl hne)
          simp [h0]
        calc q_site l τ z (levelN l s M ωr.2 Q)
            = ∑ x ∈ blockPlus l s Q, wBlock l s Q x * q_site l τ z (levelN l s M ωr.2 Q) := by
                rw [← Finset.sum_mul, hw1, one_mul]
          _ ≤ ∑ x ∈ blockPlus l s Q, wBlock l s Q x *
                (2 * q_site l τ x (levelN l s M ωr.2 Q) + 8 * qExpR τ (h_bond l x z)) :=
                Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
                  (q_site_transport_all l hτ x z (unitOfVec_normSq _)) (wBlock_nonneg l s Q x)
          _ = 2 * (∑ x ∈ blockPlus l s Q, wBlock l s Q x * q_site l τ x (levelN l s M ωr.2 Q)) +
              8 * (∑ x ∈ blockPlus l s Q, wBlock l s Q x * qExpR τ (h_bond l x z)) := by
                have hsplit : ∀ x : X l, wBlock l s Q x *
                    (2 * q_site l τ x (levelN l s M ωr.2 Q) + 8 * qExpR τ (h_bond l x z)) =
                    2 * (wBlock l s Q x * q_site l τ x (levelN l s M ωr.2 Q)) +
                    8 * (wBlock l s Q x * qExpR τ (h_bond l x z)) := fun x => by ring
                simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = _ := by rw [hw_q]
      have hcard_bp : ((blockPlus l s Q).card : ℝ) ≤ 216 * ((block l s Q).card : ℝ) := by
        have hbp : (blockPlus l s Q).card = (6 * s) ^ 3 := pBox_card _ (by omega)
        have hge : s ^ 3 ≤ (block l s Q).card := block_card_ge (by omega) (by omega) Q
        have hnat : (blockPlus l s Q).card ≤ 216 * (block l s Q).card := by
          rw [hbp]; rw [show (6 * s) ^ 3 = 216 * s ^ 3 by ring]
          exact Nat.mul_le_mul_left 216 hge
        exact_mod_cast hnat
      have hq_nn : 0 ≤ ∑ x : X l, wBlock l s Q x * q_site l τ x (levelN l s M ωr.2 Q) :=
        Finset.sum_nonneg fun x _ => mul_nonneg (wBlock_nonneg l s Q x)
          (q_site_nonneg l hτ x (unitOfVec_normSq _))
      calc ∑ z ∈ blockPlus l s Q, q_site l τ z (levelN l s M ωr.2 Q)
          ≤ ∑ z ∈ blockPlus l s Q,
              (2 * (∑ x : X l, wBlock l s Q x * q_site l τ x (levelN l s M ωr.2 Q)) +
               8 * ∑ x ∈ blockPlus l s Q, wBlock l s Q x * qExpR τ (h_bond l x z)) :=
            Finset.sum_le_sum hz_le
        _ = ((blockPlus l s Q).card : ℝ) * (2 * (∑ x : X l, wBlock l s Q x * q_site l τ x (levelN l s M ωr.2 Q))) +
            8 * ∑ z ∈ blockPlus l s Q, ∑ x ∈ blockPlus l s Q, wBlock l s Q x * qExpR τ (h_bond l x z) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        _ ≤ (216 * ((block l s Q).card : ℝ)) * (2 * (∑ x : X l, wBlock l s Q x * q_site l τ x (levelN l s M ωr.2 Q))) +
            8 * ∑ x ∈ blockPlus l s Q, ∑ z ∈ blockPlus l s Q, wBlock l s Q x * qExpR τ (h_bond l x z) := by
            rw [Finset.sum_comm (s := blockPlus l s Q) (t := blockPlus l s Q)]
            have hm := mul_le_mul_of_nonneg_right hcard_bp (by linarith : 0 ≤ 2 * (∑ x : X l, wBlock l s Q x * q_site l τ x (levelN l s M ωr.2 Q)))
            linarith
        _ = _ := by ring
    have hQ_comb : ∀ Q : BIdx l s,
        (∑ z ∈ blockPlus l s Q, q_site l τ z (levelN l s M ωr.2 Q)) +
        ((block l s Q).card : ℝ) * vnormSq (fun a => levelY l s M ωr.2 Q a - levelN l s M ωr.2 Q a) ≤
        4320 * ((block l s Q).card : ℝ) *
          ∑ a : Fin 3, qExpR τ ((F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1) *
            (F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1)) +
        8640 * ((block l s Q).card : ℝ) *
          (∑ x : X l, ∑ z : X l, wBlock l s Q x * wBlock l s Q z * qExpR τ (h_bond l x z)) +
        8 * ∑ x ∈ blockPlus l s Q, ∑ z ∈ blockPlus l s Q, wBlock l s Q x * qExpR τ (h_bond l x z) := fun Q => by
      have hba : (∑ x : X l, wBlock l s Q x * q_site l τ x (levelN l s M ωr.2 Q)) +
          vnormSq (fun a => levelY l s M ωr.2 Q a - levelN l s M ωr.2 Q a) ≤
          10 * (∑ a : Fin 3, qExpR τ ((F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1) *
            (F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1))) +
          20 * (∑ x : X l, ∑ z : X l, wBlock l s Q x * wBlock l s Q z * qExpR τ (h_bond l x z)) :=
        block_align_from_F_sq l hτ (wBlock l s Q) (wBlock_nonneg l s Q)
          (wBlock_sum_one hs hsl Q) (levelY l s M ωr.2 Q)
      have hvn_nn : 0 ≤ vnormSq (fun a => levelY l s M ωr.2 Q a - levelN l s M ωr.2 Q a) :=
        vnormSq_nonneg _
      have hcard_nn : (0 : ℝ) ≤ ((block l s Q).card : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hba (by linarith : (0 : ℝ) ≤ 432 * ((block l s Q).card : ℝ))
      have htr := hQ_trans Q
      have h1 : ((block l s Q).card : ℝ) * vnormSq (fun a => levelY l s M ωr.2 Q a - levelN l s M ωr.2 Q a) ≤
          432 * ((block l s Q).card : ℝ) * vnormSq (fun a => levelY l s M ωr.2 Q a - levelN l s M ωr.2 Q a) := by
        nlinarith
      have hl_alg : 432 * ((block l s Q).card : ℝ) *
          ((∑ x : X l, wBlock l s Q x * q_site l τ x (levelN l s M ωr.2 Q)) +
            vnormSq (fun a => levelY l s M ωr.2 Q a - levelN l s M ωr.2 Q a)) =
          432 * ((block l s Q).card : ℝ) * (∑ x : X l, wBlock l s Q x * q_site l τ x (levelN l s M ωr.2 Q)) +
          432 * ((block l s Q).card : ℝ) * vnormSq (fun a => levelY l s M ωr.2 Q a - levelN l s M ωr.2 Q a) := by
        ring
      have hr_alg : 432 * ((block l s Q).card : ℝ) *
          (10 * (∑ a : Fin 3, qExpR τ ((F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1) *
              (F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1))) +
           20 * (∑ x : X l, ∑ z : X l, wBlock l s Q x * wBlock l s Q z * qExpR τ (h_bond l x z))) =
          4320 * ((block l s Q).card : ℝ) *
            (∑ a : Fin 3, qExpR τ ((F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1) *
              (F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1))) +
          8640 * ((block l s Q).card : ℝ) *
            (∑ x : X l, ∑ z : X l, wBlock l s Q x * wBlock l s Q z * qExpR τ (h_bond l x z)) := by
        ring
      linarith
    have hsum1 := sum_block_wBlock_pair_h_bond_le hs hsl hτ
    have hsum2 := sum_blockPlus_pair_h_bond_le hs hsl hτ
    have hHR_nn : 0 ≤ qExpR τ (H_R l) := by
      rw [qExpR_H_R_eq_sum]; exact Finset.sum_nonneg fun e _ => qExpR_h_bond_nonneg hτ e.1 (tip e)
    calc ∑ Q : BIdx l s,
          ((∑ z ∈ blockPlus l s Q, q_site l τ z (levelN l s M ωr.2 Q)) +
           ((block l s Q).card : ℝ) * vnormSq (fun a => levelY l s M ωr.2 Q a - levelN l s M ωr.2 Q a))
        ≤ ∑ Q : BIdx l s,
            (4320 * ((block l s Q).card : ℝ) *
              ∑ a : Fin 3, qExpR τ ((F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1) *
                (F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1)) +
            8640 * ((block l s Q).card : ℝ) *
              (∑ x : X l, ∑ z : X l, wBlock l s Q x * wBlock l s Q z * qExpR τ (h_bond l x z)) +
            8 * ∑ x ∈ blockPlus l s Q, ∑ z ∈ blockPlus l s Q, wBlock l s Q x * qExpR τ (h_bond l x z)) :=
          Finset.sum_le_sum fun Q _ => hQ_comb Q
      _ = 4320 * (∑ Q : BIdx l s, ((block l s Q).card : ℝ) *
            ∑ a : Fin 3, qExpR τ ((F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1) *
              (F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1))) +
          8640 * (∑ Q : BIdx l s, ((block l s Q).card : ℝ) *
            (∑ x : X l, ∑ z : X l, wBlock l s Q x * wBlock l s Q z * qExpR τ (h_bond l x z))) +
          8 * (∑ Q : BIdx l s, ∑ x ∈ blockPlus l s Q, ∑ z ∈ blockPlus l s Q,
            wBlock l s Q x * qExpR τ (h_bond l x z)) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1; congr 1
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun Q _ => by ring
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun Q _ => by ring
      _ ≤ 4320 * (∑ Q : BIdx l s, ((block l s Q).card : ℝ) *
            ∑ a : Fin 3, qExpR τ ((F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1) *
              (F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1))) +
          35000000000 * (s : ℝ) ^ 2 * qExpR τ (H_R l) := by
          have hs2HR_nn : 0 ≤ (s : ℝ) ^ 2 * qExpR τ (H_R l) := mul_nonneg (sq_nonneg _) hHR_nn
          linarith
  have havg := Finset.sum_le_sum fun ωr (_ : ωr ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hpt ωr) ((levelStep s M E).prob_nn ωr)
  have hrhs : ∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
      (4320 * ∑ Q : BIdx l s, ((block l s Q).card : ℝ) *
        ∑ a : Fin 3, qExpR ((levelStep s M E).state ωr)
          ((F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1) *
           (F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1)) +
       35000000000 * (s : ℝ) ^ 2 * qExpR ((levelStep s M E).state ωr) (H_R l)) =
      4320 * (∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
        ∑ Q : BIdx l s, ((block l s Q).card : ℝ) *
          ∑ a : Fin 3, qExpR ((levelStep s M E).state ωr)
            ((F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1) *
             (F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1))) +
      35000000000 * (s : ℝ) ^ 2 * (levelStep s M E).avgExpR (H_R l) := by
    have hsplit : ∀ ωr : Ω × SeqRec M (levelList l s).length,
        (levelStep s M E).prob ωr *
          (4320 * ∑ Q : BIdx l s, ((block l s Q).card : ℝ) *
            ∑ a : Fin 3, qExpR ((levelStep s M E).state ωr)
              ((F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1) *
               (F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1)) +
           35000000000 * (s : ℝ) ^ 2 * qExpR ((levelStep s M E).state ωr) (H_R l)) =
        4320 * ((levelStep s M E).prob ωr *
          ∑ Q : BIdx l s, ((block l s Q).card : ℝ) *
            ∑ a : Fin 3, qExpR ((levelStep s M E).state ωr)
              ((F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1) *
               (F_op l (wBlock l s Q) a - (levelY l s M ωr.2 Q a : ℂ) • 1))) +
        (35000000000 * (s : ℝ) ^ 2) * ((levelStep s M E).prob ωr *
          qExpR ((levelStep s M E).state ωr) (H_R l)) := fun ωr => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  rw [hrhs] at havg
  have hacc := levelStep_read_accuracy_sum hs hsl hM E
  linarith

lemma levelStep_cond_q_site_drift {l s M : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3)
    {Ω : Type*} [Fintype Ω] (E : Ensemble l Ω) (ω : Ω) (x : X l)
    {n : Vec3} (hn : vnormSq n = 1) :
    |∑ r : SeqRec M (levelList l s).length, (levelStep s M E).prob (ω, r) *
        q_site l ((levelStep s M E).state (ω, r)) x n -
      E.prob ω * q_site l (E.state ω) x n| ≤
      E.prob ω * (136 * Real.sqrt 3 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6) := by
  have hq_exp : ∀ {τ : Mat l} (hτ : IsDensity τ),
      q_site l τ x n = 1 - ∑ a : Fin 3, n a * qExpR τ (sigma l x a) := fun hτ => by
    rw [q_site_eq_one_sub_vdot l hτ x]; rfl
  have hlhs : ∑ r : SeqRec M (levelList l s).length, (levelStep s M E).prob (ω, r) *
        q_site l ((levelStep s M E).state (ω, r)) x n -
      E.prob ω * q_site l (E.state ω) x n =
      -(∑ a : Fin 3, n a * (∑ r : SeqRec M (levelList l s).length,
          (levelStep s M E).prob (ω, r) * qExpR ((levelStep s M E).state (ω, r)) (sigma l x a) -
        E.prob ω * qExpR (E.state ω) (sigma l x a))) := by
    have h1 : ∀ r : SeqRec M (levelList l s).length,
        (levelStep s M E).prob (ω, r) * q_site l ((levelStep s M E).state (ω, r)) x n =
        (levelStep s M E).prob (ω, r) - ∑ a : Fin 3, n a *
          ((levelStep s M E).prob (ω, r) * qExpR ((levelStep s M E).state (ω, r)) (sigma l x a)) := fun r => by
      rw [hq_exp ((levelStep s M E).state_dens (ω, r)), mul_sub, mul_one, Finset.mul_sum]
      refine congrArg ((levelStep s M E).prob (ω, r) - ·) ?_
      exact Finset.sum_congr rfl fun a _ => by ring
    have h2 : E.prob ω * q_site l (E.state ω) x n =
        E.prob ω - ∑ a : Fin 3, n a * (E.prob ω * qExpR (E.state ω) (sigma l x a)) := by
      rw [hq_exp (E.state_dens ω), mul_sub, mul_one, Finset.mul_sum]
      refine congrArg (E.prob ω - ·) ?_
      exact Finset.sum_congr rfl fun a _ => by ring
    have hmarg : ∑ r : SeqRec M (levelList l s).length, (levelStep s M E).prob (ω, r) = E.prob ω :=
      applyList_marginal M (levelList l s) E ω
    simp_rw [h1, Finset.sum_sub_distrib, hmarg]
    rw [Finset.sum_comm, h2]
    have hsub : ∀ a : Fin 3,
        (∑ r : SeqRec M (levelList l s).length,
          n a * ((levelStep s M E).prob (ω, r) * qExpR ((levelStep s M E).state (ω, r)) (sigma l x a))) -
        n a * (E.prob ω * qExpR (E.state ω) (sigma l x a)) =
        n a * ((∑ r : SeqRec M (levelList l s).length,
          (levelStep s M E).prob (ω, r) * qExpR ((levelStep s M E).state (ω, r)) (sigma l x a)) -
          E.prob ω * qExpR (E.state ω) (sigma l x a)) := fun a => by
      rw [← Finset.mul_sum, mul_sub]
    have hcomb : (E.prob ω - ∑ a : Fin 3, ∑ r : SeqRec M (levelList l s).length,
          n a * ((levelStep s M E).prob (ω, r) * qExpR ((levelStep s M E).state (ω, r)) (sigma l x a))) -
        (E.prob ω - ∑ a : Fin 3, n a * (E.prob ω * qExpR (E.state ω) (sigma l x a))) =
        -(∑ a : Fin 3, ((∑ r : SeqRec M (levelList l s).length,
          n a * ((levelStep s M E).prob (ω, r) * qExpR ((levelStep s M E).state (ω, r)) (sigma l x a))) -
          n a * (E.prob ω * qExpR (E.state ω) (sigma l x a)))) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hcomb]
    refine congrArg Neg.neg ?_
    exact Finset.sum_congr rfl fun a _ => hsub a
  rw [hlhs, abs_neg]
  have ha_bd : ∀ a : Fin 3,
      |∑ r : SeqRec M (levelList l s).length,
          (levelStep s M E).prob (ω, r) * qExpR ((levelStep s M E).state (ω, r)) (sigma l x a) -
        E.prob ω * qExpR (E.state ω) (sigma l x a)| ≤
      E.prob ω * (136 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6) := fun a => by
    have hd := applyList_cond_supp_drift M (levelList l s) E ω (sigma l x a) (isSupportedOn_sigma l x a)
    simp only [Finset.card_singleton, pow_one, Finset.sum_singleton, sq_abs] at hd
    have h1 : 2 * (4 : ℝ) * (M : ℝ) ^ 2 * opNorm (sigma l x a) ≤ 8 * (M : ℝ) ^ 2 := by
      nlinarith [sigma_opNorm_le l x a, sq_nonneg (M : ℝ), opNorm_nonneg (sigma l x a)]
    have hl2 := levelList_site_l2_le hs hsl x
    have hls_nn : 0 ≤ ((levelList l s).map (fun wa => wa.1 x ^ 2)).sum := by
      rw [levelList_map_sum]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hprod : 2 * (4 : ℝ) * (M : ℝ) ^ 2 * opNorm (sigma l x a) *
        ((levelList l s).map (fun wa => wa.1 x ^ 2)).sum ≤ 136 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6 := by
      have hm := mul_le_mul h1 hl2 hls_nn (by positivity)
      exact hm.trans_eq (by ring)
    exact hd.trans (mul_le_mul_of_nonneg_left hprod (E.prob_nn ω))
  have hsum_abs_n : ∑ a : Fin 3, |n a| ≤ Real.sqrt 3 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
      (fun _ => (1 : ℝ)) (fun a => |n a|)
    have h1 : ∑ _a : Fin 3, (1 : ℝ) ^ 2 = 3 := by simp [Fin.sum_univ_three]
    have h2 : ∑ a : Fin 3, |n a| ^ 2 = 1 := by
      simp_rw [sq_abs]; unfold vnormSq vdot at hn
      exact (Finset.sum_congr rfl fun a _ => sq (n a)).trans hn
    simp_rw [one_mul] at hcs
    rw [h1, h2, mul_one] at hcs
    have hnn : 0 ≤ ∑ a : Fin 3, |n a| := Finset.sum_nonneg fun a _ => abs_nonneg _
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  calc |∑ a : Fin 3, n a * (∑ r : SeqRec M (levelList l s).length,
          (levelStep s M E).prob (ω, r) * qExpR ((levelStep s M E).state (ω, r)) (sigma l x a) -
        E.prob ω * qExpR (E.state ω) (sigma l x a))|
      ≤ ∑ a : Fin 3, |n a| * |∑ r : SeqRec M (levelList l s).length,
          (levelStep s M E).prob (ω, r) * qExpR ((levelStep s M E).state (ω, r)) (sigma l x a) -
        E.prob ω * qExpR (E.state ω) (sigma l x a)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => le_of_eq (abs_mul _ _))
    _ ≤ ∑ a : Fin 3, |n a| * (E.prob ω * (136 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6)) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ha_bd a) (abs_nonneg _)
    _ = (∑ a : Fin 3, |n a|) * (E.prob ω * (136 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6)) := (Finset.sum_mul _ _ _).symm
    _ ≤ Real.sqrt 3 * (E.prob ω * (136 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6)) :=
        mul_le_mul_of_nonneg_right hsum_abs_n (mul_nonneg (E.prob_nn ω) (by positivity))
    _ = E.prob ω * (136 * Real.sqrt 3 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6) := by ring

noncomputable def blockRep {l s : ℕ} (hs : 1 ≤ s) (hsl : s ≤ l + 3) (Q : BIdx l s) : X l :=
  Classical.choose (Finset.card_pos.mp (lt_of_lt_of_le (by positivity : 0 < s ^ 3)
    (block_card_ge (by omega) hsl Q)))

lemma blockRep_mem {l s : ℕ} (hs : 1 ≤ s) (hsl : s ≤ l + 3) (Q : BIdx l s) :
    blockRep hs hsl Q ∈ block l s Q :=
  Classical.choose_spec (Finset.card_pos.mp (lt_of_lt_of_le (by positivity : 0 < s ^ 3)
    (block_card_ge (by omega) hsl Q)))

lemma sum_block_of_finer_le_blockPlus {l s sPrev : ℕ}
    (hs : 1 ≤ s) (hss : s ≤ sPrev) (hslP : 8 * sPrev ≤ l + 3)
    (f : BIdx l sPrev → X l → ℝ) (hf : ∀ Qp x, 0 ≤ f Qp x) :
    ∑ Q : BIdx l s, ∑ x ∈ block l s Q,
        f (blockOf (by omega : 0 < sPrev) (by omega : sPrev ≤ l + 3)
            (blockRep hs (by omega : s ≤ l + 3) Q)) x ≤
      ∑ Qp : BIdx l sPrev, ∑ x ∈ blockPlus l sPrev Qp, f Qp x := by
  let parent : BIdx l s → BIdx l sPrev := fun Q =>
    blockOf (by omega : 0 < sPrev) (by omega : sPrev ≤ l + 3)
      (blockRep hs (by omega : s ≤ l + 3) Q)
  have hsub : ∀ Q : BIdx l s, block l s Q ⊆ blockPlus l sPrev (parent Q) := fun Q =>
    finer_block_subset_blockPlus hs hss hslP
      ⟨blockRep hs (by omega) Q, blockRep_mem hs (by omega) Q,
        mem_block_blockOf (by omega) (by omega) (blockRep hs (by omega) Q)⟩
  have hpart : ∀ Qp : BIdx l sPrev,
      ∑ Q ∈ Finset.univ.filter (fun Q : BIdx l s => parent Q = Qp), ∑ x ∈ block l s Q, f Qp x ≤
        ∑ x ∈ blockPlus l sPrev Qp, f Qp x := fun Qp => by
    rw [← Finset.sum_biUnion (fun Q1 _ Q2 _ hne => block_disjoint (by omega) (by omega) hne)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hf Qp x)
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨Q, hQ, hxQ⟩
    have hpQ : parent Q = Qp := (Finset.mem_filter.mp hQ).2
    rw [← hpQ]
    exact hsub Q hxQ
  calc ∑ Q : BIdx l s, ∑ x ∈ block l s Q, f (parent Q) x
      = ∑ Qp : BIdx l sPrev, ∑ Q ∈ Finset.univ.filter (fun Q : BIdx l s => parent Q = Qp),
          ∑ x ∈ block l s Q, f (parent Q) x :=
        (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    _ = ∑ Qp : BIdx l sPrev, ∑ Q ∈ Finset.univ.filter (fun Q : BIdx l s => parent Q = Qp),
          ∑ x ∈ block l s Q, f Qp x := by
        refine Finset.sum_congr rfl fun Qp _ => Finset.sum_congr rfl fun Q hQ => ?_
        rw [(Finset.mem_filter.mp hQ).2]
    _ ≤ ∑ Qp : BIdx l sPrev, ∑ x ∈ blockPlus l sPrev Qp, f Qp x :=
        Finset.sum_le_sum fun Qp _ => hpart Qp

theorem levelStep_fl8_bound {l s sPrev M : ℕ}
    (hs : 1 ≤ s) (hss : s ≤ sPrev) (hslP : 8 * sPrev ≤ l + 3) (hM : 1 ≤ M)
    {Ω : Type*} [Fintype Ω] (E : Ensemble l Ω)
    (nPrevBlock : Ω → BIdx l sPrev → Vec3)
    (hnPrev : ∀ ω Qp, vnormSq (nPrevBlock ω Qp) = 1) :
    let parent : BIdx l s → BIdx l sPrev := fun Q =>
      blockOf (by omega : 0 < sPrev) (by omega : sPrev ≤ l + 3)
        (blockRep hs (by omega : s ≤ l + 3) Q)
    let predQ : Ω → BIdx l s → Vec3 := fun ω Q => nPrevBlock ω (parent Q)
    let nOldSite : Ω → X l → Vec3 := fun ω x =>
      nPrevBlock ω (blockOf (by omega : 0 < sPrev) (by omega : sPrev ≤ l + 3) x)
    let nNewSite : SeqRec M (levelList l s).length → X l → Vec3 := fun r x =>
      levelN l s M r (blockOf (by omega : 0 < s) (by omega : s ≤ l + 3) x)
    let A_prev : ℝ := ∑ ω : Ω, E.prob ω * ∑ Qp : BIdx l sPrev,
      ∑ x ∈ blockPlus l sPrev Qp, q_site l (E.state ω) x (nPrevBlock ω Qp)
    let A_cur : ℝ := ∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
      ∑ Q : BIdx l s,
        ((∑ z ∈ blockPlus l s Q, q_site l ((levelStep s M E).state ωr) z (levelN l s M ωr.2 Q)) +
         ((block l s Q).card : ℝ) * vnormSq (fun a => levelY l s M ωr.2 Q a - levelN l s M ωr.2 Q a))
    (∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
      ∑ x : X l, vnormSq (fun a => nNewSite ωr.2 x a - nOldSite ωr.1 x a)) ≤
      4 * A_cur + 4 * A_prev + 4 * (V l : ℝ) * (136 * Real.sqrt 3 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6) ∧
    (∑ Q : BIdx l s, ∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
      ((block l s Q).card : ℝ) * vnormSq (fun a => levelY l s M ωr.2 Q a - predQ ωr.1 Q a)) ≤
      10 * A_cur + 8 * A_prev + 8 * (V l : ℝ) * (136 * Real.sqrt 3 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6) := by
  intro parent predQ nOldSite nNewSite A_prev A_cur
  have hsl : 8 * s ≤ l + 3 := by omega
  have hq_new_le : ∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
      ∑ x : X l, q_site l ((levelStep s M E).state ωr) x (nNewSite ωr.2 x) ≤ A_cur := by
    refine Finset.sum_le_sum fun ωr _ => mul_le_mul_of_nonneg_left ?_ ((levelStep s M E).prob_nn ωr)
    have hpart : ∑ x : X l, q_site l ((levelStep s M E).state ωr) x (nNewSite ωr.2 x) =
        ∑ Q : BIdx l s, ∑ x ∈ block l s Q,
          q_site l ((levelStep s M E).state ωr) x (levelN l s M ωr.2 Q) := by
      have hcov : (Finset.univ : Finset (X l)) = (Finset.univ : Finset (BIdx l s)).biUnion (block l s) :=
        (block_cover l s (by omega) (by omega)).symm
      conv_lhs => rw [hcov]
      rw [Finset.sum_biUnion (fun Q1 _ Q2 _ hne => block_disjoint (by omega) (by omega) hne)]
      refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun x hx => ?_
      dsimp only [nNewSite]
      rw [blockOf_eq_of_mem (by omega) (by omega) hx]
    rw [hpart]
    refine Finset.sum_le_sum fun Q _ => ?_
    have h1 : ∑ x ∈ block l s Q, q_site l ((levelStep s M E).state ωr) x (levelN l s M ωr.2 Q) ≤
        ∑ z ∈ blockPlus l s Q, q_site l ((levelStep s M E).state ωr) z (levelN l s M ωr.2 Q) :=
      Finset.sum_le_sum_of_subset_of_nonneg (block_subset_blockPlus hs hsl Q)
        (fun z _ _ => q_site_nonneg l ((levelStep s M E).state_dens ωr) z (unitOfVec_normSq _))
    have h2 : 0 ≤ ((block l s Q).card : ℝ) *
        vnormSq (fun a => levelY l s M ωr.2 Q a - levelN l s M ωr.2 Q a) :=
      mul_nonneg (Nat.cast_nonneg _) (vnormSq_nonneg _)
    linarith
  have hq_old_site_le : ∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
      ∑ x : X l, q_site l ((levelStep s M E).state ωr) x (nOldSite ωr.1 x) ≤
      A_prev + (V l : ℝ) * (136 * Real.sqrt 3 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6) := by
    rw [Fintype.sum_prod_type]
    have hω : ∀ ω : Ω,
        ∑ r : SeqRec M (levelList l s).length, (levelStep s M E).prob (ω, r) *
          ∑ x : X l, q_site l ((levelStep s M E).state (ω, r)) x (nOldSite ω x) ≤
        E.prob ω * (∑ Qp : BIdx l sPrev, ∑ x ∈ blockPlus l sPrev Qp, q_site l (E.state ω) x (nPrevBlock ω Qp)) +
        E.prob ω * ((V l : ℝ) * (136 * Real.sqrt 3 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6)) := fun ω => by
      conv_lhs => simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hx_le : ∀ x : X l,
          ∑ r : SeqRec M (levelList l s).length, (levelStep s M E).prob (ω, r) *
            q_site l ((levelStep s M E).state (ω, r)) x (nOldSite ω x) ≤
          E.prob ω * q_site l (E.state ω) x (nOldSite ω x) +
          E.prob ω * (136 * Real.sqrt 3 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6) := fun x => by
        have hd := levelStep_cond_q_site_drift (M := M) hs hsl E ω x
          (hnPrev ω (blockOf (by omega) (by omega) x))
        linarith [(le_abs_self _).trans hd]
      refine (Finset.sum_le_sum fun x _ => hx_le x).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul]
      have hcov_le : ∑ x : X l, q_site l (E.state ω) x (nOldSite ω x) ≤
          ∑ Qp : BIdx l sPrev, ∑ x ∈ blockPlus l sPrev Qp, q_site l (E.state ω) x (nPrevBlock ω Qp) := by
        have hcov : (Finset.univ : Finset (X l)) = (Finset.univ : Finset (BIdx l sPrev)).biUnion (block l sPrev) :=
          (block_cover l sPrev (by omega) (by omega)).symm
        conv_lhs => rw [hcov]
        rw [Finset.sum_biUnion (fun Q1 _ Q2 _ hne => block_disjoint (by omega) (by omega) hne)]
        refine Finset.sum_le_sum fun Qp _ => ?_
        have heq : ∑ x ∈ block l sPrev Qp, q_site l (E.state ω) x (nOldSite ω x) =
            ∑ x ∈ block l sPrev Qp, q_site l (E.state ω) x (nPrevBlock ω Qp) :=
          Finset.sum_congr rfl fun x hx => by
            dsimp only [nOldSite]; rw [blockOf_eq_of_mem (by omega) (by omega) hx]
        rw [heq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (block_subset_blockPlus (by omega) hslP Qp)
          (fun x _ _ => q_site_nonneg l (E.state_dens ω) x (by
            have h := hnPrev ω Qp; unfold vnormSq vdot at h
            exact (Finset.sum_congr rfl fun a _ => sq _).trans h))
      have hmul := mul_le_mul_of_nonneg_left hcov_le (E.prob_nn ω)
      have hr : (V l : ℝ) * (E.prob ω * (136 * Real.sqrt 3 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6)) =
          E.prob ω * ((V l : ℝ) * (136 * Real.sqrt 3 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6)) := by ring
      linarith
    refine (Finset.sum_le_sum fun ω _ => hω ω).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, E.prob_sum, one_mul]
  have hpart1 : ∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
      ∑ x : X l, vnormSq (fun a => nNewSite ωr.2 x a - nOldSite ωr.1 x a) ≤
      4 * A_cur + 4 * A_prev + 4 * (V l : ℝ) * (136 * Real.sqrt 3 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6) := by
    have hpt : ∀ ωr : Ω × SeqRec M (levelList l s).length, ∀ x : X l,
        vnormSq (fun a => nNewSite ωr.2 x a - nOldSite ωr.1 x a) ≤
        4 * q_site l ((levelStep s M E).state ωr) x (nNewSite ωr.2 x) +
        4 * q_site l ((levelStep s M E).state ωr) x (nOldSite ωr.1 x) := fun ωr x => by
      have hm := qExpR_sigma_normSq_le_one l ((levelStep s M E).state_dens ωr) x
      have hv := vnormSq_unit_sub_unit_le
        (unitOfVec_vnormSq (levelY l s M ωr.2 (blockOf (by omega) (by omega) x)))
        (hnPrev ωr.1 (blockOf (by omega) (by omega) x)) hm
      rw [← q_site_eq_one_sub_vdot l ((levelStep s M E).state_dens ωr) x,
        ← q_site_eq_one_sub_vdot l ((levelStep s M E).state_dens ωr) x] at hv
      exact hv
    have hsum := Finset.sum_le_sum fun ωr (_ : ωr ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (X l))) => hpt ωr x) ((levelStep s M E).prob_nn ωr)
    have hr : ∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
        ∑ x : X l, (4 * q_site l ((levelStep s M E).state ωr) x (nNewSite ωr.2 x) +
          4 * q_site l ((levelStep s M E).state ωr) x (nOldSite ωr.1 x)) =
        4 * (∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
          ∑ x : X l, q_site l ((levelStep s M E).state ωr) x (nNewSite ωr.2 x)) +
        4 * (∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
          ∑ x : X l, q_site l ((levelStep s M E).state ωr) x (nOldSite ωr.1 x)) := by
      have h1 : ∀ ωr : Ω × SeqRec M (levelList l s).length,
          (levelStep s M E).prob ωr * ∑ x : X l,
            (4 * q_site l ((levelStep s M E).state ωr) x (nNewSite ωr.2 x) +
             4 * q_site l ((levelStep s M E).state ωr) x (nOldSite ωr.1 x)) =
          4 * ((levelStep s M E).prob ωr * ∑ x : X l, q_site l ((levelStep s M E).state ωr) x (nNewSite ωr.2 x)) +
          4 * ((levelStep s M E).prob ωr * ∑ x : X l, q_site l ((levelStep s M E).state ωr) x (nOldSite ωr.1 x)) :=
        fun ωr => by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hr] at hsum
    linarith
  have hpart2 : ∑ Q : BIdx l s, ∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
      ((block l s Q).card : ℝ) * vnormSq (fun a => levelY l s M ωr.2 Q a - predQ ωr.1 Q a) ≤
      10 * A_cur + 8 * A_prev + 8 * (V l : ℝ) * (136 * Real.sqrt 3 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6) := by
    have hq_pred_le : ∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
        ∑ Q : BIdx l s, ∑ x ∈ block l s Q,
          q_site l ((levelStep s M E).state ωr) x (predQ ωr.1 Q) ≤
        A_prev + (V l : ℝ) * (136 * Real.sqrt 3 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6) := by
      rw [Fintype.sum_prod_type]
      have hω : ∀ ω : Ω,
          ∑ r : SeqRec M (levelList l s).length, (levelStep s M E).prob (ω, r) *
            ∑ Q : BIdx l s, ∑ x ∈ block l s Q,
              q_site l ((levelStep s M E).state (ω, r)) x (predQ ω Q) ≤
          E.prob ω * (∑ Qp : BIdx l sPrev, ∑ x ∈ blockPlus l sPrev Qp, q_site l (E.state ω) x (nPrevBlock ω Qp)) +
          E.prob ω * ((V l : ℝ) * (136 * Real.sqrt 3 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6)) := fun ω => by
        conv_lhs => simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hQ_le : ∀ Q : BIdx l s,
            ∑ r : SeqRec M (levelList l s).length, ∑ x ∈ block l s Q,
              (levelStep s M E).prob (ω, r) * q_site l ((levelStep s M E).state (ω, r)) x (predQ ω Q) ≤
            E.prob ω * (∑ x ∈ block l s Q, q_site l (E.state ω) x (predQ ω Q)) +
            ((block l s Q).card : ℝ) * (E.prob ω * (136 * Real.sqrt 3 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6)) := fun Q => by
          rw [Finset.sum_comm]
          have hx_le : ∀ x ∈ block l s Q,
              ∑ r : SeqRec M (levelList l s).length,
                (levelStep s M E).prob (ω, r) * q_site l ((levelStep s M E).state (ω, r)) x (predQ ω Q) ≤
              E.prob ω * q_site l (E.state ω) x (predQ ω Q) +
              E.prob ω * (136 * Real.sqrt 3 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6) := fun x _ => by
            have hd := levelStep_cond_q_site_drift (M := M) hs hsl E ω x (hnPrev ω (parent Q))
            linarith [(le_abs_self _).trans hd]
          refine (Finset.sum_le_sum hx_le).trans ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        refine (Finset.sum_le_sum fun Q _ => hQ_le Q).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        have hcard_sum : ∑ Q : BIdx l s, ((block l s Q).card : ℝ) = (V l : ℝ) := by
          have hnat : ∑ Q : BIdx l s, (block l s Q).card = V l := by
            rw [← Finset.card_biUnion (fun Q1 _ Q2 _ hne => block_disjoint (by omega) (by omega) hne),
              block_cover l s (by omega) (by omega), Finset.card_univ, card_X]
          exact_mod_cast hnat
        rw [hcard_sum]
        have hfiner : ∑ Q : BIdx l s, ∑ x ∈ block l s Q, q_site l (E.state ω) x (predQ ω Q) ≤
            ∑ Qp : BIdx l sPrev, ∑ x ∈ blockPlus l sPrev Qp, q_site l (E.state ω) x (nPrevBlock ω Qp) :=
          sum_block_of_finer_le_blockPlus hs hss hslP
            (fun Qp x => q_site l (E.state ω) x (nPrevBlock ω Qp))
            (fun Qp x => q_site_nonneg l (E.state_dens ω) x (by
              have h := hnPrev ω Qp; unfold vnormSq vdot at h
              exact (Finset.sum_congr rfl fun a _ => sq _).trans h))
        have hmul := mul_le_mul_of_nonneg_left hfiner (E.prob_nn ω)
        have hr : (V l : ℝ) * (E.prob ω * (136 * Real.sqrt 3 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6)) =
            E.prob ω * ((V l : ℝ) * (136 * Real.sqrt 3 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6)) := by ring
        linarith
      refine (Finset.sum_le_sum fun ω _ => hω ω).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, E.prob_sum, one_mul]
    rw [Finset.sum_comm]
    have hpt : ∀ ωr : Ω × SeqRec M (levelList l s).length,
        ∑ Q : BIdx l s, (levelStep s M E).prob ωr * ((block l s Q).card : ℝ) *
          vnormSq (fun a => levelY l s M ωr.2 Q a - predQ ωr.1 Q a) ≤
        2 * ((levelStep s M E).prob ωr * ∑ Q : BIdx l s, ((block l s Q).card : ℝ) *
          vnormSq (fun a => levelY l s M ωr.2 Q a - levelN l s M ωr.2 Q a)) +
        8 * ((levelStep s M E).prob ωr * ∑ Q : BIdx l s, ∑ x ∈ block l s Q,
          q_site l ((levelStep s M E).state ωr) x (levelN l s M ωr.2 Q)) +
        8 * ((levelStep s M E).prob ωr * ∑ Q : BIdx l s, ∑ x ∈ block l s Q,
          q_site l ((levelStep s M E).state ωr) x (predQ ωr.1 Q)) := fun ωr => by
      have hQ : ∀ Q : BIdx l s, ((block l s Q).card : ℝ) *
          vnormSq (fun a => levelY l s M ωr.2 Q a - predQ ωr.1 Q a) ≤
          2 * (((block l s Q).card : ℝ) * vnormSq (fun a => levelY l s M ωr.2 Q a - levelN l s M ωr.2 Q a)) +
          8 * (∑ x ∈ block l s Q, q_site l ((levelStep s M E).state ωr) x (levelN l s M ωr.2 Q)) +
          8 * (∑ x ∈ block l s Q, q_site l ((levelStep s M E).state ωr) x (predQ ωr.1 Q)) := fun Q => by
        have htri := vnormSq_sub_le_two_sum (levelY l s M ωr.2 Q) (levelN l s M ωr.2 Q) (predQ ωr.1 Q)
        have hdiff_x : ∀ x ∈ block l s Q,
            vnormSq (fun a => levelN l s M ωr.2 Q a - predQ ωr.1 Q a) ≤
            4 * q_site l ((levelStep s M E).state ωr) x (levelN l s M ωr.2 Q) +
            4 * q_site l ((levelStep s M E).state ωr) x (predQ ωr.1 Q) := fun x _ => by
          have hm := qExpR_sigma_normSq_le_one l ((levelStep s M E).state_dens ωr) x
          have hv := vnormSq_unit_sub_unit_le (unitOfVec_vnormSq (levelY l s M ωr.2 Q))
            (hnPrev ωr.1 (parent Q)) hm
          rw [← q_site_eq_one_sub_vdot l ((levelStep s M E).state_dens ωr) x,
            ← q_site_eq_one_sub_vdot l ((levelStep s M E).state_dens ωr) x] at hv
          exact hv
        have hdiff_sum : ((block l s Q).card : ℝ) *
            vnormSq (fun a => levelN l s M ωr.2 Q a - predQ ωr.1 Q a) ≤
            4 * (∑ x ∈ block l s Q, q_site l ((levelStep s M E).state ωr) x (levelN l s M ωr.2 Q)) +
            4 * (∑ x ∈ block l s Q, q_site l ((levelStep s M E).state ωr) x (predQ ωr.1 Q)) := by
          calc ((block l s Q).card : ℝ) * vnormSq (fun a => levelN l s M ωr.2 Q a - predQ ωr.1 Q a)
              = ∑ _x ∈ block l s Q, vnormSq (fun a => levelN l s M ωr.2 Q a - predQ ωr.1 Q a) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ x ∈ block l s Q, (4 * q_site l ((levelStep s M E).state ωr) x (levelN l s M ωr.2 Q) +
                  4 * q_site l ((levelStep s M E).state ωr) x (predQ ωr.1 Q)) :=
                  Finset.sum_le_sum hdiff_x
            _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hmul := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg (block l s Q).card)
        linarith
      have hsumQ := Finset.sum_le_sum fun Q (_ : Q ∈ Finset.univ) => hQ Q
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsumQ
      have hm := mul_le_mul_of_nonneg_left hsumQ ((levelStep s M E).prob_nn ωr)
      have hl : ∑ Q : BIdx l s, (levelStep s M E).prob ωr * ((block l s Q).card : ℝ) *
          vnormSq (fun a => levelY l s M ωr.2 Q a - predQ ωr.1 Q a) =
          (levelStep s M E).prob ωr * ∑ Q : BIdx l s, ((block l s Q).card : ℝ) *
            vnormSq (fun a => levelY l s M ωr.2 Q a - predQ ωr.1 Q a) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun Q _ => by ring
      linarith
    have hsum := Finset.sum_le_sum fun ωr (_ : ωr ∈ Finset.univ) => hpt ωr
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hyn_le : ∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
        ∑ Q : BIdx l s, ((block l s Q).card : ℝ) *
          vnormSq (fun a => levelY l s M ωr.2 Q a - levelN l s M ωr.2 Q a) ≤ A_cur := by
      refine Finset.sum_le_sum fun ωr _ => mul_le_mul_of_nonneg_left ?_ ((levelStep s M E).prob_nn ωr)
      refine Finset.sum_le_sum fun Q _ => ?_
      have hnn : 0 ≤ ∑ z ∈ blockPlus l s Q, q_site l ((levelStep s M E).state ωr) z (levelN l s M ωr.2 Q) :=
        Finset.sum_nonneg fun z _ => q_site_nonneg l ((levelStep s M E).state_dens ωr) z (unitOfVec_normSq _)
      linarith
    have hqnew_block_le : ∑ ωr : Ω × SeqRec M (levelList l s).length, (levelStep s M E).prob ωr *
        ∑ Q : BIdx l s, ∑ x ∈ block l s Q,
          q_site l ((levelStep s M E).state ωr) x (levelN l s M ωr.2 Q) ≤ A_cur := by
      refine Finset.sum_le_sum fun ωr _ => mul_le_mul_of_nonneg_left ?_ ((levelStep s M E).prob_nn ωr)
      refine Finset.sum_le_sum fun Q _ => ?_
      have h1 : ∑ x ∈ block l s Q, q_site l ((levelStep s M E).state ωr) x (levelN l s M ωr.2 Q) ≤
          ∑ z ∈ blockPlus l s Q, q_site l ((levelStep s M E).state ωr) z (levelN l s M ωr.2 Q) :=
        Finset.sum_le_sum_of_subset_of_nonneg (block_subset_blockPlus hs hsl Q)
          (fun z _ _ => q_site_nonneg l ((levelStep s M E).state_dens ωr) z (unitOfVec_normSq _))
      have h2 : 0 ≤ ((block l s Q).card : ℝ) *
          vnormSq (fun a => levelY l s M ωr.2 Q a - levelN l s M ωr.2 Q a) :=
        mul_nonneg (Nat.cast_nonneg _) (vnormSq_nonneg _)
      linarith
    linarith
  exact ⟨hpart1, hpart2⟩

lemma levelStep_cond_J_bond_drift {l s M : ℕ} (hs : 1 ≤ s) (hsl : 8 * s ≤ l + 3)
    {Ω : Type*} [Fintype Ω] (Ens : Ensemble l Ω) (ω : Ω) (e : E l) (c : Fin 3) :
    |∑ r : SeqRec M (levelList l s).length, (levelStep s M Ens).prob (ω, r) *
        qExpR ((levelStep s M Ens).state (ω, r)) (J_bond l e.1 (tip e) c) -
      Ens.prob ω * qExpR (Ens.state ω) (J_bond l e.1 (tip e) c)| ≤
      Ens.prob ω * (4116 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6 *
          Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8) +
        1029 * (M : ℝ) ^ 2 / (s : ℝ) ^ 7) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  set W : ℝ := 1 / (8 * (s : ℝ) ^ 3)
  set G : ℝ := 1 / (16 * (s : ℝ) ^ 4)
  have hW : 0 ≤ W := by positivity
  have hG : 0 ≤ G := by positivity
  have hL : ∀ wa ∈ levelList l s, |wa.1 e.1| ≤ W ∧ |wa.1 (tip e)| ≤ W ∧ |wa.1 e.1 - wa.1 (tip e)| ≤ G := by
    intro wa hwa
    rcases (levelList_mem_iff l s wa).mp hwa with ⟨Q, a, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_nonneg (wBlock_nonneg l s Q e.1)]; exact wBlock_le hs Q e.1
    · rw [abs_of_nonneg (wBlock_nonneg l s Q (tip e))]; exact wBlock_le hs Q (tip e)
    · rw [abs_sub_comm]; exact wBlock_grad_le hs Q e
  have hd := applyList_cond_J_bond_drift M (site_ne_tip e) c W G hW hG (levelList l s) Ens ω hL
  set K : ℕ := ((levelList l s).filter (fun wa => decide (wa.1 e.1 ≠ 0 ∨ wa.1 (tip e) ≠ 0))).length
  have hK : (K : ℝ) ≤ 2058 := by exact_mod_cast levelList_edge_active_count_le hs hsl e
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hWG1 : 2058 * (128 * (M : ℝ) ^ 2 * W ^ 2) = 4116 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6 := by
    dsimp only [W]; field_simp [hs_pos.ne']; ring
  have hWG2 : 2058 * (64 * (M : ℝ) ^ 2 * W * G) = 1029 * (M : ℝ) ^ 2 / (s : ℝ) ^ 7 := by
    dsimp only [W, G]; field_simp [hs_pos.ne']; ring
  have hKG : (K : ℝ) * (M : ℝ) ^ 2 * G ^ 2 ≤ 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8 := by
    have h1 : (K : ℝ) * G ^ 2 ≤ 2058 * G ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg G)
    have h2 : 2058 * G ^ 2 ≤ 9 / (s : ℝ) ^ 8 := by
      dsimp only [G]
      rw [show 2058 * (1 / (16 * (s : ℝ) ^ 4)) ^ 2 = (2058 / 256) / (s : ℝ) ^ 8 by
        field_simp [hs_pos.ne']; ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    calc (K : ℝ) * (M : ℝ) ^ 2 * G ^ 2 = (M : ℝ) ^ 2 * ((K : ℝ) * G ^ 2) := by ring
      _ ≤ (M : ℝ) ^ 2 * (9 / (s : ℝ) ^ 8) := mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg _)
      _ = 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8 := by ring
  have hsqrt : Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) + (K : ℝ) * (M : ℝ) ^ 2 * G ^ 2) ≤
      Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8) :=
    Real.sqrt_le_sqrt (by linarith)
  have hbrack : (K : ℝ) * (128 * (M : ℝ) ^ 2 * W ^ 2 *
      Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) + (K : ℝ) * (M : ℝ) ^ 2 * G ^ 2) +
      64 * (M : ℝ) ^ 2 * W * G) ≤
      4116 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6 *
        Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8) +
      1029 * (M : ℝ) ^ 2 / (s : ℝ) ^ 7 := by
    have h1 : (K : ℝ) * (128 * (M : ℝ) ^ 2 * W ^ 2 *
        Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) + (K : ℝ) * (M : ℝ) ^ 2 * G ^ 2)) ≤
        2058 * (128 * (M : ℝ) ^ 2 * W ^ 2 *
        Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8)) := by
      have hterm1 : 128 * (M : ℝ) ^ 2 * W ^ 2 *
          Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) + (K : ℝ) * (M : ℝ) ^ 2 * G ^ 2) ≤
          128 * (M : ℝ) ^ 2 * W ^ 2 *
          Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
      exact mul_le_mul hK hterm1 (by positivity) (by norm_num)
    have h2 : (K : ℝ) * (64 * (M : ℝ) ^ 2 * W * G) ≤ 2058 * (64 * (M : ℝ) ^ 2 * W * G) :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    rw [mul_add]
    have h1' : 2058 * (128 * (M : ℝ) ^ 2 * W ^ 2 *
        Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8)) =
        4116 * (M : ℝ) ^ 2 / (s : ℝ) ^ 6 *
        Real.sqrt (qExpR (Ens.state ω) (h_bond l e.1 (tip e)) + 9 * (M : ℝ) ^ 2 / (s : ℝ) ^ 8) := by
      rw [← mul_assoc, hWG1]
    linarith [h1, h1', h2, hWG2]
  exact hd.trans (mul_le_mul_of_nonneg_left hbrack (Ens.prob_nn ω))

end MultiscaleLevel

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
