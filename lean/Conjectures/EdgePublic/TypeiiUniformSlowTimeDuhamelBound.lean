import Mathlib

open MeasureTheory Set

private lemma slowIntegral {κ b : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b) :
    (∫ s in (0 : ℝ)..b, κ * (1 + κ * s) ^ (-(3 / 2 : ℝ))) ≤ 2 := by
  have hx : 1 ≤ 1 + κ * b := le_add_of_nonneg_right (mul_nonneg hκ.le hb)
  have hzero : (0 : ℝ) ∉ uIcc 1 (1 + κ * b) := by
    rw [uIcc_of_le hx]
    exact fun h => (not_le.mpr zero_lt_one) h.1
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.mul_integral_comp_add_mul (f := fun x : ℝ => x ^ (-(3 / 2 : ℝ))) κ 1,
    mul_zero, add_zero, integral_rpow (Or.inr ⟨by norm_num, hzero⟩), Real.one_rpow]
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) (-(3 / 2 : ℝ) + 1)
  rw [div_le_iff_of_neg (show -(3 / 2 : ℝ) + 1 < 0 by norm_num)]
  linarith only [hp]

private lemma fastIntegral {c b : ℝ} (hc : 0 < c) :
    (∫ s in (0 : ℝ)..b, Real.exp ((-c / 2) * s)) ≤ 2 / c := by
  have hne : -c / 2 ≠ 0 := by linarith
  rw [intervalIntegral.integral_comp_mul_left Real.exp hne, smul_eq_mul, integral_exp,
    mul_zero, Real.exp_zero]
  field_simp
  linarith only [Real.exp_pos (-(c * b / 2))]

private lemma absorbExp {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (1 + y) ^ 2 * Real.exp (-c * y) ≤
      (1 + 4 / c) ^ 2 * Real.exp ((-c / 2) * x) := by
  have hy := hx.trans hxy
  have h1 : 1 + y ≤ (1 + 4 / c) * Real.exp (c * y / 4) := by
    calc
      _ ≤ (1 + 4 / c) * (c * y / 4 + 1) := by
        field_simp
        nlinarith [mul_nonneg (sq_nonneg c) hy]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  calc
    _ ≤ ((1 + 4 / c) * Real.exp (c * y / 4)) ^ 2 * Real.exp (-c * y) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 2) (Real.exp_pos _).le
    _ = (1 + 4 / c) ^ 2 * Real.exp ((-c / 2) * y) := by
      rw [mul_pow, sq (Real.exp _), mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy (by linarith))) (sq_nonneg _)

private lemma slowComparison {U V r α : ℝ} (hu : 0 < U) (huv : U ≤ V) (hr : r ≤ 1) :
    V ^ (α + r) * U ^ (-r) * V ^ (-(3 / 2 : ℝ) - α) ≤ U ^ (-(3 / 2 : ℝ)) := by
  have hv := hu.trans_le huv
  calc
    _ = V ^ (r - 3 / 2) * U ^ (-r) := by
      rw [mul_right_comm, ← Real.rpow_add hv]
      congr 2
      ring
    _ ≤ U ^ (r - 3 / 2) * U ^ (-r) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hu huv (by linarith))
        (Real.rpow_pos_of_pos hu _).le
    _ = _ := by rw [← Real.rpow_add hu]; congr 1; ring

theorem Conjectures.EdgePublic.TypeiiUniformSlowTimeDuhamelBound : (by
  classical
  exact (∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
  ∀ (κ t α : ℝ) (j : ℕ), 0 < κ → κ ≤ 1 → 0 ≤ t → 0 ≤ α → α ≤ 1 → j ≤ 2 →
    let T := fun s : ℝ => 1 + κ * s
    let f := fun (b s : ℝ) => Real.exp (-c * s) + κ * T s ^ (-(3 / 2 : ℝ) - b)
    let r := (j : ℝ) / 2
    (∫ s in (0 : ℝ)..(t / 2), T (t - s) ^ (-α - r) * f 0 s) +
      (∫ s in (t / 2)..t, T (t - s) ^ (-r) * f α s) ≤ C * T t ^ (-α - r))) := by
  intro c hc
  let K := (1 + 4 / c) ^ 2
  have hK : 0 < K := by unfold K; positivity
  refine ⟨8 * (K * (2 / c) + 2), by positivity, ?_⟩
  intro κ t α j hκ hκ1 ht hα hα1 hj T f r
  let p := α + r
  have hr : 0 ≤ r := by unfold r; positivity
  have hr1 : r ≤ 1 := by
    have hj' : (j : ℝ) ≤ 2 := by exact_mod_cast hj
    unfold r
    linarith
  have hp : 0 ≤ p := add_nonneg hα hr
  have hp2 : p ≤ 2 := by unfold p; linarith
  have ht2 : 0 ≤ t / 2 := by positivity
  have hT (s : ℝ) (hs : 0 ≤ s) : 1 ≤ T s := le_add_of_nonneg_right (mul_nonneg hκ.le hs)
  have hT' (s : ℝ) (hs : 0 ≤ s) : 0 < T s := zero_lt_one.trans_le (hT s hs)
  have hpow := Real.rpow_pos_of_pos (hT' t ht) p
  let I := Icc 0 (t / 2)
  let g := fun s : ℝ => K * Real.exp ((-c / 2) * s) + κ * T s ^ (-(3 / 2 : ℝ))
  have hsides (s : ℝ) (hs : s ∈ I) : s ≤ t - s := by linarith only [hs.2]
  have hcT (b : ℝ) : ContinuousOn (fun s => T s ^ b) I := by
    apply ContinuousOn.rpow_const (by unfold T; fun_prop)
    exact fun s hs => Or.inl (hT' s hs.1).ne'
  have hcU (b : ℝ) : ContinuousOn (fun s => T (t - s) ^ b) I := by
    apply ContinuousOn.rpow_const (by unfold T; fun_prop)
    exact fun s hs => Or.inl (hT' _ (hs.1.trans (hsides s hs))).ne'
  have hcF : ContinuousOn (fun s => K * Real.exp ((-c / 2) * s)) I := by fun_prop
  have hcG : ContinuousOn (fun s => κ * T s ^ (-(3 / 2 : ℝ))) I :=
    continuousOn_const.mul (hcT _)
  have hcg : ContinuousOn g I := hcF.add hcG
  have gint : (∫ s in (0 : ℝ)..(t / 2), g s) ≤ K * (2 / c) + 2 := by
    unfold g
    rw [intervalIntegral.integral_add (hcF.intervalIntegrable_of_Icc ht2)
      (hcG.intervalIntegrable_of_Icc ht2), intervalIntegral.integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (fastIntegral hc) hK.le) (slowIntegral hκ ht2)
  have hscale (s : ℝ) (hs : s ∈ I) : T t ^ p ≤ 4 * T (t - s) ^ p := by
    have hz := hT' _ (hs.1.trans (hsides s hs))
    have hcomp : T t ≤ 2 * T (t - s) := by
      unfold T
      nlinarith only [mul_le_mul_of_nonneg_left (hsides s hs) hκ.le, zero_le_one (α := ℝ)]
    calc
      _ ≤ (2 * T (t - s)) ^ p := Real.rpow_le_rpow (hT' t ht).le hcomp hp
      _ = (2 : ℝ) ^ p * T (t - s) ^ p := Real.mul_rpow (by norm_num) hz.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp2).trans
          (by rw [Real.rpow_two]; norm_num)) (Real.rpow_pos_of_pos hz _).le
  have hsource (b s : ℝ) (hs : 0 ≤ s) : 0 ≤ f b s := by
    have htpos := hT' s hs
    unfold f
    positivity
  have hfront : T t ^ p * (∫ s in (0 : ℝ)..(t / 2), T (t - s) ^ (-α - r) * f 0 s) ≤
      4 * (∫ s in (0 : ℝ)..(t / 2), g s) := by
    have hcf : ContinuousOn (fun s => f 0 s) I :=
      ContinuousOn.add (by fun_prop) (continuousOn_const.mul (hcT _))
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht2
      ((continuousOn_const.mul ((hcU _).mul hcf)).intervalIntegrable_of_Icc ht2)
      ((continuousOn_const.mul hcg).intervalIntegrable_of_Icc ht2)
    intro s hs
    have hz := hT' _ (hs.1.trans (hsides s hs))
    have hsf : f 0 s ≤ g s := by
      simp only [f, g, sub_zero]
      apply add_le_add_left
      calc
        _ ≤ (1 + s) ^ 2 * Real.exp (-c * s) := le_mul_of_one_le_left (Real.exp_pos _).le
          (one_le_pow₀ (le_add_of_nonneg_right hs.1))
        _ ≤ _ := absorbExp hc hs.1 le_rfl
    calc
      _ ≤ (4 * T (t - s) ^ p) * (T (t - s) ^ (-α - r) * f 0 s) :=
        mul_le_mul_of_nonneg_right (hscale s hs)
          (mul_nonneg (Real.rpow_pos_of_pos hz _).le (hsource _ _ hs.1))
      _ = 4 * f 0 s := by
        rw [show -α - r = -p by unfold p; ring, Real.rpow_neg hz.le]
        have hne := (Real.rpow_pos_of_pos hz p).ne'
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsf (by norm_num)
  have hreflect :
      (∫ s in (t / 2)..t, T (t - s) ^ (-r) * f α s) =
      (∫ s in (0 : ℝ)..(t / 2), T s ^ (-r) * f α (t - s)) := by
    simpa only [sub_sub_cancel, sub_self, show t - t / 2 = t / 2 by ring] using
      (intervalIntegral.integral_comp_sub_left (a := t / 2) (b := t)
        (fun s => T s ^ (-r) * f α (t - s)) t)
  have hback : T t ^ p * (∫ s in (t / 2)..t, T (t - s) ^ (-r) * f α s) ≤
      4 * (∫ s in (0 : ℝ)..(t / 2), g s) := by
    have hcf : ContinuousOn (fun s => f α (t - s)) I :=
      ContinuousOn.add (by fun_prop) (continuousOn_const.mul (hcU _))
    rw [hreflect, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht2
      ((continuousOn_const.mul ((hcT _).mul hcf)).intervalIntegrable_of_Icc ht2)
      ((continuousOn_const.mul hcg).intervalIntegrable_of_Icc ht2)
    intro s hs
    have hsz := hsides s hs
    have hz := hs.1.trans hsz
    have hv := hT' _ hz
    have hu := hT' _ hs.1
    have huv : T s ≤ T (t - s) := add_le_add_right (mul_le_mul_of_nonneg_left hsz hκ.le) 1
    have hfast : T (t - s) ^ p * T s ^ (-r) * Real.exp (-c * (t - s)) ≤
        K * Real.exp ((-c / 2) * s) := by
      apply le_trans _ (absorbExp hc hs.1 hsz)
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      calc
        _ ≤ T (t - s) ^ p := mul_le_of_le_one_right (Real.rpow_pos_of_pos hv _).le
          (Real.rpow_le_one_of_one_le_of_nonpos (hT s hs.1) (neg_nonpos.mpr hr))
        _ ≤ T (t - s) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (hT _ hz) hp2
        _ ≤ _ := by
          rw [Real.rpow_two]
          exact pow_le_pow_left₀ hv.le
            (add_le_add_right (mul_le_of_le_one_left hz hκ1) 1) 2
    have hslow := slowComparison (α := α) hu huv hr1
    calc
      _ ≤ (4 * T (t - s) ^ p) * (T s ^ (-r) * f α (t - s)) :=
        mul_le_mul_of_nonneg_right (hscale s hs)
          (mul_nonneg (Real.rpow_pos_of_pos hu _).le (hsource _ _ hz))
      _ = 4 * (T (t - s) ^ p * T s ^ (-r) * Real.exp (-c * (t - s)) +
          κ * (T (t - s) ^ p * T s ^ (-r) * T (t - s) ^ (-(3 / 2 : ℝ) - α))) := by
            unfold f
            ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add hfast (mul_le_mul_of_nonneg_left hslow hκ.le)) (by norm_num)
  have heq : T t ^ (-α - r) = (T t ^ p)⁻¹ := by
    rw [show -α - r = -p by unfold p; ring, Real.rpow_neg (hT' t ht).le]
  rw [heq, ← div_eq_mul_inv, le_div_iff₀ hpow, mul_comm _ (T t ^ p), mul_add]
  linarith only [hfront, hback, gint]
