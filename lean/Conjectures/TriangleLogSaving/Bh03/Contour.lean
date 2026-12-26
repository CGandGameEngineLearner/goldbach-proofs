import Conjectures.TriangleLogSaving.Bh03.Gaussian

/-! Rectangular shift and a uniform bound for Gaussian windows. -/

noncomputable section
open MeasureTheory Complex Filter Set
namespace BH26

private theorem gBox_bound {d B H M : ℝ} (hd : 0 < d) (hB : 0 < B) (hH : 0 < H)
    (f : ℂ → ℂ)
    (hf : ∀ w : ℂ, -d ≤ w.re → w.re ≤ B → |w.im| ≤ H → DifferentiableAt ℂ f w)
    (hvert : ∀ y : ℝ, |y| ≤ H → ‖f (gLine (-d) y)‖ ≤ M)
    (hhor : ∀ x : ℝ, -d ≤ x → x ≤ B → ∀ y : ℝ, |y| = H → ‖f (gLine x y)‖ ≤ M) :
    ‖∫ y : ℝ in -H..H, f (gLine B y)‖ ≤ (2*(B+d) + 2*H) * M := by
  have hDB : -d ≤ B := by linarith
  have hHH : -H ≤ H := by linarith
  have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨-d,-H⟩ ⟨B,H⟩
    (by
      intro w hw
      change w.re ∈ uIcc (-d) B ∧ w.im ∈ uIcc (-H) H at hw
      rw [uIcc_of_le hDB, uIcc_of_le hHH] at hw
      exact (hf w hw.1.1 hw.1.2 (abs_le.mpr hw.2)).differentiableWithinAt)
  let X (y : ℝ) := ∫ x : ℝ in -d..B, f (gLine x y)
  let Y (x : ℝ) := ∫ y : ℝ in -H..H, f (gLine x y)
  change X (-H) - X H + I • Y B - I • Y (-d) = 0 at hc
  have heq : I * Y B = I * Y (-d) - (X (-H) - X H) := by
    simp only [smul_eq_mul] at hc
    linear_combination hc
  have hX (y : ℝ) (hy : |y| = H) : ‖X y‖ ≤ M * (B+d) := by
    have hb : ‖X y‖ ≤ M * |B - -d| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [uIoc_of_le hDB] at hx
      exact hhor x hx.1.le hx.2 y hy
    rwa [abs_of_nonneg (sub_nonneg.mpr hDB), sub_neg_eq_add] at hb
  have hY : ‖Y (-d)‖ ≤ M * (H+H) := by
    have hb : ‖Y (-d)‖ ≤ M * |H - -H| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y hy
      rw [uIoc_of_le hHH] at hy
      exact hvert y (abs_le.mpr ⟨hy.1.le, hy.2⟩)
    rwa [abs_of_nonneg (sub_nonneg.mpr hHH), sub_neg_eq_add] at hb
  calc
    ‖Y B‖ = ‖I * Y B‖ := by simp
    _ = ‖I * Y (-d) - (X (-H) - X H)‖ := by rw [heq]
    _ ≤ ‖I * Y (-d)‖ + ‖X (-H) - X H‖ := norm_sub_le _ _
    _ ≤ ‖Y (-d)‖ + (‖X (-H)‖ + ‖X H‖) := by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact add_le_add le_rfl (norm_sub_le _ _)
    _ ≤ (2*(B+d) + 2*H) * M := by
      linarith only [hY, hX (-H) (by rw [abs_neg, abs_of_pos hH]), hX H (abs_of_pos hH)]

private lemma gBox_quad {c d B x : ℝ} (hc : 0 < c) (hdc : c*d^2 < d)
    (hB : 0 < B) (hl : -d ≤ x) (hr : x ≤ B) :
    x + c*x^2 ≤ B + c*B^2 := by
  by_cases hx : 0 ≤ x
  · exact add_le_add hr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hr 2) hc.le)
  · have hd : 0 < d := lt_of_le_of_lt (by positivity) hdc
    have hcd : c*d < 1 := by nlinarith
    have he : 0 ≤ 1+c*x := by nlinarith
    have hprod := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) he
    nlinarith [mul_nonneg hc.le (sq_nonneg B)]

private theorem gBox_shift {c d B H K m u : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hB : 0 < B) (hH : 0 < H)
    (hu : 1 ≤ u) (hdc : c * d ^ 2 < d) (hdm : -d + c * d^2 ≤ -m)
    (hHm : B + c*B^2 - c*H^2 ≤ -m)
    (J : ℂ → ℂ) (hJ : ∀ w : ℂ, -d ≤ w.re → w.re ≤ B → |w.im| ≤ H →
        AnalyticAt ℂ J w ∧ ‖J w‖ ≤ K * (1 + u)) :
    ‖∫ y : ℝ in -H..H, gKernel c u (gLine B y) * J (gLine B y)‖ ≤
      (2*(B+d) + 2*H) * (Real.exp (-m*u) * (K * (1+u))) := by
  have aux (x y : ℝ) (hl : -d ≤ x) (hr : x ≤ B) (hy : |y| ≤ H)
      (h : x+c*x^2-c*y^2 ≤ -m) :
      ‖gKernel c u (gLine x y) * J (gLine x y)‖ ≤
      Real.exp (-m*u) * (K * (1+u)) := by
    have hJ' : ‖J (gLine x y)‖ ≤ K * (1 + u) :=
      (hJ _ (by simpa [gLine] using hl) (by simpa [gLine] using hr)
        (by simpa [gLine] using hy)).2
    rw [norm_mul, gKernel_norm]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) hJ' (norm_nonneg _) (Real.exp_pos _).le
    rw [mul_comm (-m)]
    exact mul_le_mul_of_nonneg_left h (by linarith)
  refine gBox_bound hd hB hH (fun w => gKernel c u w * J w) ?_ ?_ ?_
  · intro w hl hr hy
    have hker : DifferentiableAt ℂ (gKernel c u) w := by
      unfold gKernel
      fun_prop
    exact hker.mul (hJ w hl hr hy).1.differentiableAt
  · intro y hy
    apply aux _ _ le_rfl (by linarith) hy
    rw [neg_sq]
    exact (sub_le_self _ (by positivity)).trans hdm
  · intro x hl hr y hy
    apply aux x y hl hr hy.le
    rw [← sq_abs y, hy]
    exact (sub_le_sub (gBox_quad hc hdc hB hl hr) le_rfl).trans hHm

private lemma gScale_bound {c u : ℝ} (hu : 1 ≤ u) (hu' : c / Real.pi ≤ u) :
    gScale c u ≤ u := by
  have h : 0 ≤ u := by linarith
  unfold gScale
  rw [Real.sqrt_le_iff, mul_div_right_comm, sq]
  exact ⟨h, mul_le_mul_of_nonneg_right hu' h⟩

private lemma gBox_finish {D R m c u K : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) (hK : 0 < K)
    (hu : 1 ≤ u) (hu' : c / Real.pi ≤ u) :
    gScale c u * (D * (Real.exp (-m*u) * (K * (1+u))) + R * Real.exp (-m*u)) ≤
      (2*D*K + R) * u^2 * Real.exp (-m*u) := by
  have hu0 : 0 ≤ u := by linarith
  have hex := Real.exp_pos (-m*u)
  calc
    _ ≤ u * (D * (Real.exp (-m*u) * (K * (2*u))) + (R*u) * Real.exp (-m*u)) := by
      have hs := gScale_bound hu hu'
      have ht : R ≤ R*u := le_mul_of_one_le_right hR hu
      have h1 : 1+u ≤ 2*u := by linarith
      gcongr
    _ = _ := by ring

private lemma gBox_absorb {m : ℝ} (hm : 0 < m) (C : ℝ) :
    ∀ᶠ u : ℝ in atTop, C * u^2 * Real.exp (-m*u) ≤ Real.exp (-(m/2)*u) := by
  have hp : 0 < m/2 := by positivity
  have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_id.const_mul_atTop hp)).const_mul (C / (m/2)^2)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually_le_const zero_lt_one] with u hu
  calc
    _ = C / (m/2)^2 * (((m/2)*u)^2 * Real.exp (-((m/2)*u))) *
        Real.exp (-(m/2)*u) := by
      rw [show -m*u = -((m/2)*u) + -(m/2)*u by ring, Real.exp_add]
      field_simp
    _ ≤ 1 * Real.exp (-(m/2)*u) := mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
    _ = _ := one_mul _

/-- A uniform Gaussian window bound after a bounded rectangular continuation.
The coefficients, their frequencies, and the continuation may all depend on the parameter. -/
theorem gauss_shift {c d B H K : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hB : 0 < B) (hH : 0 < H) (hK : 0 < K)
    (hdc : c * d ^ 2 < d) (hHB : B + c * B ^ 2 < c * H ^ 2) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ u : ℝ in atTop,
    ∀ {ι : Type} [Countable ι] (a : ι → ℂ) (x : ι → ℝ) (J : ℂ → ℂ),
      Summable (fun n => ‖a n‖ * Real.exp (-B * x n)) →
      (∑' n, ‖a n‖ * Real.exp (-B * x n)) ≤ K →
      (∀ w : ℂ, -d ≤ w.re → w.re ≤ B → |w.im| ≤ H →
        AnalyticAt ℂ J w ∧ ‖J w‖ ≤ K * (1 + u)) →
      (∀ y : ℝ, |y| ≤ H →
        J ((B:ℂ) + y * Complex.I) =
        ∑' n, a n * Complex.exp (-((B:ℂ) + y * Complex.I) * (x n : ℂ))) →
      Summable (fun n => a n * (Real.exp (-(x n - u)^2 / (4*c*u)) : ℂ)) ∧
      ‖∑' n, a n * (Real.exp (-(x n - u)^2 / (4*c*u)) : ℂ)‖ ≤ Real.exp (-κ*u) := by
  let m := min (d - c*d^2) (c*H^2 - (B+c*B^2))
  have hm : 0 < m := lt_min (sub_pos.mpr hdc) (sub_pos.mpr hHB)
  have hdm : -d + c * d^2 ≤ -m := by
    linarith only [show m ≤ d - c*d^2 from min_le_left _ _]
  have hHm : B + c*B^2 - c*H^2 ≤ -m := by
    linarith only [show m ≤ c*H^2 - (B+c*B^2) from min_le_right _ _]
  let D := 2*(B+d)+2*H
  let R := K * Real.exp (c*H^2) * Real.sqrt (Real.pi/c)
  have hD : 0 ≤ D := by unfold D; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨m/2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (c / Real.pi),
    gBox_absorb hm (2*D*K+R)] with u hu hu' hsmall
  intro ι _ a x J hs hsK hJ hmatch
  have hu0 : 0 < u := by linarith
  have hinv := gLine_inversion hc hu0 hs
  refine ⟨hinv.summable, ?_⟩
  let f (y : ℝ) := gKernel c u (gLine B y) * gSum a x (gLine B y)
  have hf : Integrable f := gLine_integrable hc hu0 hs
  have hHH : -H ≤ H := by linarith
  have key : (∫ y : ℝ in Ioc (-H) H, f y) =
      ∫ y : ℝ in -H..H, gKernel c u (gLine B y) * J (gLine B y) := by
    rw [← intervalIntegral.integral_of_le hHH]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hHH] at hy
    exact congrArg (gKernel c u (gLine B y) * ·) (hmatch y (abs_le.mpr hy)).symm
  have ht := gTail_bound hc hu hH hK hHm hs hsK
  have hx := gBox_shift hc hd hB hH hu hdc hdm hHm J hJ
  have hi : ‖∫ y : ℝ, f y‖ ≤ D * (Real.exp (-m*u) * (K * (1+u))) +
      R * Real.exp (-m*u) := by
    rw [← integral_add_compl (measurableSet_Ioc (a := -H) (b := H)) hf, key]
    exact (norm_add_le _ _).trans (add_le_add hx ht)
  rw [hinv.tsum_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (show 0 ≤ gScale c u by unfold gScale; positivity)]
  exact (mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg _)).trans
    ((gBox_finish hD hR hK hu hu').trans hsmall)

end BH26
