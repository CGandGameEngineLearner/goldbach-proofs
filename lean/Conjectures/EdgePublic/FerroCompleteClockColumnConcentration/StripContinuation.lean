import Mathlib

noncomputable section
namespace FCCC.MT

open Filter Matrix NormedSpace Finset Complex
open scoped Classical Topology Matrix.Norms.L2Operator


-- ============================================================================
-- Section 1: 1-variable strip continuation via Hadamard three-lines + circles
-- ============================================================================

private lemma vertical_exp_bound {A x y : ℝ} :
    ‖Complex.exp ((A : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) ^ 2)‖ =
      Real.exp (A * (x ^ 2 - y ^ 2)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [sq, Complex.mul_re, Complex.mul_im]

private lemma strip_step_rect {f : ℂ → ℂ} {M c δ ε : ℝ}
    (hM : 0 < M) (hc : 0 < c) (hδ : 0 < δ) (hε : 0 < ε) (hεM : ε < M)
    (hd : DiffContOnCl ℂ f (HadamardThreeLines.verticalStrip 0 c))
    (hb : ∀ z, 0 ≤ z.re → z.re ≤ c → ‖f z‖ ≤ M)
    (harc : ∀ y : ℝ, |y| ≤ δ → ‖f (Complex.I * (y : ℂ))‖ ≤ ε) :
    let w := min (c / 2) (δ / 2)
    ∀ z ∈ Metric.closedBall ((w / 2 : ℝ) : ℂ) (w / 4),
      ‖f z‖ ≤ M * (ε / M) ^ ((3 : ℝ) / 64) := by
  intro w z hz
  have hw_pos : 0 < w := lt_min (by positivity) (by positivity)
  have hwc : w ≤ c / 2 := min_le_left _ _
  have hwδ : w ≤ δ / 2 := min_le_right _ _
  have hA_pos : 0 < Real.log (M / ε) / δ ^ 2 :=
    div_pos (Real.log_pos ((one_lt_div hε).mpr hεM)) (sq_pos_of_pos hδ)
  set A : ℝ := Real.log (M / ε) / δ ^ 2
  let g : ℂ → ℂ := fun u => Complex.exp ((A : ℂ) * u ^ 2) * f u
  have hsub : HadamardThreeLines.verticalStrip 0 w ⊆
      HadamardThreeLines.verticalStrip 0 c := by
    intro u hu
    exact ⟨hu.1, lt_of_lt_of_le hu.2 (by linarith)⟩
  have hsub_cl : HadamardThreeLines.verticalClosedStrip 0 w ⊆
      HadamardThreeLines.verticalClosedStrip 0 c := by
    intro u hu
    exact ⟨hu.1, le_trans hu.2 (by linarith)⟩
  have hgd : DiffContOnCl ℂ g (HadamardThreeLines.verticalStrip 0 w) := by
    have h1 : DiffContOnCl ℂ (fun u : ℂ => Complex.exp ((A : ℂ) * u ^ 2))
        (HadamardThreeLines.verticalStrip 0 w) := by
      refine (Differentiable.diffContOnCl ?_)
      fun_prop
    have h2 : DiffContOnCl ℂ f (HadamardThreeLines.verticalStrip 0 w) :=
      hd.mono hsub
    exact ⟨h1.1.mul h2.1, h1.2.mul h2.2⟩
  have hg_norm (u : ℂ) : ‖g u‖ = Real.exp (A * (u.re ^ 2 - u.im ^ 2)) * ‖f u‖ := by
    dsimp [g]
    rw [norm_mul, show u = (u.re : ℂ) + Complex.I * (u.im : ℂ) by
      apply Complex.ext <;> simp, vertical_exp_bound]
    congr 1
    simp
  have hgb : BddAbove ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip 0 w) := by
    refine ⟨Real.exp (A * w ^ 2) * M, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    simp only [Function.comp_apply, hg_norm]
    have hre_sq : u.re ^ 2 - u.im ^ 2 ≤ w ^ 2 := by nlinarith [hu.1, hu.2, sq_nonneg u.im]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre_sq hA_pos.le))
      (hb u hu.1 (le_trans hu.2 (by linarith))) (norm_nonneg _) (Real.exp_pos _).le
  have hleft : ∀ u ∈ Complex.re ⁻¹' {0}, ‖g u‖ ≤ ε := by
    intro u hu
    have hre : u.re = 0 := hu
    rw [hg_norm, hre, zero_pow (by norm_num : 2 ≠ 0), zero_sub, mul_neg]
    by_cases hy : |u.im| ≤ δ
    · have hu_eq : u = Complex.I * (u.im : ℂ) := by apply Complex.ext <;> simp [hre]
      rw [hu_eq]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u.im]))).trans (harc u.im hy)
    · push Not at hy
      have hsq : δ ^ 2 ≤ u.im ^ 2 := by
        have := sq_le_sq' (by linarith [abs_nonneg u.im]) hy.le
        simpa [sq_abs] using this
      have hexp : Real.exp (-(A * u.im ^ 2)) ≤ Real.exp (-(A * δ ^ 2)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hsq hA_pos.le))
      have hval : Real.exp (-(A * δ ^ 2)) * M = ε := by
        have hAδ : A * δ ^ 2 = Real.log (M / ε) := by
          dsimp [A]; field_simp [hδ.ne']
        rw [hAδ, Real.exp_neg, Real.exp_log (div_pos hM hε), inv_div]
        field_simp [hM.ne']
      exact (mul_le_mul hexp (hb u hre.ge (by linarith)) (norm_nonneg _) (Real.exp_pos _).le).trans_eq hval
  have hright : ∀ u ∈ Complex.re ⁻¹' {w}, ‖g u‖ ≤ Real.exp (A * w ^ 2) * M := by
    intro u hu
    have hre : u.re = w := hu
    rw [hg_norm, hre]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by linarith [sq_nonneg u.im]) hA_pos.le))
      (hb u (by linarith) (by linarith)) (norm_nonneg _) (Real.exp_pos _).le
  have hz_dist : ‖z - ((w / 2 : ℝ) : ℂ)‖ ≤ w / 4 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hre_bd : w / 4 ≤ z.re ∧ z.re ≤ 3 * w / 4 := by
    have h1 := (Complex.abs_re_le_norm (z - ((w / 2 : ℝ) : ℂ))).trans hz_dist
    simp only [Complex.sub_re, Complex.ofReal_re, abs_le] at h1
    constructor <;> linarith
  have him_bd : |z.im| ≤ w / 4 := by
    have h1 := (Complex.abs_im_le_norm (z - ((w / 2 : ℝ) : ℂ))).trans hz_dist
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using h1
  have hz_mem : z ∈ HadamardThreeLines.verticalClosedStrip 0 w := ⟨by linarith, by linarith⟩
  have hht := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    hw_pos hz_mem hgd hgb hleft hright
  simp only [sub_zero] at hht
  set θ : ℝ := z.re / w
  have hθ_lo : (1 : ℝ) / 4 ≤ θ := by
    dsimp [θ]; rw [div_le_div_iff₀ (by norm_num) hw_pos]; linarith
  have hθ_hi : θ ≤ (3 : ℝ) / 4 := by
    dsimp [θ]; rw [div_le_div_iff₀ hw_pos (by norm_num)]; linarith
  rw [hg_norm] at hht
  have hfz : ‖f z‖ ≤ Real.exp (A * (z.im ^ 2 - z.re ^ 2 + θ * w ^ 2)) *
      (ε ^ (1 - θ) * M ^ θ) := by
    have hm := mul_le_mul_of_nonneg_left hht (Real.exp_pos (A * (z.im ^ 2 - z.re ^ 2))).le
    have hL : Real.exp (A * (z.im ^ 2 - z.re ^ 2)) *
        (Real.exp (A * (z.re ^ 2 - z.im ^ 2)) * ‖f z‖) = ‖f z‖ := by
      rw [← mul_assoc, ← Real.exp_add]
      have : A * (z.im ^ 2 - z.re ^ 2) + A * (z.re ^ 2 - z.im ^ 2) = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [hL] at hm
    refine hm.trans_eq ?_
    rw [Real.mul_rpow (Real.exp_pos _).le hM.le, ← Real.exp_mul]
    calc Real.exp (A * (z.im ^ 2 - z.re ^ 2)) *
          (ε ^ (1 - θ) * (Real.exp (A * w ^ 2 * θ) * M ^ θ))
        = (Real.exp (A * (z.im ^ 2 - z.re ^ 2)) * Real.exp (A * w ^ 2 * θ)) *
            (ε ^ (1 - θ) * M ^ θ) := by ring
      _ = Real.exp (A * (z.im ^ 2 - z.re ^ 2 + θ * w ^ 2)) *
            (ε ^ (1 - θ) * M ^ θ) := by rw [← Real.exp_add]; congr 2; ring
  have hpos_rat : 0 < ε / M := div_pos hε hM
  have hle_one : ε / M ≤ 1 := (div_le_one hM).mpr hεM.le
  have hlog_neg : Real.log (ε / M) ≤ 0 := Real.log_nonpos hpos_rat.le hle_one
  have hexp_bound : A * (z.im ^ 2 - z.re ^ 2 + θ * w ^ 2) ≤
      (13 / 64 : ℝ) * Real.log (M / ε) := by
    have hq1 : z.im ^ 2 ≤ w ^ 2 / 16 := by
      have := sq_le_sq' (by linarith [abs_nonneg z.im]) him_bd
      nlinarith [sq_abs z.im]
    have hq2 : z.im ^ 2 - z.re ^ 2 + θ * w ^ 2 ≤ (13 / 16 : ℝ) * w ^ 2 := by
      nlinarith [sq_nonneg z.re, hθ_hi, sq_nonneg w]
    have hq3 : w ^ 2 ≤ δ ^ 2 / 4 := by nlinarith [hw_pos, hwδ]
    have hq4 : z.im ^ 2 - z.re ^ 2 + θ * w ^ 2 ≤ (13 / 64 : ℝ) * δ ^ 2 := by linarith
    calc A * (z.im ^ 2 - z.re ^ 2 + θ * w ^ 2)
        ≤ A * ((13 / 64 : ℝ) * δ ^ 2) := mul_le_mul_of_nonneg_left hq4 hA_pos.le
      _ = (13 / 64 : ℝ) * Real.log (M / ε) := by dsimp [A]; field_simp [hδ.ne']
  have hrpow_eq : ε ^ (1 - θ) * M ^ θ = M * (ε / M) ^ (1 - θ) := by
    rw [Real.div_rpow hε.le hM.le]
    have hMθ : M ^ θ * M ^ (1 - θ) = M := by
      rw [← Real.rpow_add hM]; norm_num
    have hMne : M ^ (1 - θ) ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
    field_simp [hMne]
    nlinarith [hMθ]
  have hrpow_le : (ε / M) ^ (1 - θ) ≤ (ε / M) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_ge hpos_rat hle_one (by linarith)
  have hexp_eq : Real.exp ((13 / 64 : ℝ) * Real.log (M / ε)) = (ε / M) ^ (-(13 / 64 : ℝ)) := by
    rw [show M / ε = (ε / M)⁻¹ by rw [inv_div], Real.log_inv, mul_neg,
      show -((13 / 64 : ℝ) * Real.log (ε / M)) = (-(13 / 64 : ℝ)) * Real.log (ε / M) by ring,
      Real.rpow_def_of_pos hpos_rat, mul_comm]
  calc ‖f z‖
      ≤ Real.exp (A * (z.im ^ 2 - z.re ^ 2 + θ * w ^ 2)) * (ε ^ (1 - θ) * M ^ θ) := hfz
    _ ≤ Real.exp ((13 / 64 : ℝ) * Real.log (M / ε)) * (M * (ε / M) ^ ((1 : ℝ) / 4)) := by
        rw [hrpow_eq]
        exact mul_le_mul (Real.exp_le_exp.mpr hexp_bound)
          (mul_le_mul_of_nonneg_left hrpow_le hM.le)
          (mul_nonneg (Real.rpow_pos_of_pos hpos_rat _).le hM.le |>.trans_eq (mul_comm _ _))
          (Real.exp_pos _).le
    _ = M * ((ε / M) ^ (-(13 / 64 : ℝ)) * (ε / M) ^ ((1 : ℝ) / 4)) := by rw [hexp_eq]; ring
    _ = M * (ε / M) ^ ((3 : ℝ) / 64) := by rw [← Real.rpow_add hpos_rat]; norm_num

private lemma three_circles {h : ℂ → ℂ} {z₀ : ℂ} {r₁ r₂ r₃ a b : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hd : DifferentiableOn ℂ h (Metric.closedBall z₀ r₃))
    (h_inner : ∀ z ∈ Metric.closedBall z₀ r₁, ‖h z‖ ≤ a)
    (h_outer : ∀ z ∈ Metric.closedBall z₀ r₃, ‖h z‖ ≤ b) :
    let θ := (Real.log r₂ - Real.log r₁) / (Real.log r₃ - Real.log r₁)
    ∀ z ∈ Metric.closedBall z₀ r₂, ‖h z‖ ≤ a ^ (1 - θ) * b ^ θ := by
  intro θ z hz
  have hlog12 : Real.log r₁ < Real.log r₂ := Real.log_lt_log hr₁ h12
  have hlog23 : Real.log r₂ < Real.log r₃ := Real.log_lt_log (hr₁.trans h12) h23
  have hlog13 : Real.log r₁ < Real.log r₃ := hlog12.trans hlog23
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hlog12.le) (sub_nonneg.mpr hlog13.le)
  have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr hlog13)).mpr (by linarith)
  by_cases hdist : ‖z - z₀‖ ≤ r₁
  · have hz1 : z ∈ Metric.closedBall z₀ r₁ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hdist
    have h1 := h_inner z hz1
    by_cases ha0 : a = 0
    · subst ha0
      have h1m : 1 - θ ≠ 0 := sub_ne_zero.mpr (ne_of_gt ((div_lt_one (sub_pos.mpr hlog13)).mpr (by linarith)))
      simpa [Real.zero_rpow h1m] using h1
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      calc ‖h z‖ ≤ a := h1
        _ = a ^ (1 - θ) * a ^ θ := by rw [← Real.rpow_add ha_pos]; norm_num
        _ ≤ a ^ (1 - θ) * b ^ θ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow ha hab hθ0) (Real.rpow_pos_of_pos ha_pos _).le
  · push Not at hdist
    have hnorm_pos : 0 < ‖z - z₀‖ := hr₁.trans hdist
    have hnorm_le : ‖z - z₀‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    let g : ℂ → ℂ := fun u => h (z₀ + Complex.exp u)
    have hmap : ∀ u ∈ HadamardThreeLines.verticalClosedStrip (Real.log r₁) (Real.log r₃),
        z₀ + Complex.exp u ∈ Metric.closedBall z₀ r₃ := by
      intro u hu
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
      exact (Real.exp_le_exp.mpr hu.2).trans_eq (Real.exp_log (hr₁.trans (h12.trans h23)))
    have hgd : DiffContOnCl ℂ g (HadamardThreeLines.verticalStrip (Real.log r₁) (Real.log r₃)) := by
      have hcl : closure (HadamardThreeLines.verticalStrip (Real.log r₁) (Real.log r₃)) ⊆
          HadamardThreeLines.verticalClosedStrip (Real.log r₁) (Real.log r₃) := by
        refine closure_minimal (fun u hu => ⟨hu.1.le, hu.2.le⟩) ?_
        exact (isClosed_le continuous_const Complex.continuous_re).inter
          (isClosed_le Complex.continuous_re continuous_const)
      refine ⟨?_, ?_⟩
      · intro u hu
        have hm := hmap u ⟨hu.1.le, hu.2.le⟩
        have hopen : z₀ + Complex.exp u ∈ Metric.ball z₀ r₃ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
          exact (Real.exp_lt_exp.mpr hu.2).trans_eq (Real.exp_log (hr₁.trans (h12.trans h23)))
        have hd_at : DifferentiableAt ℂ h (z₀ + Complex.exp u) :=
          (hd _ hm).differentiableAt (Metric.closedBall_mem_nhds_of_mem hopen)
        exact (hd_at.comp u ((differentiableAt_const z₀).add Complex.differentiableAt_exp)).differentiableWithinAt
      · intro u hu
        have hm := hmap u (hcl hu)
        exact ContinuousWithinAt.comp (g := h) (f := fun v : ℂ => z₀ + Complex.exp v)
          (hd.continuousOn _ hm)
          (continuous_const.add Complex.continuous_exp).continuousWithinAt
          (fun v hv => hmap v (hcl hv))
    have hgb : BddAbove ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip (Real.log r₁) (Real.log r₃)) := by
      refine ⟨b, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact h_outer _ (hmap u hu)
    have hleft : ∀ u ∈ Complex.re ⁻¹' {Real.log r₁}, ‖g u‖ ≤ a := by
      intro u hu
      apply h_inner
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp,
        show u.re = Real.log r₁ from hu, Real.exp_log hr₁]
    have hright : ∀ u ∈ Complex.re ⁻¹' {Real.log r₃}, ‖g u‖ ≤ b := by
      intro u hu
      exact h_outer _ (hmap u ⟨by simp [show u.re = Real.log r₃ from hu, hlog13.le],
        by simp [show u.re = Real.log r₃ from hu]⟩)
    let u₀ : ℂ := Complex.log (z - z₀)
    have hne : z - z₀ ≠ 0 := by intro he; simp [he] at hnorm_pos
    have hu_exp : z₀ + Complex.exp u₀ = z := by
      dsimp [u₀]; rw [Complex.exp_log hne, add_sub_cancel]
    have hu_re : u₀.re = Real.log ‖z - z₀‖ := Complex.log_re (z - z₀)
    have hu_mem : u₀ ∈ HadamardThreeLines.verticalClosedStrip (Real.log r₁) (Real.log r₃) := by
      refine ⟨?_, ?_⟩
      · rw [hu_re]; exact Real.log_le_log hr₁ hdist.le
      · rw [hu_re]; exact Real.log_le_log hnorm_pos (hnorm_le.trans h23.le)
    have hht := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
      hlog13 hu_mem hgd hgb hleft hright
    dsimp [g] at hht
    rw [hu_exp, hu_re] at hht
    set θ' : ℝ := (Real.log ‖z - z₀‖ - Real.log r₁) / (Real.log r₃ - Real.log r₁)
    have hθ'_le : θ' ≤ θ := div_le_div_of_nonneg_right
      (sub_le_sub_right (Real.log_le_log hnorm_pos hnorm_le) _) (sub_nonneg.mpr hlog13.le)
    have hθ'0 : 0 ≤ θ' := div_nonneg (sub_nonneg.mpr (Real.log_le_log hr₁ hdist.le))
      (sub_nonneg.mpr hlog13.le)
    by_cases ha0 : a = 0
    · subst ha0
      have h1m : 1 - θ' ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt hθ'_le
        ((div_lt_one (sub_pos.mpr hlog13)).mpr (by linarith))))
      have h1m' : 1 - θ ≠ 0 := sub_ne_zero.mpr (ne_of_gt
        ((div_lt_one (sub_pos.mpr hlog13)).mpr (by linarith)))
      simpa [Real.zero_rpow h1m, Real.zero_rpow h1m'] using hht
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := ha_pos.trans_le hab
      refine hht.trans ?_
      have h1 : a ^ (1 - θ') * b ^ θ' = a * (b / a) ^ θ' := by
        rw [Real.div_rpow hb_pos.le ha_pos.le]
        have : a ^ (1 - θ') * a ^ θ' = a := by rw [← Real.rpow_add ha_pos]; norm_num
        field_simp [(Real.rpow_pos_of_pos ha_pos _).ne']
        nlinarith [this]
      have h2 : a ^ (1 - θ) * b ^ θ = a * (b / a) ^ θ := by
        rw [Real.div_rpow hb_pos.le ha_pos.le]
        have : a ^ (1 - θ) * a ^ θ = a := by rw [← Real.rpow_add ha_pos]; norm_num
        field_simp [(Real.rpow_pos_of_pos ha_pos _).ne']
        nlinarith [this]
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ((one_le_div ha_pos).mpr hab) hθ'_le) ha_pos.le

theorem strip_cauchy_uniform {ι : Type} {g : ℕ → ι → ℂ → ℂ} {M c δ x₀ : ℝ}
    (hM : 0 < M) (hc : 0 < c) (hδ : 0 < δ) (hx₀_lo : 0 < x₀) (hx₀_hi : x₀ < c)
    (hd : ∀ n i, Differentiable ℂ (g n i))
    (hb : ∀ n i z, 0 ≤ z.re → z.re ≤ c → ‖g n i z‖ ≤ M)
    (harc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ i : ι, ∀ y : ℝ, |y| ≤ δ →
      ‖g m i (Complex.I * (y : ℂ)) - g n i (Complex.I * (y : ℂ))‖ ≤ ε) :
    ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ i : ι, ‖g m i (x₀ : ℂ) - g n i (x₀ : ℂ)‖ ≤ ε := by
  let w := min (min x₀ (c / 2)) (δ / 2)
  have hw_pos : 0 < w := lt_min (lt_min hx₀_lo (by positivity)) (by positivity)
  have hw_x₀ : w ≤ x₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hw_c : w ≤ c / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hw_δ : w ≤ δ / 2 := min_le_right _ _
  let ρ := min (w / 4) ((c - x₀) / 4)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by linarith)
  have hρ_w : ρ ≤ w / 4 := min_le_left _ _
  have hρ_c : ρ ≤ (c - x₀) / 4 := min_le_right _ _
  have hbase : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ i : ι,
      ∀ z ∈ Metric.closedBall ((w / 2 : ℝ) : ℂ) (ρ / 2), ‖g m i z - g n i z‖ ≤ ε := by
    intro ε hε
    let ε₀ := min M ((ε / (2 * M)) ^ ((64 : ℝ) / 3) * (2 * M))
    have hε₀_pos : 0 < ε₀ := lt_min hM (by positivity)
    obtain ⟨N, hN⟩ := harc (min ε₀ M) (lt_min hε₀_pos hM)
    refine ⟨N, fun m hm n hn i z hz => ?_⟩
    have hε_in : min ε₀ M < 2 * M := (min_le_right _ _).trans_lt (by linarith)
    have hsr := strip_step_rect (f := fun u => g m i u - g n i u)
      (M := 2 * M) (c := 2 * w) (δ := 2 * w) (ε := min ε₀ M)
      (by positivity) (by positivity) (by positivity) (lt_min hε₀_pos hM) hε_in
      (((hd m i).sub (hd n i)).diffContOnCl)
      (fun u hu0 hu1 => (norm_sub_le _ _).trans (by
        linarith [hb m i u hu0 (by linarith), hb n i u hu0 (by linarith)]))
      (fun y hy => hN m hm n hn i y (by linarith))
    have hmin_eq : min (2 * w / 2) (2 * w / 2) = w := by ring_nf; exact min_self w
    simp only [hmin_eq] at hsr
    have hz_in : z ∈ Metric.closedBall ((w / 2 : ℝ) : ℂ) (w / 4) :=
      Metric.closedBall_subset_closedBall (by linarith : ρ / 2 ≤ w / 4) hz
    refine (hsr z hz_in).trans ?_
    have hrat_le : min ε₀ M / (2 * M) ≤ (ε / (2 * M)) ^ ((64 : ℝ) / 3) := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * M)]
      exact (min_le_left _ _).trans (min_le_right _ _)
    calc 2 * M * (min ε₀ M / (2 * M)) ^ ((3 : ℝ) / 64)
        ≤ 2 * M * ((ε / (2 * M)) ^ ((64 : ℝ) / 3)) ^ ((3 : ℝ) / 64) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (div_nonneg (lt_min hε₀_pos hM).le (by positivity))
              hrat_le (by norm_num))
            (by positivity)
      _ = 2 * M * (ε / (2 * M)) := by
          rw [← Real.rpow_mul (div_nonneg hε.le (by positivity))]
          norm_num
      _ = ε := by field_simp [hM.ne']
  have hstep (k : ℕ) (hk : w / 2 + (k : ℝ) * (ρ / 2) ≤ x₀) :
      ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ i : ι,
        ∀ z ∈ Metric.closedBall ((w / 2 + (k : ℝ) * (ρ / 2) : ℝ) : ℂ) (ρ / 2),
          ‖g m i z - g n i z‖ ≤ ε := by
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      have hk' : w / 2 + (k : ℝ) * (ρ / 2) ≤ x₀ := by push_cast at hk; linarith
      set xk : ℝ := w / 2 + (k : ℝ) * (ρ / 2)
      set θ : ℝ := (Real.log ρ - Real.log (ρ / 2)) / (Real.log (3 * ρ / 2) - Real.log (ρ / 2))
      have hlog12 : Real.log (ρ / 2) < Real.log ρ := Real.log_lt_log (by positivity) (by linarith)
      have hlog23 : Real.log ρ < Real.log (3 * ρ / 2) := Real.log_lt_log hρ_pos (by linarith)
      have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr ((div_lt_one (sub_pos.mpr (hlog12.trans hlog23))).mpr (by linarith))
      intro ε hε
      let a := min (2 * M) (2 * M * (ε / (2 * M)) ^ (1 / (1 - θ)))
      have ha_pos : 0 < a := lt_min (by positivity) (by positivity)
      obtain ⟨N, hN⟩ := ih hk' a ha_pos
      refine ⟨N, fun m hm n hn i z hz => ?_⟩
      have hball_sub : Metric.closedBall (xk : ℂ) (3 * ρ / 2) ⊆
          HadamardThreeLines.verticalClosedStrip 0 c := by
        intro u hu
        have hu' : |u.re - xk| ≤ 3 * ρ / 2 := by
          have := (Complex.abs_re_le_norm (u - (xk : ℂ))).trans
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)
          simpa [Complex.sub_re, Complex.ofReal_re] using this
        have hρ_bound : 0 ≤ (k : ℝ) * (ρ / 2) := by positivity
        have hxk_lo : 3 * ρ / 2 ≤ xk := by dsimp [xk]; linarith [hρ_w]
        have hxk_hi : xk + 3 * ρ / 2 ≤ c := by linarith [hρ_c, hk', hx₀_hi]
        exact ⟨by linarith [(abs_le.mp hu').1], by linarith [(abs_le.mp hu').2]⟩
      have hz_mem : z ∈ Metric.closedBall (xk : ℂ) ρ := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
        calc ‖z - (xk : ℂ)‖
            = ‖(z - ((xk + ρ / 2 : ℝ) : ℂ)) + ((ρ / 2 : ℝ) : ℂ)‖ := by push_cast; ring_nf
          _ ≤ ‖z - ((xk + ρ / 2 : ℝ) : ℂ)‖ + ‖((ρ / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
          _ ≤ ρ / 2 + ρ / 2 := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
              have heq_xk : xk + ρ / 2 = w / 2 + ((k + 1 : ℕ) : ℝ) * (ρ / 2) := by
                dsimp [xk]; push_cast; ring
              rw [heq_xk]; linarith
          _ = ρ := by ring
      have htc := three_circles (h := fun u => g m i u - g n i u) (z₀ := (xk : ℂ))
        (r₁ := ρ / 2) (r₂ := ρ) (r₃ := 3 * ρ / 2) (a := a) (b := 2 * M)
        (by positivity) (by linarith) (by linarith) ha_pos.le (min_le_left _ _)
        (((hd m i).sub (hd n i)).differentiableOn)
        (fun u hu => hN m hm n hn i u hu)
        (fun u hu => (norm_sub_le _ _).trans (by
          have hmem := hball_sub hu
          linarith [hb m i u hmem.1 hmem.2, hb n i u hmem.1 hmem.2]))
        z hz_mem
      refine htc.trans ?_
      have hle : a ≤ 2 * M * (ε / (2 * M)) ^ (1 / (1 - θ)) := min_le_right _ _
      calc a ^ (1 - θ) * (2 * M) ^ θ
          ≤ (2 * M * (ε / (2 * M)) ^ (1 / (1 - θ))) ^ (1 - θ) * (2 * M) ^ θ :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha_pos.le hle h1mθ_pos.le)
              (Real.rpow_pos_of_pos (by positivity) _).le
        _ = ((2 * M) ^ (1 - θ) * (2 * M) ^ θ) *
              ((ε / (2 * M)) ^ (1 / (1 - θ))) ^ (1 - θ) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]; ring
        _ = (2 * M) * (ε / (2 * M)) := by
            rw [← Real.rpow_add (by positivity), ← Real.rpow_mul (by positivity)]
            simp [h1mθ_pos.ne']
        _ = ε := by field_simp [hM.ne']
  let K : ℕ := Nat.floor ((x₀ - w / 2) / (ρ / 2))
  have hK_le : w / 2 + (K : ℝ) * (ρ / 2) ≤ x₀ := by
    have := Nat.floor_le (div_nonneg (by linarith [hw_x₀, hw_pos] : 0 ≤ x₀ - w / 2)
      (by positivity : 0 ≤ ρ / 2))
    have h1 := (le_div_iff₀ (by positivity : 0 < ρ / 2)).mp this
    change (K : ℝ) * (ρ / 2) ≤ x₀ - w / 2 at h1
    linarith
  have hK_hi : x₀ ≤ w / 2 + (K : ℝ) * (ρ / 2) + ρ / 2 := by
    have := Nat.lt_floor_add_one ((x₀ - w / 2) / (ρ / 2))
    have h1 := (div_lt_iff₀ (by positivity : 0 < ρ / 2)).mp this
    change x₀ - w / 2 < ((K : ℝ) + 1) * (ρ / 2) at h1
    linarith
  intro ε hε
  obtain ⟨N, hN⟩ := hstep K hK_le ε hε
  refine ⟨N, fun m hm n hn i => hN m hm n hn i (x₀ : ℂ) ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem strip_cauchy_of_boundary_arc {g : ℕ → ℂ → ℂ} {M c δ x₀ : ℝ}
    (hM : 0 < M) (hc : 0 < c) (hδ : 0 < δ) (hx₀_lo : 0 < x₀) (hx₀_hi : x₀ < c)
    (hd : ∀ n, Differentiable ℂ (g n))
    (hb : ∀ n z, 0 ≤ z.re → z.re ≤ c → ‖g n z‖ ≤ M)
    (harc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ y : ℝ, |y| ≤ δ →
      ‖g m (Complex.I * (y : ℂ)) - g n (Complex.I * (y : ℂ))‖ ≤ ε) :
    ∃ L : ℂ, Tendsto (fun n => g n (x₀ : ℂ)) atTop (𝓝 L) := by
  have hu := strip_cauchy_uniform (ι := Unit) (g := fun n _ => g n) hM hc hδ hx₀_lo hx₀_hi
    (fun n _ => hd n) (fun n _ => hb n)
    (fun ε hε => by obtain ⟨N, hN⟩ := harc ε hε; exact ⟨N, fun m hm n hn _ => hN m hm n hn⟩)
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := hu (ε / 2) (by positivity)
  exact ⟨N, fun m hm n hn => by rw [dist_eq_norm]; exact (hN m hm n hn ()).trans_lt (by linarith)⟩

-- ============================================================================
-- Section 2: Multi-time KMS / Hadamard three-lines operator bound
-- ============================================================================

section MultiTimeBound
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

abbrev CMat (α : Type) := Matrix α α ℂ

def toCMat (A : Matrix α α ℝ) : CMat α :=
  (Algebra.ofId ℝ ℂ).mapMatrix A

omit [Nonempty α] in
lemma toCMat_herm {H : Matrix α α ℝ} (hH : Hᵀ = H) : (toCMat H).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  rw [conjTranspose_apply]
  change star ((H j i : ℝ) : ℂ) = ((H i j : ℝ) : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal, ← Matrix.transpose_apply (M := H), hH]

omit [Nonempty α] in
lemma toCMat_exp (H : Matrix α α ℝ) : toCMat (NormedSpace.exp H) = NormedSpace.exp (toCMat H) := by
  let _ : NormedAlgebra ℚ (Matrix α α ℝ) := .restrictScalars ℚ ℝ _
  let f : Matrix α α ℝ →ₐ[ℝ] CMat α := (Algebra.ofId ℝ ℂ).mapMatrix
  exact NormedSpace.map_exp f f.toLinearMap.continuous_of_finiteDimensional H

omit [Nonempty α] in
private lemma cmat_exp_add_smul (H : CMat α) (a b : ℂ) :
    NormedSpace.exp ((a + b) • H) = NormedSpace.exp (a • H) * NormedSpace.exp (b • H) := by
  let _ : NormedAlgebra ℚ (CMat α) := .restrictScalars ℚ ℂ _
  rw [add_smul, NormedSpace.exp_add_of_commute (((Commute.refl H).smul_left _).smul_right _)]

omit [Nonempty α] in
lemma norm_exp_imag_herm {H : CMat α} (hH : H.IsHermitian) (y : ℝ) :
    ‖NormedSpace.exp ((Complex.I * (y : ℂ)) • H)‖ ≤ 1 := by
  let U : CMat α := NormedSpace.exp ((Complex.I * (y : ℂ)) • H)
  have hUH : Uᴴ = NormedSpace.exp ((-(Complex.I * (y : ℂ))) • H) := by
    rw [show U = NormedSpace.exp ((Complex.I * (y : ℂ)) • H) from rfl, ← Matrix.exp_conjTranspose,
      conjTranspose_smul, hH.eq]
    congr 1
    simp [Complex.conj_ofReal]
  have hU_unit : Uᴴ * U = 1 := by
    have h := (cmat_exp_add_smul H (-(Complex.I * (y : ℂ))) (Complex.I * (y : ℂ))).symm
    rw [hUH, h, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  have hsq : ‖(Matrix.toEuclideanLin U) v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 : @inner ℂ _ _ ((Matrix.toEuclideanLin U) v) ((Matrix.toEuclideanLin U) v) =
        @inner ℂ _ _ v v := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct]
      change (U *ᵥ v.ofLp) ⬝ᵥ star (U *ᵥ v.ofLp) = v.ofLp ⬝ᵥ star v.ofLp
      rw [Matrix.star_mulVec, dotProduct_comm, dotProduct_mulVec, vecMul_vecMul, hU_unit,
        vecMul_one, dotProduct_comm]
    have h2 := congrArg RCLike.re h1
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h2
    exact h2
  change ‖(Matrix.toEuclideanLin U) v‖ ≤ ‖v‖
  nlinarith [norm_nonneg ((Matrix.toEuclideanLin U) v), norm_nonneg v]

omit [Nonempty α] in
private lemma exp_herm_spectral {H : CMat α} (hH : H.IsHermitian) :
    NormedSpace.exp H = (hH.eigenvectorUnitary.val : CMat α) *
      NormedSpace.exp (diagonal fun i => (hH.eigenvalues i : ℂ)) *
      star (hH.eigenvectorUnitary.val : CMat α) := by
  let Q : CMat α := hH.eigenvectorUnitary.val
  let d : α → ℂ := fun i => (hH.eigenvalues i : ℂ)
  have hspec : H = Q * diagonal d * star Q := hH.spectral_theorem
  have hinv : star Q * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  have hmul : Q * star Q = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  let u : (CMat α)ˣ := ⟨Q, star Q, hmul, hinv⟩
  have h1 : H = (u : CMat α) * diagonal d * ↑(u⁻¹) := hspec
  conv_lhs => rw [h1]
  exact Matrix.exp_units_conj u (diagonal d)

lemma trace_exp_herm_pos {H : CMat α} (hH : H.IsHermitian) :
    0 < (trace (NormedSpace.exp H)).re ∧ (trace (NormedSpace.exp H)).im = 0 := by
  let Q : CMat α := hH.eigenvectorUnitary.val
  have hinv : star Q * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  have hconj := exp_herm_spectral hH
  have htr : trace (NormedSpace.exp H) = ∑ i : α, ((Real.exp (hH.eigenvalues i) : ℝ) : ℂ) := by
    rw [hconj, trace_mul_comm, ← mul_assoc, hinv, one_mul, exp_diagonal, trace]
    refine sum_congr rfl fun i _ => ?_
    simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  rw [htr]
  constructor
  · rw [Complex.re_sum]
    refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
    rw [Complex.ofReal_re]
    exact Real.exp_pos _
  · rw [Complex.im_sum]; simp

omit [Nonempty α] in
private lemma quad_form_le_opNorm (A : CMat α) (v : EuclideanSpace ℂ α) (hv : ‖v‖ = 1) :
    ‖@inner ℂ _ _ v ((Matrix.toEuclideanLin A) v)‖ ≤ ‖A‖ := by
  calc ‖@inner ℂ _ _ v ((Matrix.toEuclideanLin A) v)‖
      ≤ ‖v‖ * ‖(Matrix.toEuclideanLin A) v‖ := norm_inner_le_norm _ _
    _ = ‖(Matrix.toEuclideanLin A) v‖ := by rw [hv, one_mul]
    _ ≤ ‖A‖ * ‖v‖ := by
        rw [Matrix.l2_opNorm_def]; exact ContinuousLinearMap.le_opNorm _ v
    _ = ‖A‖ := by rw [hv, mul_one]

omit [Nonempty α] in
private lemma unitary_vec_norm {Q : CMat α} (hinv : star Q * Q = 1) (i : α) :
    ‖(WithLp.toLp 2 (fun j => Q j i) : EuclideanSpace ℂ α)‖ = 1 := by
  let v : EuclideanSpace ℂ α := WithLp.toLp 2 (fun j => Q j i)
  have h1 : @inner ℂ _ _ v v = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have h0 := congrFun (congrFun hinv i) i
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h0
    change (fun j => Q j i) ⬝ᵥ star (fun j => Q j i) = 1
    rw [dotProduct]; rw [← h0]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h2 := congrArg RCLike.re h1
  rw [inner_self_eq_norm_sq, show RCLike.re (1 : ℂ) = 1 from Complex.one_re] at h2
  nlinarith [norm_nonneg v]

omit [Nonempty α] in
private lemma mat_diag_quad (Q A : CMat α) (i : α) :
    (star Q * A * Q) i i =
      @inner ℂ _ _ (WithLp.toLp 2 fun j => Q j i)
        ((Matrix.toEuclideanLin A) (WithLp.toLp 2 fun j => Q j i)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (star Q * A * Q) i i = (A *ᵥ (fun j => Q j i)) ⬝ᵥ star (fun j => Q j i)
  rw [Matrix.mul_apply, dotProduct]
  calc ∑ j : α, (star Q * A) i j * Q j i
      = ∑ j : α, ∑ k : α, star (Q k i) * A k j * Q j i :=
          Finset.sum_congr rfl fun j _ => by
            rw [Matrix.mul_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by simp
    _ = ∑ k : α, (∑ j : α, A k j * Q j i) * star (Q k i) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by ring

omit [Nonempty α] in
private lemma isometry_of_unitary {U : CMat α} (hU : star U * U = 1)
    (v : EuclideanSpace ℂ α) : ‖(Matrix.toEuclideanLin U) v‖ = ‖v‖ := by
  have h1' : @inner ℂ _ _ ((Matrix.toEuclideanLin U) v) ((Matrix.toEuclideanLin U) v) =
      @inner ℂ _ _ v v := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct]
    change (U *ᵥ v.ofLp) ⬝ᵥ star (U *ᵥ v.ofLp) = v.ofLp ⬝ᵥ star v.ofLp
    rw [Matrix.star_mulVec, dotProduct_comm, dotProduct_mulVec, vecMul_vecMul,
      show Uᴴ * U = star U * U from rfl, hU, vecMul_one, dotProduct_comm]
  have h2' := congrArg RCLike.re h1'
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h2'
  nlinarith [norm_nonneg ((Matrix.toEuclideanLin U) v), norm_nonneg v]

omit [Nonempty α] in
lemma trace_exp_mul_bound {H : CMat α} (hH : H.IsHermitian) (A : CMat α) :
    ‖trace (A * NormedSpace.exp H)‖ ≤ ‖A‖ * (trace (NormedSpace.exp H)).re := by
  let Q : CMat α := hH.eigenvectorUnitary.val
  have hinv : star Q * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  have hconj := exp_herm_spectral hH
  have htr : trace (A * NormedSpace.exp H) = ∑ i : α,
      ((Real.exp (hH.eigenvalues i) : ℝ) : ℂ) * (star Q * A * Q) i i := by
    rw [hconj, ← mul_assoc A, ← mul_assoc A, trace_mul_comm, ← mul_assoc, ← mul_assoc,
      mul_assoc (star Q) A Q, exp_diagonal, trace]
    refine sum_congr rfl fun i _ => ?_
    simp [Matrix.mul_diagonal, mul_comm, Pi.coe_exp, Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  have hZ : (trace (NormedSpace.exp H)).re = ∑ i : α, Real.exp (hH.eigenvalues i) := by
    have hZ0 : trace (NormedSpace.exp H) = ∑ i : α, ((Real.exp (hH.eigenvalues i) : ℝ) : ℂ) := by
      rw [hconj, trace_mul_comm, ← mul_assoc, hinv, one_mul, exp_diagonal, trace]
      refine sum_congr rfl fun i _ => ?_
      simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
    rw [hZ0, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  rw [htr, hZ, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [mat_diag_quad Q A i]
  exact quad_form_le_opNorm A _ (unitary_vec_norm hinv i)

def cyclicProd (H : CMat α) (l : List (CMat α × ℂ)) : CMat α :=
  (l.map fun p => p.1 * NormedSpace.exp (p.2 • H)).prod

omit [Nonempty α] in
lemma cyclicProd_rotate (H : CMat α) (a b : List (CMat α × ℂ)) :
    trace (cyclicProd H (a ++ b)) = trace (cyclicProd H (b ++ a)) := by
  simp only [cyclicProd, List.map_append, List.prod_append]
  exact trace_mul_comm _ _

omit [Nonempty α] in
private lemma herm_eigenvalue_le_norm {H : CMat α} (hH : H.IsHermitian) (i : α) :
    |hH.eigenvalues i| ≤ ‖H‖ := by
  let Q : CMat α := hH.eigenvectorUnitary.val
  have hinv : star Q * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  have hsp : H = Q * diagonal (fun k => (hH.eigenvalues k : ℂ)) * star Q := hH.spectral_theorem
  let v : EuclideanSpace ℂ α := WithLp.toLp 2 (fun j => Q j i)
  have hv : ‖v‖ = 1 := unitary_vec_norm hinv i
  have hHQ : H * Q = Q * diagonal (fun k => (hH.eigenvalues k : ℂ)) := by
    calc H * Q = Q * diagonal (fun k => (hH.eigenvalues k : ℂ)) * star Q * Q := by
          conv_lhs => rw [hsp]
      _ = Q * diagonal (fun k => (hH.eigenvalues k : ℂ)) * (star Q * Q) := by rw [mul_assoc]
      _ = Q * diagonal (fun k => (hH.eigenvalues k : ℂ)) := by rw [hinv, mul_one]
  have hev : (Matrix.toEuclideanLin H) v = (hH.eigenvalues i : ℂ) • v := by
    ext j
    have h0 := congrFun (congrFun hHQ j) i
    simp only [Matrix.mul_apply] at h0
    change (H *ᵥ (fun k => Q k i)) j = (hH.eigenvalues i : ℂ) * Q j i
    rw [Matrix.mulVec, dotProduct, h0]
    simp [Matrix.diagonal_apply, mul_comm]
  have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap H) v
  change ‖(Matrix.toEuclideanLin H) v‖ ≤ ‖H‖ * ‖v‖ at hle
  rw [hev, norm_smul, Complex.norm_real, Real.norm_eq_abs, hv, mul_one, mul_one] at hle
  exact hle

omit [Nonempty α] in
private lemma diag_opNorm_le (d : α → ℂ) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i, ‖d i‖ ≤ M)
    (w : EuclideanSpace ℂ α) :
    ‖(Matrix.toEuclideanLin (diagonal d)) w‖ ≤ M * ‖w‖ := by
  have hsq : ‖(Matrix.toEuclideanLin (diagonal d)) w‖ ^ 2 ≤ (M * ‖w‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : ((Matrix.toEuclideanLin (diagonal d)) w) i = d i * w i := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
    rw [hi, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (sq_nonneg _)
  nlinarith [norm_nonneg ((Matrix.toEuclideanLin (diagonal d)) w), mul_nonneg hM (norm_nonneg w)]

omit [Nonempty α] in
private lemma exp_smul_herm_spectral {H : CMat α} (hH : H.IsHermitian) (x : ℝ) :
    NormedSpace.exp ((x : ℂ) • H) =
      (hH.eigenvectorUnitary.val : CMat α) *
        diagonal (fun i => ((Real.exp (x * hH.eigenvalues i) : ℝ) : ℂ)) *
        star (hH.eigenvectorUnitary.val : CMat α) := by
  let Q : CMat α := hH.eigenvectorUnitary.val
  have hinv : star Q * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  have hmul : Q * star Q = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  let d : α → ℂ := fun i => ((x * hH.eigenvalues i : ℝ) : ℂ)
  let u : (CMat α)ˣ := ⟨Q, star Q, hmul, hinv⟩
  have hspec_x : (x : ℂ) • H = (u : CMat α) * diagonal d * ↑(u⁻¹) := by
    have hsp : H = Q * diagonal (fun k => (hH.eigenvalues k : ℂ)) * star Q := hH.spectral_theorem
    change (x : ℂ) • H = Q * diagonal d * star Q
    conv_lhs => rw [hsp]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, d]
  rw [hspec_x, Matrix.exp_units_conj u (diagonal d), exp_diagonal]
  congr 2; ext i j; by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, d, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  · simp [diagonal_apply_ne _ hij]

omit [Nonempty α] in
private lemma opNorm_le_one_of_unitary {U : CMat α} (hU : star U * U = 1) : ‖U‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact (isometry_of_unitary hU v).le

omit [Nonempty α] in
private lemma norm_exp_strip_bound {H : CMat α} (hH : H.IsHermitian) {a b : ℝ} :
    ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖NormedSpace.exp (z • H)‖ ≤ Real.exp (max |a| |b| * ‖H‖) := by
  intro z hza hzb
  have hz : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp
  rw [hz, cmat_exp_add_smul H (z.re : ℂ) (Complex.I * (z.im : ℂ))]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (norm_exp_imag_herm hH z.im)).trans ?_)
  rw [exp_smul_herm_spectral hH z.re]
  let Q : CMat α := hH.eigenvectorUnitary.val
  have hinv : star Q * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  have hmul : Q * star Q = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  have hQ1 : ‖Q‖ ≤ 1 := opNorm_le_one_of_unitary hinv
  have hQs1 : ‖star Q‖ ≤ 1 := opNorm_le_one_of_unitary (by rw [star_star]; exact hmul)
  set M := Real.exp (max |a| |b| * ‖H‖)
  have hM_nn : 0 ≤ M := (Real.exp_pos _).le
  have hd_le (i : α) : ‖((Real.exp (z.re * hH.eigenvalues i) : ℝ) : ℂ)‖ ≤ M := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have hz_abs : |z.re| ≤ max |a| |b| := abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
       by linarith [le_abs_self b, le_max_right |a| |b|]⟩
    calc z.re * hH.eigenvalues i ≤ |z.re * hH.eigenvalues i| := le_abs_self _
      _ = |z.re| * |hH.eigenvalues i| := abs_mul _ _
      _ ≤ max |a| |b| * ‖H‖ :=
          mul_le_mul hz_abs (herm_eigenvalue_le_norm hH i) (abs_nonneg _)
            (le_trans (abs_nonneg a) (le_max_left _ _))
  have hD : ‖diagonal fun i => ((Real.exp (z.re * hH.eigenvalues i) : ℝ) : ℂ)‖ ≤ M := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ hM_nn (diag_opNorm_le _ hM_nn hd_le)
  calc ‖Q * diagonal (fun i => ((Real.exp (z.re * hH.eigenvalues i) : ℝ) : ℂ)) * star Q‖
      ≤ ‖Q * diagonal (fun i => ((Real.exp (z.re * hH.eigenvalues i) : ℝ) : ℂ))‖ * ‖star Q‖ :=
        norm_mul_le _ _
    _ ≤ (‖Q‖ * ‖diagonal (fun i => ((Real.exp (z.re * hH.eigenvalues i) : ℝ) : ℂ))‖) * ‖star Q‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * M) * 1 := mul_le_mul (mul_le_mul hQ1 hD (norm_nonneg _) zero_le_one) hQs1
        (norm_nonneg _) (by linarith)
    _ = M := by ring

private lemma cyclic_vertex_bound {H : CMat α} (hH : H.IsHermitian)
    (l : List (CMat α × ℂ)) (hre : ∀ p ∈ l, p.2.re = 0)
    (M : CMat α) (y : ℝ) :
    ‖trace (M * NormedSpace.exp ((1 + Complex.I * (y : ℂ)) • H) * cyclicProd H l)‖ ≤
      ‖M‖ * (l.map fun p => ‖p.1‖).prod * (trace (NormedSpace.exp H)).re := by
  have he : NormedSpace.exp ((1 + Complex.I * (y : ℂ)) • H) =
      NormedSpace.exp ((1 : ℂ) • H) * NormedSpace.exp ((Complex.I * (y : ℂ)) • H) :=
    cmat_exp_add_smul H 1 (Complex.I * (y : ℂ))
  rw [he, one_smul]
  have hrot : trace (M * (NormedSpace.exp H * NormedSpace.exp ((Complex.I * (y : ℂ)) • H)) * cyclicProd H l) =
      trace ((NormedSpace.exp ((Complex.I * (y : ℂ)) • H) * cyclicProd H l * M) * NormedSpace.exp H) := by
    calc trace (M * (NormedSpace.exp H * NormedSpace.exp ((Complex.I * (y : ℂ)) • H)) * cyclicProd H l)
        = trace ((M * NormedSpace.exp H) * (NormedSpace.exp ((Complex.I * (y : ℂ)) • H) * cyclicProd H l)) := by
            simp only [mul_assoc]
      _ = trace ((NormedSpace.exp ((Complex.I * (y : ℂ)) • H) * cyclicProd H l) * (M * NormedSpace.exp H)) :=
            trace_mul_comm _ _
      _ = trace ((NormedSpace.exp ((Complex.I * (y : ℂ)) • H) * cyclicProd H l * M) * NormedSpace.exp H) := by
            simp only [mul_assoc]
  rw [hrot]
  refine (trace_exp_mul_bound hH _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (trace_exp_herm_pos hH).1.le
  have hnorm_l : ∀ l : List (CMat α × ℂ), (∀ p ∈ l, p.2.re = 0) →
      ‖cyclicProd H l‖ ≤ (l.map fun p => ‖p.1‖).prod := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [cyclicProd, List.map_nil, List.prod_nil]
      rw [Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    | cons p ps ih =>
      intro hre'
      simp only [cyclicProd, List.map_cons, List.prod_cons]
      refine (norm_mul_le _ _).trans ?_
      have hp0 : p.2 = Complex.I * (p.2.im : ℂ) := by
        apply Complex.ext <;> simp [hre' p (List.mem_cons_self ..)]
      have hpe : ‖p.1 * NormedSpace.exp (p.2 • H)‖ ≤ ‖p.1‖ := by
        rw [hp0]
        exact (norm_mul_le _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) (norm_exp_imag_herm hH p.2.im))
      exact mul_le_mul hpe (ih (fun q hq => hre' q (List.mem_cons_of_mem _ hq)))
        (norm_nonneg _) (norm_nonneg _)
  have hnorm_l' := hnorm_l l hre
  calc ‖NormedSpace.exp ((Complex.I * (y : ℂ)) • H) * cyclicProd H l * M‖
      ≤ ‖NormedSpace.exp ((Complex.I * (y : ℂ)) • H) * cyclicProd H l‖ * ‖M‖ := norm_mul_le _ _
    _ ≤ (‖NormedSpace.exp ((Complex.I * (y : ℂ)) • H)‖ * ‖cyclicProd H l‖) * ‖M‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * (l.map fun p => ‖p.1‖).prod) * ‖M‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (norm_exp_imag_herm hH y) hnorm_l' (norm_nonneg _) zero_le_one)
          (norm_nonneg _)
    _ = ‖M‖ * (l.map fun p => ‖p.1‖).prod := by ring

private lemma cyclic_bound_aux {H : CMat α} (hH : H.IsHermitian) :
    ∀ k : ℕ, ∀ l : List (CMat α × ℂ),
      (l.filter fun p => decide (0 < p.2.re)).length ≤ k →
      (∀ p ∈ l, 0 ≤ p.2.re) →
      (l.map fun p => p.2.re).sum = 1 →
      ‖trace (cyclicProd H l)‖ ≤ (l.map fun p => ‖p.1‖).prod * (trace (exp H)).re := by
  intro k
  induction k with
  | zero =>
    intro l hlen hnn hsum
    have hall : ∀ p ∈ l, p.2.re = 0 := by
      intro p hp
      have h0 : p.2.re ≤ 0 := by
        by_contra! hpos
        have hm : p ∈ l.filter (fun q => decide (0 < q.2.re)) :=
          List.mem_filter.mpr ⟨hp, decide_eq_true hpos⟩
        have := List.length_pos_of_mem hm
        omega
      linarith [hnn p hp]
    have hs0 : (l.map fun p => p.2.re).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact hall p hp
    linarith
  | succ k ih =>
    intro l hlen hnn hsum
    by_cases h1 : (l.filter fun p => decide (0 < p.2.re)).length ≤ 1
    · have hex : ∃ p ∈ l, 0 < p.2.re := by
        by_contra! h0
        have hs0 : (l.map fun p => p.2.re).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          linarith [hnn p hp, h0 p hp]
        linarith
      obtain ⟨p, hp, hpp⟩ := hex
      obtain ⟨a, b, rfl⟩ := List.append_of_mem hp
      have huniq : ∀ q ∈ b ++ a, q.2.re = 0 := by
        intro q hq
        have hqnn : 0 ≤ q.2.re := by
          rcases List.mem_append.mp hq with hb | ha
          · exact hnn q (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
          · exact hnn q (List.mem_append_left _ ha)
        by_contra hne
        have hqp : 0 < q.2.re := lt_of_le_of_ne hqnn (Ne.symm hne)
        have hlen2 : 2 ≤ ((a ++ p :: b).filter fun x => decide (0 < x.2.re)).length := by
          rw [List.filter_append, List.filter_cons,
            ite_eq_left (decide_eq_true hpp : decide (0 < p.2.re) = true),
            List.length_append, List.length_cons]
          rcases List.mem_append.mp hq with hb | ha
          · have hm : q ∈ b.filter (fun x => decide (0 < x.2.re)) :=
              List.mem_filter.mpr ⟨hb, decide_eq_true hqp⟩
            have := List.length_pos_of_mem hm
            omega
          · have hm : q ∈ a.filter (fun x => decide (0 < x.2.re)) :=
              List.mem_filter.mpr ⟨ha, decide_eq_true hqp⟩
            have := List.length_pos_of_mem hm
            omega
        omega
      have hpre : p.2.re = 1 := by
        have hrest : ((b ++ a).map fun q => q.2.re).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
          exact huniq q hq
        rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hsum
        rw [List.map_append, List.sum_append] at hrest
        linarith
      have hpeq : p.2 = 1 + Complex.I * (p.2.im : ℂ) := by
        apply Complex.ext <;> simp [hpre]
      rw [cyclicProd_rotate H a (p :: b), List.cons_append, cyclicProd, List.map_cons,
        List.prod_cons, hpeq]
      have hbd := cyclic_vertex_bound hH (b ++ a) huniq p.1 p.2.im
      refine hbd.trans_eq ?_
      simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
      ring
    · push Not at h1
      have hsplit : ∃ a b c : List (CMat α × ℂ), ∃ p q : CMat α × ℂ,
          l = a ++ p :: b ++ q :: c ∧ 0 < p.2.re ∧ 0 < q.2.re := by
        have hf := List.length_pos_iff.mp (by omega : 0 < (l.filter fun x => decide (0 < x.2.re)).length)
        have ⟨p, hp⟩ : ∃ p ∈ l, 0 < p.2.re := by
          by_contra! h0
          have : l.filter (fun x => decide (0 < x.2.re)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx; simp [not_lt.mpr (h0 x hx)]
          exact hf this
        obtain ⟨a, r, rfl⟩ := List.append_of_mem hp.1
        have hlen_r : 0 < ((a ++ r).filter fun x => decide (0 < x.2.re)).length := by
          rw [List.filter_append, List.filter_cons,
            ite_eq_left (decide_eq_true hp.2 : decide (0 < p.2.re) = true),
            List.length_append, List.length_cons] at h1
          rw [List.filter_append, List.length_append]; omega
        by_cases hr : ∃ q ∈ r, 0 < q.2.re
        · obtain ⟨q, hq, hqp⟩ := hr
          obtain ⟨b, c, rfl⟩ := List.append_of_mem hq
          exact ⟨a, b, c, p, q, by simp [List.append_assoc], hp.2, hqp⟩
        · push Not at hr
          have ha : ∃ q ∈ a, 0 < q.2.re := by
            by_contra! h0
            have h1' : a.filter (fun x => decide (0 < x.2.re)) = [] := by
              rw [List.filter_eq_nil_iff]; intro x hx; simp [not_lt.mpr (h0 x hx)]
            have h2' : r.filter (fun x => decide (0 < x.2.re)) = [] := by
              rw [List.filter_eq_nil_iff]; intro x hx; simp [not_lt.mpr (hr x hx)]
            rw [List.filter_append, h1', h2'] at hlen_r
            simp at hlen_r
          obtain ⟨q, hq, hqp⟩ := ha
          obtain ⟨u, v, rfl⟩ := List.append_of_mem hq
          exact ⟨u, v, r, q, p, by simp [List.append_assoc], hqp, hp.2⟩
      obtain ⟨a, b, c, p, q, rfl, hpp, hqq⟩ := hsplit
      -- Rotate so p is first: p :: (b ++ q :: (c ++ a))
      let tail := c ++ a
      let rot (s : ℂ) : List (CMat α × ℂ) :=
        (p.1, s) :: b ++ (q.1, (p.2 + q.2) - s) :: tail
      have hrot_eq : trace (cyclicProd H (a ++ p :: b ++ q :: c)) = trace (cyclicProd H (rot p.2)) := by
        have := cyclicProd_rotate H a (p :: b ++ q :: c)
        rw [show a ++ (p :: b ++ q :: c) = a ++ p :: b ++ q :: c by simp [List.append_assoc]] at this
        rw [this]
        congr 2
        simp [rot, tail, List.append_assoc]
      let f : ℂ → ℂ := fun s => trace (cyclicProd H (rot s))
      set u : ℝ := p.2.re + q.2.re
      have hu_pos : 0 < u := add_pos hpp hqq
      have hfd : DiffContOnCl ℂ f (HadamardThreeLines.verticalStrip 0 u) := by
        have hdiff : Differentiable ℂ f := by
          have hexp_d : Differentiable ℂ (fun s : ℂ => NormedSpace.exp (s • H)) := by
            let _ : NormedAlgebra ℚ (CMat α) := .restrictScalars ℚ ℂ _
            intro s
            exact (hasDerivAt_exp_smul_const H s).differentiableAt
          have h1 : f = fun s => trace (p.1 * NormedSpace.exp (s • H) * cyclicProd H b *
              (q.1 * NormedSpace.exp (((p.2 + q.2) - s) • H)) * cyclicProd H tail) := by
            funext s; simp only [f, rot, cyclicProd, List.cons_append, List.map_cons,
              List.prod_cons, List.map_append, List.prod_append, mul_assoc]
          rw [h1]
          have hd_mat : Differentiable ℂ (fun s => p.1 * NormedSpace.exp (s • H) * cyclicProd H b *
              (q.1 * NormedSpace.exp (((p.2 + q.2) - s) • H)) * cyclicProd H tail) := by
            have hA : Differentiable ℂ (fun s : ℂ => NormedSpace.exp (s • H)) := hexp_d
            have hB : Differentiable ℂ (fun s : ℂ => NormedSpace.exp (((p.2 + q.2) - s) • H)) :=
              hexp_d.comp ((differentiable_const _).sub differentiable_id)
            exact ((((differentiable_const _).mul hA).mul_const _).mul
              ((differentiable_const _).mul hB)).mul_const _
          exact ((Matrix.traceLinearMap α ℂ ℂ).toContinuousLinearMap.differentiable).comp hd_mat
        exact hdiff.diffContOnCl
      have hfb : BddAbove ((norm ∘ f) '' HadamardThreeLines.verticalClosedStrip 0 u) := by
        let C1 := Real.exp (max |(0 : ℝ)| |u| * ‖H‖)
        let B0 := (Fintype.card α : ℝ) * (‖p.1‖ * C1 * ‖cyclicProd H b‖ *
          (‖q.1‖ * C1) * ‖cyclicProd H tail‖)
        refine ⟨B0, ?_⟩
        rintro _ ⟨s, hs, rfl⟩
        simp only [Function.comp_apply, f]
        have hmat_eq : cyclicProd H (rot s) = p.1 * NormedSpace.exp (s • H) * cyclicProd H b *
            (q.1 * NormedSpace.exp (((p.2 + q.2) - s) • H)) * cyclicProd H tail := by
          simp only [rot, cyclicProd, List.cons_append, List.map_cons,
            List.prod_cons, List.map_append, List.prod_append, mul_assoc]
        rw [hmat_eq]
        have htr_le (A : CMat α) : ‖trace A‖ ≤ (Fintype.card α : ℝ) * ‖A‖ := by
          rw [trace]
          refine (norm_sum_le _ _).trans ?_
          have h1 : ∀ i : α, ‖A i i‖ ≤ ‖A‖ := fun i => by
            let v : EuclideanSpace ℂ α := WithLp.toLp 2 (Pi.single i 1)
            have hv : ‖v‖ = 1 := by simp [v]
            have he : A i i = @inner ℂ _ _ v ((Matrix.toEuclideanLin A) v) := by
              rw [EuclideanSpace.inner_eq_star_dotProduct]
              change A i i = (A *ᵥ Pi.single i (1 : ℂ)) ⬝ᵥ star (Pi.single i (1 : ℂ))
              simp [Matrix.mulVec, dotProduct, Pi.single_apply]
            rw [he]
            exact quad_form_le_opNorm A v hv
          calc ∑ i : α, ‖A i i‖ ≤ ∑ _i : α, ‖A‖ := Finset.sum_le_sum fun i _ => h1 i
            _ = (Fintype.card α : ℝ) * ‖A‖ := by simp
        refine (htr_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        have hs' : 0 ≤ s.re ∧ s.re ≤ u := by simpa [HadamardThreeLines.verticalClosedStrip] using hs
        have hse1 := norm_exp_strip_bound hH (a := 0) (b := u) s hs'.1 hs'.2
        have hse2 := norm_exp_strip_bound hH (a := 0) (b := u) ((p.2 + q.2) - s)
          (by simp [Complex.sub_re, Complex.add_re]; linarith [hs'.2])
          (by simp [Complex.sub_re, Complex.add_re]; linarith [hs'.1])
        calc ‖p.1 * NormedSpace.exp (s • H) * cyclicProd H b * (q.1 * NormedSpace.exp (((p.2 + q.2) - s) • H)) *
              cyclicProd H tail‖
            ≤ ‖p.1 * NormedSpace.exp (s • H) * cyclicProd H b * (q.1 * NormedSpace.exp (((p.2 + q.2) - s) • H))‖ *
                ‖cyclicProd H tail‖ := norm_mul_le _ _
          _ ≤ ‖p.1 * NormedSpace.exp (s • H) * cyclicProd H b‖ *
                ‖q.1 * NormedSpace.exp (((p.2 + q.2) - s) • H)‖ * ‖cyclicProd H tail‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ (‖p.1 * NormedSpace.exp (s • H)‖ * ‖cyclicProd H b‖) *
                (‖q.1‖ * ‖NormedSpace.exp (((p.2 + q.2) - s) • H)‖) * ‖cyclicProd H tail‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (norm_mul_le _ _) (norm_mul_le _ _) (norm_nonneg _)
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
          _ ≤ ((‖p.1‖ * C1) * ‖cyclicProd H b‖) * (‖q.1‖ * C1) * ‖cyclicProd H tail‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul
                  (mul_le_mul_of_nonneg_right
                    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hse1 (norm_nonneg _))) (norm_nonneg _))
                  (mul_le_mul_of_nonneg_left hse2 (norm_nonneg _))
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
                    (norm_nonneg _)))
                (norm_nonneg _)
      have hprod_eq (s : ℂ) : ((rot s).map fun x => ‖x.1‖).prod =
          ((a ++ p :: b ++ q :: c).map fun x => ‖x.1‖).prod := by
        simp only [rot, tail, List.cons_append, List.map_cons, List.prod_cons,
          List.map_append, List.prod_append]
        ring
      have hsum_eq (s : ℂ) : ((rot s).map fun x => x.2.re).sum = 1 := by
        simp only [rot, tail, List.cons_append, List.map_cons, List.sum_cons,
          List.map_append, List.sum_append, Complex.sub_re, Complex.add_re] at hsum ⊢
        linarith
      have hlen_bd (s : ℂ) (hs0 : s.re = 0 ∨ s.re = u) :
          ((rot s).filter fun x => decide (0 < x.2.re)).length ≤ k := by
        have hfc (x : CMat α × ℂ) (xs : List (CMat α × ℂ)) :
            ((x :: xs).filter fun y => decide (0 < y.2.re)).length =
              (if 0 < x.2.re then 1 else 0) + (xs.filter fun y => decide (0 < y.2.re)).length := by
          rw [List.filter_cons]; split_ifs <;> simp_all <;> omega
        have hfa (xs ys : List (CMat α × ℂ)) :
            ((xs ++ ys).filter fun y => decide (0 < y.2.re)).length =
              (xs.filter fun y => decide (0 < y.2.re)).length +
              (ys.filter fun y => decide (0 < y.2.re)).length := by
          rw [List.filter_append, List.length_append]
        have horig : ((a ++ p :: b ++ q :: c).filter fun x => decide (0 < x.2.re)).length =
            ((b ++ tail).filter fun x => decide (0 < x.2.re)).length + 2 := by
          simp only [tail, List.append_assoc, hfa, hfc, hpp, hqq, ite_true]; omega
        have hnew : ((rot s).filter fun x => decide (0 < x.2.re)).length ≤
            ((b ++ tail).filter fun x => decide (0 < x.2.re)).length + 1 := by
          simp only [rot, List.cons_append, hfc, hfa]
          rcases hs0 with h0 | hu'
          · have h1' : ¬ (0 < s.re) := by linarith
            simp only [h1', ite_false]; split_ifs <;> omega
          · have h2' : ¬ (0 < ((p.2 + q.2) - s).re) := by
              simp [Complex.sub_re, Complex.add_re, u] at hu' ⊢; linarith
            simp only [h2', ite_false]; split_ifs <;> omega
        omega
      have hnn_rot (s : ℂ) (hs : s ∈ HadamardThreeLines.verticalClosedStrip 0 u) :
          ∀ x ∈ rot s, 0 ≤ x.2.re := by
        intro x hx
        simp only [rot, tail, List.cons_append, List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | hb | rfl | hc | ha
        · exact hs.1
        · exact hnn x (by simp [List.mem_append, hb])
        · simp [Complex.sub_re, Complex.add_re]; linarith [hs.2]
        · exact hnn x (by simp [List.mem_append, hc])
        · exact hnn x (by simp [List.mem_append, ha])
      set Mval := ((a ++ p :: b ++ q :: c).map fun x => ‖x.1‖).prod * (trace (NormedSpace.exp H)).re
      have hM_nn : 0 ≤ Mval := mul_nonneg (List.prod_nonneg (fun x hx => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _))
        (trace_exp_herm_pos hH).1.le
      have hleft : ∀ s ∈ Complex.re ⁻¹' {0}, ‖f s‖ ≤ Mval := by
        intro s hs
        have hsr : s.re = 0 := hs
        have hb0 := ih (rot s) (hlen_bd s (.inl hsr))
          (hnn_rot s ⟨hsr.ge, by linarith⟩) (hsum_eq s)
        simpa only [f, hprod_eq s, Mval] using hb0
      have hright : ∀ s ∈ Complex.re ⁻¹' {u}, ‖f s‖ ≤ Mval := by
        intro s hs
        have hsr : s.re = u := hs
        have hb0 := ih (rot s) (hlen_bd s (.inr hsr))
          (hnn_rot s ⟨by linarith, hsr.le⟩) (hsum_eq s)
        simpa only [f, hprod_eq s, Mval] using hb0
      have hht := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
        hu_pos ⟨hpp.le, by linarith⟩ hfd hfb hleft hright
      rw [hrot_eq]
      refine hht.trans_eq ?_
      simp only [sub_zero]
      by_cases hM0 : Mval = 0
      · have h1m : 1 - p.2.re / u ≠ 0 := by
          have : p.2.re / u < 1 := (div_lt_one hu_pos).mpr (by linarith)
          linarith
        simp [hM0, Real.zero_rpow h1m]
      · have hMp : 0 < Mval := lt_of_le_of_ne hM_nn (Ne.symm hM0)
        rw [← Real.rpow_add hMp]; norm_num

theorem multi_time_bound {H : Matrix α α ℝ} (hH : Hᵀ = H)
    (l : List (CMat α × ℂ)) (hnn : ∀ p ∈ l, 0 ≤ p.2.re)
    (hsum : (l.map fun p => p.2.re).sum = 1) :
    ‖trace (cyclicProd (toCMat H) l) / trace (exp (toCMat H))‖ ≤
      (l.map fun p => ‖p.1‖).prod := by
  have hHc : (toCMat H).IsHermitian := toCMat_herm hH
  have hZp := trace_exp_herm_pos hHc
  have hZnorm : ‖trace (NormedSpace.exp (toCMat H))‖ = (trace (NormedSpace.exp (toCMat H))).re := by
    have hte : trace (NormedSpace.exp (toCMat H)) = ((trace (NormedSpace.exp (toCMat H))).re : ℂ) := by
      apply Complex.ext <;> simp [hZp.2]
    conv_lhs => rw [hte]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZp.1]
  rw [norm_div, hZnorm, div_le_iff₀ hZp.1]
  exact cyclic_bound_aux hHc l.length l
    ((List.length_filter_le _ _).trans le_rfl) hnn hsum

end MultiTimeBound

end FCCC.MT
end
