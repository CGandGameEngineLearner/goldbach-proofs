import Lib.Analytic.EntireLFunction

/-!
# An exponential-decay Tauberian theorem on a half-plane

Let `R` be measurable and Lipschitz on `v ≥ 0`, and let its transform `∫₀^∞ R(v) e^{(1 - s) v} dv`
be `(F s - F 1) / (s - 1)` in `re s > 2`. Suppose `F` is holomorphic and uniformly bounded on the
fixed half-plane `re s ≥ 1 - η` (`η > 0`). Then `|R(v)| ≤ exp (-c * v)` for every `c < η` and
all large `v` (`New.eventually_abs_le_exp_neg_of_transform`). The theorem is meant for the remainder
in the prime ideal theorem for a sum over prime powers with weights that vanish at the cutoff `x`:
at `x = e ^ v` it is Lipschitz in `v`, yielding power saving `|R(e^v)| ≤ x ^ (-c)`.

The proof reads one Taylor coefficient of the transform at a far point `1 + H` in two ways. It is a
mean of `R` against a Gamma density that is concentrated at the given point `u`, hence close to
`R(u)`; and it is small by Cauchy's estimate on a disc that reaches left of the line `re s = 1`
into `re s ≥ 1 - η`.

## Relation to the literature

Known result: the passage from a half-plane of nonvanishing to a power-saving error term in the prime
number theorem. Source: Montgomery and Vaughan, Multiplicative Number Theory I, 2007, Section 6.2,
where a contour integral is used in place of the Taylor coefficient.
-/

open Complex Filter MeasureTheory Metric Set Topology

open scoped Nat Real

namespace New

/-- Differentiation under the integral sign. Let `R` be measurable with `|R v| ≤ C e^{α v}` for
`v ≥ 0`, and let `Φ s` be its transform `∫₀^∞ R(v) e^{(1 - s) v} dv` in `re s > 1 + α`. Then, for
such `s`, the function `(-v)^k R(v) e^{(1 - s) v}` is integrable on `(0, ∞)`, and its integral is
the `k`-th derivative of `Φ` at `s`. -/
lemma iteratedDeriv_transform {R : ℝ → ℝ} {C α : ℝ} {Φ : ℂ → ℂ} (hR : Measurable R)
    (R_le : ∀ v : ℝ, 0 ≤ v → |R v| ≤ C * rexp (α * v))
    (Φ_eq : ∀ s : ℂ, 1 + α < s.re → Φ s = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v))
    (k : ℕ) (s : ℂ) (hs : 1 + α < s.re) :
    IntegrableOn (fun v : ℝ ↦ (-v) ^ k * R v * cexp ((1 - s) * v)) (Ioi 0) ∧
      iteratedDeriv k Φ s = ∫ v in Ioi (0 : ℝ), (-v) ^ k * R v * cexp ((1 - s) * v) := by
  induction k generalizing s with
  | zero => simp [integrableOn_laplace_of_abs_le hR R_le hs, Φ_eq s hs]
  | succ k ih =>
    obtain ⟨ε, hε, hεs⟩ : ∃ ε > 0, 2 * ε < s.re - (1 + α) := exists_pos_mul_lt (sub_pos.2 hs) 2
    have h_nhds : {z : ℂ | 1 + α < z.re} ∈ 𝓝 s := (isOpen_re_gt _).mem_nhds hs
    let G (z : ℂ) (v : ℝ) : ℂ := (-v) ^ k * R v * cexp ((1 - z) * v)
    -- On `re z > 2 ε + 1 + α` the derivative in `z` is dominated by `‖G (ε + 1 + α)‖ / ε`, since
    -- `ε v ≤ e^{ε v}`.
    have h_dom (v : ℝ) (hv : 0 < v) (z : ℂ) (hz : 2 * ε + (1 + α) < z.re) :
        ‖-v * G z v‖ ≤ ‖G (ε + (1 + α)) v‖ / ε := by
      have h_exp_le : v * ε * rexp ((1 - z.re) * v) ≤ rexp ((1 - (ε + (1 + α))) * v) := by
        grw [lt_add_one (v * ε), Real.add_one_le_exp, ← Real.exp_add, Real.exp_le_exp]
        nlinarith
      have h_norm (w : ℂ) : ‖G w v‖ = v ^ k * |R v| * rexp ((1 - w.re) * v) := by
        simp [G, abs_of_pos hv, norm_exp]
      rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hv.le, h_norm, h_norm, add_re,
        add_re, ofReal_re, one_re, ofReal_re, le_div_iff₀ hε]
      calc v * (v ^ k * |R v| * rexp ((1 - z.re) * v)) * ε
          = v ^ k * |R v| * (v * ε * rexp ((1 - z.re) * v)) := by ring
        _ ≤ v ^ k * |R v| * rexp ((1 - (ε + (1 + α))) * v) := by gcongr
    have h_diff (v : ℝ) (z : ℂ) : HasDerivAt (fun z : ℂ ↦ G z v) (-v * G z v) z := by
      simpa [G, mul_comm, mul_left_comm] using
        (((hasDerivAt_id z).const_sub 1).mul_const (v : ℂ)).cexp.const_mul ((-v : ℂ) ^ k * R v)
    have h_meas : ∀ᶠ z in 𝓝 s, AEStronglyMeasurable (G z) (volume.restrict (Ioi 0)) :=
      .mono h_nhds fun z hz ↦ (ih z hz).left.aestronglyMeasurable
    have h_bound_int : IntegrableOn (fun v : ℝ ↦ ‖G (ε + (1 + α)) v‖ / ε) (Ioi 0) :=
      (ih (ε + (1 + α)) (by simpa using hε)).left.norm.div_const ε
    obtain ⟨h_int, h_deriv⟩ : IntegrableOn (fun v : ℝ ↦ -v * G s v) (Ioi 0) volume ∧
        HasDerivAt (fun z : ℂ ↦ ∫ v in Ioi 0, G z v) (∫ v in Ioi 0, -v * G s v) s :=
      hasDerivAt_integral_of_dominated_loc_of_deriv_le
        ((isOpen_re_gt _).mem_nhds (lt_tsub_iff_right.1 hεs)) h_meas (ih s hs).left (by fun_prop)
        (ae_restrict_of_forall_mem measurableSet_Ioi h_dom) h_bound_int
        (.of_forall fun v z _ ↦ h_diff v z)
    have h_eq : iteratedDeriv k Φ =ᶠ[𝓝 s] fun z : ℂ ↦ ∫ v in Ioi 0, G z v :=
      .mono h_nhds fun z hz ↦ (ih z hz).right
    have h_succ (v : ℝ) : (-v : ℂ) ^ (k + 1) * R v * cexp ((1 - s) * v) = -v * G s v := by
      simp [G, pow_succ', mul_assoc]
    simp only [h_succ, iteratedDeriv_succ]
    exact ⟨h_int, (h_deriv.congr_of_eventuallyEq h_eq).deriv⟩

/-- For `H > 0` the moments of `e^{-H v}` on `(0, ∞)` exist: the function `v ^ j e^{-H v}` is
integrable there, with integral `j! / H ^ (j + 1)`. -/
lemma integrableOn_and_integral_pow_mul_exp_neg_mul {H : ℝ} (hH : 0 < H) (j : ℕ) :
    IntegrableOn (fun v : ℝ ↦ v ^ j * rexp (-H * v)) (Ioi 0) ∧
      ∫ v in Ioi (0 : ℝ), v ^ j * rexp (-H * v) = j ! / H ^ (j + 1) := by
  have h_eq : ∫ v in Ioi (0 : ℝ), v ^ j * rexp (-H * v) = j ! / H ^ (j + 1) :=
    mod_cast laplace_pow (s := H) (by simpa) j
  exact ⟨.of_integral_ne_zero (h_eq.trans_ne (by positivity)), h_eq⟩

/-- For `H > 0` and the mean `u = (k + 1) / H` of the Gamma density
`H ^ (k + 1) v ^ k e^{-H v} / k!`, the function `v ^ k e^{-H v} (a + b (v - u)²)` is integrable on
`(0, ∞)`, with integral `k! / H ^ (k + 1) (a + b (k + 1) / H²)`. -/
lemma integrableOn_and_integral_gamma_mul_quadratic {H : ℝ} (hH : 0 < H) (k : ℕ) (a b : ℝ) :
    IntegrableOn (fun v : ℝ ↦ v ^ k * rexp (-H * v) * (a + b * (v - (k + 1) / H) ^ 2)) (Ioi 0) ∧
      ∫ v in Ioi (0 : ℝ), v ^ k * rexp (-H * v) * (a + b * (v - (k + 1) / H) ^ 2) =
        k ! / H ^ (k + 1) * (a + b * ((k + 1) / H ^ 2)) := by
  let f (j : ℕ) (v : ℝ) : ℝ := v ^ j * rexp (-H * v)
  have h_moment (j : ℕ) : IntegrableOn (f j) (Ioi 0) ∧
      ∫ v in Ioi (0 : ℝ), f j v = j ! / H ^ (j + 1) :=
    integrableOn_and_integral_pow_mul_exp_neg_mul hH j
  have h_expand (v : ℝ) : v ^ k * rexp (-H * v) * (a + b * (v - (k + 1) / H) ^ 2) =
      (a + b * ((k + 1) / H) ^ 2) * f k v - 2 * b * ((k + 1) / H) * f (k + 1) v +
        b * f (k + 2) v := by ring
  have h_int (j : ℕ) (c : ℝ) : IntegrableOn (fun v : ℝ ↦ c * f j v) (Ioi 0) :=
    (h_moment j).left.const_mul c
  simp only [h_expand]
  refine ⟨((h_int k _).sub (h_int (k + 1) _)).add (h_int (k + 2) _), ?_⟩
  rw [integral_add ((h_int k _).sub' (h_int (k + 1) _)) (h_int (k + 2) _),
    integral_sub (h_int k _) (h_int (k + 1) _)]
  simp only [integral_const_mul, (h_moment _).right, Nat.factorial_succ]
  push_cast
  field

variable {R : ℝ → ℝ} {F Φ : ℂ → ℂ} {C L : ℝ}

/-- Let `R` be measurable with `|R v| ≤ C e^v` for `v ≥ 0`, let `Φ s` be its transform
`∫₀^∞ R(v) e^{(1 - s) v} dv` in `re s > 2`, and let `H > 1`. The number
`(-H) ^ k H Φ⁽ᵏ⁾(1 + H) / k!` is the mean of `R` for the Gamma density
`H ^ (k + 1) v ^ k e^{-H v} / k!`, which has mean `(k + 1) / H` and variance `(k + 1) / H²`. So if
`|R v - c| ≤ a + b (v - (k + 1) / H)²` for all `v > 0`, it is within `a + b (k + 1) / H²` of `c`. -/
lemma norm_taylorCoeff_transform_sub_le (hR : Measurable R)
    (R_le : ∀ v : ℝ, 0 ≤ v → |R v| ≤ C * rexp v)
    (Φ_eq : ∀ s : ℂ, 2 < s.re → Φ s = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v))
    {H a b c : ℝ} (hH : 1 < H) (k : ℕ)
    (h_near : ∀ v : ℝ, 0 < v → |R v - c| ≤ a + b * (v - (k + 1) / H) ^ 2) :
    ‖(-H) ^ k * H / k ! * iteratedDeriv k Φ (1 + H) - c‖ ≤ a + b * ((k + 1) / H ^ 2) := by
  have hH_pos : 0 < H := one_pos.trans hH
  obtain ⟨moment_int, moment⟩ := integrableOn_and_integral_pow_mul_exp_neg_mul hH_pos k
  obtain ⟨int_major, major_integral⟩ :=
    integrableOn_and_integral_gamma_mul_quadratic hH_pos k a b
  have hH_re : 1 + 1 < (1 + H : ℂ).re := by simp [hH]
  obtain ⟨h_int, h_deriv⟩ := iteratedDeriv_transform (α := 1) hR (by simpa using R_le)
    (fun s hs ↦ Φ_eq s (by linarith)) k (1 + H) hH_re
  have h_real (v : ℝ) : (-v) ^ k * R v * cexp ((1 - (1 + H)) * v) =
      (-1) ^ k * (v ^ k * rexp (-H * v) * R v : ℝ) := by
    push_cast
    ring_nf
  simp only [h_real] at h_int h_deriv
  rw [IntegrableOn, integrable_const_mul_iff (by simp)] at h_int
  -- The difference is the mean of `R - c`.
  have h_split : ∫ v in Ioi (0 : ℝ), v ^ k * rexp (-H * v) * (R v - c) =
      (∫ v in Ioi (0 : ℝ), v ^ k * rexp (-H * v) * R v) - k ! / H ^ (k + 1) * c := by
    simp only [mul_sub]
    rw [integral_sub (mod_cast h_int.re) (moment_int.mul_const c), integral_mul_const, moment]
  have h_mean : (-H) ^ k * H / k ! * iteratedDeriv k Φ (1 + H) - c =
      (H ^ (k + 1) / k ! * ∫ v in Ioi (0 : ℝ), v ^ k * rexp (-H * v) * (R v - c) : ℝ) := by
    have h_pow : ((-H) ^ k * (-1) ^ k : ℂ) = H ^ k := by simp [← mul_pow]
    have h_sign (z : ℂ) : (-H) ^ k * H / k ! * ((-1) ^ k * z) = H ^ (k + 1) / k ! * z := by
      linear_combination (H / k ! * z) * h_pow
    have h_mass : H ^ (k + 1) / k ! * (k ! / H ^ (k + 1) * c) = c := by field
    rw [h_deriv, integral_const_mul, integral_complex_ofReal, h_sign, h_split, mul_sub, h_mass]
    norm_num
  rw [h_mean, norm_real, norm_mul, Real.norm_of_nonneg (by positivity)]
  calc H ^ (k + 1) / k ! * ‖∫ v in Ioi (0 : ℝ), v ^ k * rexp (-H * v) * (R v - c)‖
      ≤ H ^ (k + 1) / k ! *
        ∫ v in Ioi (0 : ℝ), v ^ k * rexp (-H * v) * (a + b * (v - (k + 1) / H) ^ 2) := by
        gcongr
        refine norm_integral_le_of_norm_le int_major
          (ae_restrict_of_forall_mem measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_)
        grw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, h_near v hv]
    _ = a + b * ((k + 1) / H ^ 2) := by
        rw [major_integral]
        field

/-- **Sharp L¹-circle Cauchy estimate** for the derivatives of the slope `(F s - F 1) / (s - 1)`,
written `dslope F 1`, at `1 + H`: if `F` is holomorphic and at most `M` in norm on the disc of
radius `H + η` about `1 + H` (`0 < H`, `0 < η`), then integrating `‖s - 1‖⁻¹` around the circle
gives `‖(dslope F 1)⁽ᵏ⁾(1 + H)‖ ≤ k! * (M / H * (1 + log (max 1 (2 H / η)))) / (H + η) ^ k`
(replacing the crude supremum factor `2 M / η` by the logarithmic L¹ average). -/
lemma norm_iteratedDeriv_dslope_le {H η M : ℝ} (hH : 0 < H) (hη : 0 < η)
    (hF : ∀ s ∈ closedBall (1 + H : ℂ) (H + η), DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ M) (k : ℕ) :
    ‖iteratedDeriv k (dslope F 1) (1 + H)‖ ≤
      k ! * (M / H * (1 + Real.log (max 1 (2 * H / η)))) / (H + η) ^ k := by
  set c : ℂ := 1 + H
  set R : ℝ := H + η
  have hR : 0 < R := by positivity
  have hM : 0 ≤ M := (norm_nonneg _).trans (hF c (mem_closedBall_self hR.le)).2
  have h_one : (1 : ℂ) ∈ ball c R := by
    simp [c, R, dist_eq_norm, abs_of_pos hH, hη]
  have h_nhds : closedBall c R ∈ 𝓝 1 :=
    mem_of_superset (isOpen_ball.mem_nhds h_one) ball_subset_closedBall
  have h_diff : DifferentiableOn ℂ (dslope F 1) (closedBall c R) :=
    (differentiableOn_dslope h_nhds).2 fun s hs ↦ (hF s hs).left.differentiableWithinAt
  -- Express `iteratedDeriv k (dslope F 1) c` via Cauchy's integral formula on `C(c, R)`.
  let R' : NNReal := ⟨R, hR.le⟩
  have hps : HasFPowerSeriesOnBall (dslope F 1) (cauchyPowerSeries (dslope F 1) c R') c R' :=
    (h_diff.diffContOnCl_ball le_rfl).hasFPowerSeriesOnBall hR
  have h_deriv_eq : iteratedDeriv k (dslope F 1) c =
      (k ! : ℂ) * ((2 * π * I : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * π),
          deriv (circleMap c R) θ * ((circleMap c R θ - c)⁻¹ ^ (k + 1) * dslope F 1 (circleMap c R θ))) := by
    have h1 : iteratedDeriv k (dslope F 1) c =
        (k ! : ℂ) * cauchyPowerSeries (dslope F 1) c R' k (fun _ ↦ 1) := by
      simpa [iteratedDeriv, nsmul_eq_mul] using (hps.factorial_smul 1 k).symm
    rw [h1, cauchyPowerSeries_apply]
    simp only [R', smul_eq_mul, circleIntegral]
    congr 2
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    change deriv (circleMap c R) θ * ((1 / (circleMap c R θ - c)) ^ k *
      ((circleMap c R θ - c)⁻¹ * dslope F 1 (circleMap c R θ))) = _
    simp only [one_div, pow_succ']
    ring
  -- Pointwise lower bound `‖circleMap c R θ - 1‖ ≥ max η (2 * H / π * |θ - π|)` on `[0, 2π]`.
  have h_dist_ge (θ : ℝ) (hθ : θ ∈ Set.Icc 0 (2 * π)) :
      max η (2 * H / π * |θ - π|) ≤ ‖circleMap c R θ - 1‖ := by
    have h_sub : circleMap c R θ - 1 = (H : ℂ) + (R : ℂ) * cexp (θ * I) := by
      simp [c, circleMap]; ring
    refine max_le ?_ ?_
    · have h1 : dist (1 : ℂ) c = H := by simp [c, dist_eq_norm, abs_of_pos hH]
      have h2 : dist (circleMap c R θ) c = R := by
        simp [dist_eq_norm, circleMap_sub_center, abs_of_pos hR]
      linarith [dist_triangle (circleMap c R θ) 1 c, dist_eq_norm (circleMap c R θ) 1]
    · have h_half_nonneg : 0 ≤ |θ - π| / 2 := by positivity
      have h_half_le : |θ - π| / 2 ≤ π / 2 := by
        have h_abs : |θ - π| ≤ π := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        linarith
      have h_jordan : |θ - π| / π ≤ Real.sin (|θ - π| / 2) := by
        have h := Real.mul_le_sin h_half_nonneg h_half_le
        calc |θ - π| / π = 2 / π * (|θ - π| / 2) := by field_simp [Real.pi_pos.ne']
          _ ≤ Real.sin (|θ - π| / 2) := h
      have h_cos : 1 + Real.cos θ = 2 * Real.sin (|θ - π| / 2) ^ 2 := by
        have h1 : Real.cos (θ - π) = -Real.cos θ := Real.cos_sub_pi θ
        have h2 : Real.cos (θ - π) = 1 - 2 * Real.sin ((θ - π) / 2) ^ 2 := by
          have := Real.cos_two_mul' ((θ - π) / 2)
          have h_sq := Real.sin_sq_add_cos_sq ((θ - π) / 2)
          rw [show 2 * ((θ - π) / 2) = θ - π by ring] at this
          linarith
        have h3 : Real.sin (|θ - π| / 2) ^ 2 = Real.sin ((θ - π) / 2) ^ 2 := by
          rcases le_total 0 (θ - π) with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_nonpos h, neg_div, Real.sin_neg, neg_sq]
        linarith
      have h_norm_sq : ‖circleMap c R θ - 1‖ ^ 2 = η ^ 2 + 4 * H * R * Real.sin (|θ - π| / 2) ^ 2 := by
        rw [h_sub, Complex.sq_norm, Complex.normSq_apply]
        have h_re : ((H : ℂ) + (R : ℂ) * cexp (θ * I)).re = H + R * Real.cos θ := by
          simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have h_im : ((H : ℂ) + (R : ℂ) * cexp (θ * I)).im = R * Real.sin θ := by
          simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        rw [h_re, h_im]
        have h_sc := Real.sin_sq_add_cos_sq θ
        have hR_eq : R = H + η := rfl
        linear_combination R ^ 2 * h_sc + 2 * H * R * h_cos + (R - H + η) * hR_eq
      have h_sq_le : (2 * H / π * |θ - π|) ^ 2 ≤ ‖circleMap c R θ - 1‖ ^ 2 := by
        have h_sin_sq : (|θ - π| / π) ^ 2 ≤ Real.sin (|θ - π| / 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h_jordan 2
        have hHR : H ≤ R := by dsimp only [R]; linarith
        calc (2 * H / π * |θ - π|) ^ 2 = 4 * H * H * (|θ - π| / π) ^ 2 := by ring
          _ ≤ 4 * H * R * Real.sin (|θ - π| / 2) ^ 2 := by gcongr
          _ ≤ η ^ 2 + 4 * H * R * Real.sin (|θ - π| / 2) ^ 2 := by linarith [sq_nonneg η]
          _ = ‖circleMap c R θ - 1‖ ^ 2 := h_norm_sq.symm
      exact le_of_sq_le_sq h_sq_le (norm_nonneg _)
  -- Bound the L¹ integral of `1 / max η (2 * H / π * |θ - π|)` on `[0, 2π]`.
  let ψ (θ : ℝ) : ℝ := (max η (2 * H / π * |θ - π|))⁻¹
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 (2 * π)) :=
    (continuousOn_const.sup (continuousOn_const.mul (continuousOn_id.sub continuousOn_const).abs)).inv₀
      fun θ _ ↦ (lt_of_lt_of_le hη (le_max_left _ _)).ne'
  have h_half_int : ∫ t in (0 : ℝ)..π, (max η (2 * H / π * t))⁻¹ ≤
      π / (2 * H) * (1 + Real.log (max 1 (2 * H / η))) := by
    set a : ℝ := min π (π * η / (2 * H))
    have ha_pos : 0 < a := lt_min Real.pi_pos (by positivity)
    have ha_le_pi : a ≤ π := min_le_left _ _
    have h_cont_f : ContinuousOn (fun t : ℝ ↦ (max η (2 * H / π * t))⁻¹) (Set.Icc 0 π) :=
      (continuousOn_const.sup (continuousOn_const.mul continuousOn_id)).inv₀
        fun t _ ↦ (lt_of_lt_of_le hη (le_max_left _ _)).ne'
    have h_int1 : IntervalIntegrable (fun t : ℝ ↦ (max η (2 * H / π * t))⁻¹) volume 0 a :=
      (h_cont_f.mono (Set.Icc_subset_Icc_right ha_le_pi)).intervalIntegrable_of_Icc ha_pos.le
    have h_int2 : IntervalIntegrable (fun t : ℝ ↦ (max η (2 * H / π * t))⁻¹) volume a π :=
      (h_cont_f.mono (Set.Icc_subset_Icc_left ha_pos.le)).intervalIntegrable_of_Icc ha_le_pi
    have h_part1 : ∫ t in (0 : ℝ)..a, (max η (2 * H / π * t))⁻¹ ≤ π / (2 * H) := by
      calc ∫ t in (0 : ℝ)..a, (max η (2 * H / π * t))⁻¹
          ≤ ∫ _ in (0 : ℝ)..a, η⁻¹ :=
            intervalIntegral.integral_mono_on ha_pos.le h_int1 intervalIntegrable_const fun t _ ↦
              inv_anti₀ hη (le_max_left _ _)
        _ = a / η := by simp [div_eq_mul_inv]
        _ ≤ (π * η / (2 * H)) / η := div_le_div_of_nonneg_right (min_le_right _ _) hη.le
        _ = π / (2 * H) := by field_simp [hη.ne', hH.ne']
    have h_part2 : ∫ t in a..π, (max η (2 * H / π * t))⁻¹ ≤
        π / (2 * H) * Real.log (max 1 (2 * H / η)) := by
      have h_int_inv : IntervalIntegrable (fun t : ℝ ↦ π / (2 * H) * t⁻¹) volume a π :=
        (ContinuousOn.intervalIntegrable_of_Icc ha_le_pi
          (by fun_prop (disch := intro t ht; exact (ha_pos.trans_le ht.1).ne')))
      have h_ratio : π / a = max 1 (2 * H / η) := by
        dsimp only [a]
        rcases le_total π (π * η / (2 * H)) with h | h
        · rw [min_eq_left h, div_self Real.pi_pos.ne']
          have h1 : 2 * H / η ≤ 1 := by
            rw [div_le_one hη]
            have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * H)).1 h
            nlinarith [Real.pi_pos]
          exact (max_eq_left h1).symm
        · rw [min_eq_right h]
          have h1 : 1 ≤ 2 * H / η := by
            rw [one_le_div hη]
            have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * H)).1 h
            nlinarith [Real.pi_pos]
          rw [max_eq_right h1]
          field_simp [Real.pi_pos.ne', hη.ne', hH.ne']
      calc ∫ t in a..π, (max η (2 * H / π * t))⁻¹
          ≤ ∫ t in a..π, π / (2 * H) * t⁻¹ := by
            refine intervalIntegral.integral_mono_on ha_le_pi h_int2 h_int_inv fun t ht ↦ ?_
            have ht_pos : 0 < t := ha_pos.trans_le ht.1
            calc (max η (2 * H / π * t))⁻¹ ≤ (2 * H / π * t)⁻¹ :=
                  inv_anti₀ (by positivity) (le_max_right _ _)
              _ = π / (2 * H) * t⁻¹ := by field_simp [Real.pi_pos.ne', hH.ne', ht_pos.ne']
        _ = π / (2 * H) * ∫ t in a..π, t⁻¹ := intervalIntegral.integral_const_mul _ _
        _ = π / (2 * H) * Real.log (π / a) := by
            rw [integral_inv_of_pos ha_pos Real.pi_pos]
        _ = π / (2 * H) * Real.log (max 1 (2 * H / η)) := by rw [h_ratio]
    rw [← intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2]
    linarith
  have h_full_int : ∫ θ in (0 : ℝ)..(2 * π), ψ θ ≤
      π / H * (1 + Real.log (max 1 (2 * H / η))) := by
    have h_int_lo : IntervalIntegrable ψ volume 0 π :=
      (hψ_cont.mono (Set.Icc_subset_Icc_right (by linarith [Real.pi_pos]))).intervalIntegrable_of_Icc
        Real.pi_pos.le
    have h_int_hi : IntervalIntegrable ψ volume π (2 * π) :=
      (hψ_cont.mono (Set.Icc_subset_Icc_left Real.pi_pos.le)).intervalIntegrable_of_Icc
        (by linarith [Real.pi_pos])
    have h_lo_eq : ∫ θ in (0 : ℝ)..π, ψ θ = ∫ t in (0 : ℝ)..π, (max η (2 * H / π * t))⁻¹ := by
      have h1 : ∫ θ in (0 : ℝ)..π, ψ θ =
          ∫ θ in (0 : ℝ)..π, (max η (2 * H / π * (π - θ)))⁻¹ :=
        intervalIntegral.integral_congr fun θ hθ ↦ by
          rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
          simp [ψ, abs_of_nonpos (sub_nonpos.2 hθ.2)]
      rw [h1, intervalIntegral.integral_comp_sub_left (fun t ↦ (max η (2 * H / π * t))⁻¹) π]
      simp
    have h_hi_eq : ∫ θ in π..(2 * π), ψ θ = ∫ t in (0 : ℝ)..π, (max η (2 * H / π * t))⁻¹ := by
      have h1 : ∫ θ in π..(2 * π), ψ θ =
          ∫ θ in π..(2 * π), (max η (2 * H / π * (θ - π)))⁻¹ :=
        intervalIntegral.integral_congr fun θ hθ ↦ by
          rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
          simp [ψ, abs_of_nonneg (sub_nonneg.2 hθ.1)]
      rw [h1, intervalIntegral.integral_comp_sub_right (fun t ↦ (max η (2 * H / π * t))⁻¹) π]
      simp [two_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals h_int_lo h_int_hi, h_lo_eq, h_hi_eq]
    calc (∫ t in (0 : ℝ)..π, (max η (2 * H / π * t))⁻¹) +
            ∫ t in (0 : ℝ)..π, (max η (2 * H / π * t))⁻¹
        ≤ 2 * (π / (2 * H) * (1 + Real.log (max 1 (2 * H / η)))) := by linarith
      _ = π / H * (1 + Real.log (max 1 (2 * H / η))) := by ring
  -- Apply the triangle inequality to Cauchy's integral on `[0, 2π]`.
  have h_integrand_le (θ : ℝ) (hθ : θ ∈ Set.Ioc (0 : ℝ) (2 * π)) :
      ‖deriv (circleMap c R) θ * ((circleMap c R θ - c)⁻¹ ^ (k + 1) * dslope F 1 (circleMap c R θ))‖ ≤
        (2 * M / R ^ k) * ψ θ := by
    have hθ_icc : θ ∈ Set.Icc (0 : ℝ) (2 * π) := ⟨hθ.1.le, hθ.2⟩
    have h_mem : circleMap c R θ ∈ closedBall c R :=
      sphere_subset_closedBall (circleMap_mem_sphere c hR.le θ)
    have h_dist := h_dist_ge θ hθ_icc
    have h_max_pos : 0 < max η (2 * H / π * |θ - π|) := lt_of_lt_of_le hη (le_max_left _ _)
    have h_ne1 : circleMap c R θ ≠ 1 := sub_ne_zero.1 (norm_pos_iff.1 (h_max_pos.trans_le h_dist))
    have h_dslope_le : ‖dslope F 1 (circleMap c R θ)‖ ≤ 2 * M * ψ θ := by
      rw [dslope_of_ne _ h_ne1, slope_def_field, norm_div]
      have h_num : ‖F (circleMap c R θ) - F 1‖ ≤ 2 * M := by
        calc ‖F (circleMap c R θ) - F 1‖ ≤ ‖F (circleMap c R θ)‖ + ‖F 1‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hF _ h_mem).2 (hF 1 (ball_subset_closedBall h_one)).2
          _ = 2 * M := by ring
      calc ‖F (circleMap c R θ) - F 1‖ / ‖circleMap c R θ - 1‖
          ≤ (2 * M) / max η (2 * H / π * |θ - π|) :=
            div_le_div₀ (by positivity) h_num h_max_pos h_dist
        _ = 2 * M * ψ θ := by rw [div_eq_mul_inv]
    have h_deriv_norm : ‖deriv (circleMap c R) θ‖ = R := by
      simp [deriv_circleMap, abs_of_pos hR]
    have h_sub_norm : ‖circleMap c R θ - c‖ = R := by
      simp [circleMap_sub_center, abs_of_pos hR]
    rw [norm_mul, norm_mul, norm_pow, norm_inv, h_deriv_norm, h_sub_norm]
    calc R * (R⁻¹ ^ (k + 1) * ‖dslope F 1 (circleMap c R θ)‖)
        ≤ R * (R⁻¹ ^ (k + 1) * (2 * M * ψ θ)) := by gcongr
      _ = (2 * M / R ^ k) * ψ θ := by
          rw [inv_pow, pow_succ']
          field_simp [hR.ne']
  have h_int_rhs : IntervalIntegrable (fun θ : ℝ ↦ (2 * M / R ^ k) * ψ θ) volume 0 (2 * π) :=
    (hψ_cont.intervalIntegrable_of_Icc (by positivity)).const_mul _
  have h_int_norm :
      ‖∫ θ in (0 : ℝ)..(2 * π),
          deriv (circleMap c R) θ * ((circleMap c R θ - c)⁻¹ ^ (k + 1) * dslope F 1 (circleMap c R θ))‖ ≤
        (2 * M / R ^ k) * (π / H * (1 + Real.log (max 1 (2 * H / η)))) := by
    calc ‖∫ θ in (0 : ℝ)..(2 * π),
            deriv (circleMap c R) θ * ((circleMap c R θ - c)⁻¹ ^ (k + 1) * dslope F 1 (circleMap c R θ))‖
        ≤ ∫ θ in (0 : ℝ)..(2 * π), (2 * M / R ^ k) * ψ θ :=
          intervalIntegral.norm_integral_le_of_norm_le (by positivity)
            (Filter.Eventually.of_forall h_integrand_le) h_int_rhs
      _ = (2 * M / R ^ k) * ∫ θ in (0 : ℝ)..(2 * π), ψ θ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (2 * M / R ^ k) * (π / H * (1 + Real.log (max 1 (2 * H / η)))) :=
          mul_le_mul_of_nonneg_left h_full_int (by positivity)
  rw [h_deriv_eq, norm_mul, norm_mul, Complex.norm_natCast, norm_inv, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc (k ! : ℝ) * ((2 * π)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * π),
          deriv (circleMap c R) θ * ((circleMap c R θ - c)⁻¹ ^ (k + 1) * dslope F 1 (circleMap c R θ))‖)
      ≤ (k ! : ℝ) * ((2 * π)⁻¹ * ((2 * M / R ^ k) * (π / H * (1 + Real.log (max 1 (2 * H / η)))))) := by
        gcongr
    _ = k ! * (M / H * (1 + Real.log (max 1 (2 * H / η)))) / R ^ k := by
        field_simp [Real.pi_pos.ne', hH.ne', hR.ne']

/-- The normalised Taylor coefficient `(-H) ^ k H / k! · g⁽ᵏ⁾(1 + H)` of the slope `g = dslope F 1`,
that is `(F s - F 1) / (s - 1)`, is at most
`M * (1 + log (max 1 (2 H / η))) * exp (-k * η / (H + η))` in norm if `F` is holomorphic and at
most `M` in norm on the disc about `1 + H` that reaches to `1 - η`, with `0 < H` and `0 < η`.
The `H` factor cancels identically against the L¹ Cauchy average `M / H * (1 + log (2 H / η))`. -/
lemma norm_taylorCoeff_dslope_le {H η M : ℝ} (hH : 0 < H) (hη : 0 < η)
    (hF : ∀ s ∈ closedBall (1 + H : ℂ) (H + η), DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ M) (k : ℕ) :
    ‖(-H) ^ k * H / k ! * iteratedDeriv k (dslope F 1) (1 + H)‖ ≤
      M * (1 + Real.log (max 1 (2 * H / η))) * rexp (-(k * (η / (H + η)))) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hF _ (mem_closedBall_self (by positivity))).right
  have h_log_nn : 0 ≤ Real.log (max 1 (2 * H / η)) := Real.log_nonneg (le_max_left _ _)
  have h_ratio : H / (H + η) ≤ rexp (-(η / (H + η))) :=
    calc H / (H + η) = 1 - η / (H + η) := by field
      _ ≤ rexp (-(η / (H + η))) := Real.one_sub_le_exp_neg _
  calc ‖(-H) ^ k * H / k ! * iteratedDeriv k (dslope F 1) (1 + H)‖
      = H ^ k * H / k ! * ‖iteratedDeriv k (dslope F 1) (1 + H)‖ := by simp [abs_of_pos hH]
    _ ≤ H ^ k * H / k ! * (k ! * (M / H * (1 + Real.log (max 1 (2 * H / η)))) / (H + η) ^ k) := by
        gcongr
        exact norm_iteratedDeriv_dslope_le hH hη hF k
    _ = M * (1 + Real.log (max 1 (2 * H / η))) * (H / (H + η)) ^ k := by
        rw [div_pow]
        field
    _ ≤ M * (1 + Real.log (max 1 (2 * H / η))) * rexp (-(η / (H + η))) ^ k := by gcongr
    _ = M * (1 + Real.log (max 1 (2 * H / η))) * rexp (-(k * (η / (H + η)))) := by
        rw [← Real.exp_nat_mul]
        ring_nf

/-- If `|R v - R u| ≤ L (v - u)` for all steps `0 ≤ u ≤ v ≤ u + 1`, then `R` is Lipschitz with
constant `L` on `[0, ∞)`. -/
lemma abs_sub_le_of_unit_steps
    (h_step_le : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ u + 1 → |R v - R u| ≤ L * (v - u)) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) : |R v - R u| ≤ L * |v - u| := by
  wlog huv : u ≤ v generalizing u v with h_ordered
  · simpa only [abs_sub_comm] using h_ordered hv hu (le_of_not_ge huv)
  -- Cut the interval from `u` to `v` into `n` steps of length `t ≤ 1`.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, v - u < n := exists_nat_gt (v - u)
  have hn_pos : (0 : ℝ) < n := (sub_nonneg.2 huv).trans_lt hn
  let t : ℝ := (v - u) / n
  have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.2 huv) hn_pos.le
  have ht_le_one : t ≤ 1 := (div_le_one hn_pos).2 hn.le
  have h_step (i : ℕ) : dist (R (u + i * t)) (R (u + (i + 1 : ℕ) * t)) ≤ L * t := by
    rw [dist_comm, Real.dist_eq, Nat.cast_succ, add_one_mul, ← add_assoc]
    simpa using
      h_step_le (u + i * t) (u + i * t + t) (by positivity) (by linarith) (by linarith)
  calc |R v - R u| = dist (R (u + (0 : ℕ) * t)) (R (u + n * t)) := by
        simp [t, mul_div_cancel₀ _ hn_pos.ne', Real.dist_eq, abs_sub_comm]
    _ ≤ ∑ _ ∈ Finset.range n, L * t :=
        dist_le_range_sum_of_dist_le (f := fun i : ℕ ↦ R (u + i * t)) n fun _ ↦ h_step _
    _ = L * |v - u| := by simp [abs_of_nonneg (sub_nonneg.2 huv), t, field]

/-- Let `R` be measurable and Lipschitz with constant `L` on `[0, ∞)`, with transform
`Φ s = ∫₀^∞ R(v) e^{(1 - s) v} dv` in `re s > 2`, and let `u, δ > 0` and `H = (k + 1) / u > 1`. The
number `(-H) ^ k H Φ⁽ᵏ⁾(1 + H) / k!` is within `L (δ + u² / ((k + 1) δ))` of `R(u)`, because the
Gamma density has mean `u` and variance `u² / (k + 1)`. -/
lemma norm_taylorCoeff_transform_sub_le_of_lipschitz (hR : Measurable R)
    (h_lip : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → |R y - R x| ≤ L * |y - x|)
    (Φ_eq : ∀ s : ℂ, 2 < s.re → Φ s = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v))
    {u δ H : ℝ} {k : ℕ} (hu : 0 < u) (hδ : 0 < δ) (H_eq : H = (k + 1) / u) (hH : 1 < H) :
    ‖(-H) ^ k * H / k ! * iteratedDeriv k Φ (1 + H) - R u‖ ≤ L * (δ + u ^ 2 / (k + 1) / δ) := by
  have hL : 0 ≤ L := by simpa using (abs_nonneg _).trans (h_lip 0 le_rfl 1 zero_le_one)
  have R_le (v : ℝ) (hv : 0 ≤ v) : |R v| ≤ (|R 0| + L) * rexp v := by
    have h_sub : |R v - R 0| ≤ L * v := by simpa [abs_of_nonneg hv] using h_lip 0 le_rfl v hv
    nlinarith [abs_sub_abs_le_abs_sub (R v) (R 0), Real.add_one_le_exp v, abs_nonneg (R 0)]
  have h_near (v : ℝ) (hv : 0 < v) : |R v - R u| ≤ L * δ + L / δ * (v - (k + 1) / H) ^ 2 := by
    have h_amgm : |v - u| ≤ δ + (v - u) ^ 2 / δ := by
      field_simp
      nlinarith [sq_nonneg (|v - u| - δ), abs_nonneg (v - u), sq_abs (v - u)]
    rw [H_eq, div_div_cancel₀ (by positivity)]
    calc |R v - R u| ≤ L * |v - u| := h_lip u hu.le v hv.le
      _ ≤ L * (δ + (v - u) ^ 2 / δ) := by gcongr
      _ = L * δ + L / δ * (v - u) ^ 2 := by ring
  refine (norm_taylorCoeff_transform_sub_le hR R_le Φ_eq hH k h_near).trans_eq ?_
  rw [H_eq]
  field

/-- **Sharp exponential-decay Tauberian theorem on a fixed half-plane.** Let `R` be measurable and
Lipschitz on `v ≥ 0` (it suffices to test steps of length at most `1`), with transform
`∫₀^∞ R(v) e^{(1 - s) v} dv = (F s - F 1) / (s - 1)` in `re s > 2`. Suppose `F` is holomorphic and
uniformly bounded (`‖F s‖ ≤ M`) on the fixed half-plane `re s ≥ 1 - η` (`η > 0`). Then for EVERY
`c < η`, `|R(u)| ≤ exp (-c * u)` for all large `u`. -/
theorem eventually_abs_le_exp_neg_of_transform (hR : Measurable R)
    (h_lip : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ u + 1 → |R v - R u| ≤ L * (v - u))
    (h_transform : ∀ s : ℂ, 2 < s.re →
      (F s - F 1) / (s - 1) = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v))
    {η M : ℝ} (hη : 0 < η)
    (hF : ∀ s : ℂ, 1 - η ≤ s.re → DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ M)
    {c : ℝ} (hc : c < η) :
    ∀ᶠ u : ℝ in atTop, |R u| ≤ rexp (-c * u) := by
  have hM : 0 ≤ M := (norm_nonneg (F 1)).trans (hF 1 (by simpa using hη.le)).2
  have hL : 0 ≤ L := by simpa using (abs_nonneg _).trans (h_lip 0 1 le_rfl zero_le_one (by simp))
  have Φ_eq (s : ℂ) (hs : 2 < s.re) :
      dslope F 1 s = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v) := by
    have hs_ne : s ≠ 1 := fun h ↦ by norm_num [h] at hs
    rw [← h_transform s hs, dslope_of_ne _ hs_ne, slope_def_field]
  let γ : ℝ := max (η / 2) ((c + η) / 2)
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hγ_lt : γ < η := max_lt (by linarith) (by linarith)
  have hc_lt_γ : c < γ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have h_gap : 0 < γ - c := by linarith
  let C_log : ℝ := 1 + |Real.log (4 / η)|
  have hC_log_nn : 0 ≤ C_log := by positivity
  have h_small_poly : ∀ᶠ u : ℝ in atTop,
      L * (u + 1) + M * rexp 1 * (C_log + 2 * γ * u) ≤ rexp ((γ - c) * u) := by
    let A : ℝ := L + L + M * rexp 1 * (C_log + 2 * γ)
    have h1 : (fun u : ℝ ↦ A * u) =o[atTop] fun u : ℝ ↦ rexp ((γ - c) * u) := by
      simpa only [pow_one] using (isLittleO_pow_exp_pos_mul_atTop 1 h_gap).const_mul_left A
    filter_upwards [eventually_ge_atTop (1 : ℝ), h1.eventuallyLE] with u hu1 hle
    have h_lin : L * (u + 1) + M * rexp 1 * (C_log + 2 * γ * u) ≤ A * u := by
      have hMeC : 0 ≤ M * rexp 1 * C_log := by positivity
      dsimp only [A]
      nlinarith only [hL, hMeC, hu1]
    exact h_lin.trans ((le_abs_self _).trans (hle.trans_eq (abs_of_pos (Real.exp_pos _))))
  let H_min : ℝ := max 1 (max (η / 2) (γ * η / (η - γ)))
  have h_exp_large : ∀ᶠ u : ℝ in atTop, H_min < rexp (2 * γ * u) := by
    have h_tend : Tendsto (fun u : ℝ ↦ rexp (2 * γ * u)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
    exact h_tend.eventually_gt_atTop H_min
  filter_upwards [eventually_ge_atTop (1 : ℝ), h_exp_large, h_small_poly]
    with u hu1 hexp hpoly
  have hu_pos : 0 < u := one_pos.trans_le hu1
  let k : ℕ := ⌊u * rexp (2 * γ * u)⌋₊
  have hk_ge : u * rexp (2 * γ * u) ≤ k + 1 := (Nat.lt_floor_add_one _).le
  have hk_le : (k : ℝ) ≤ u * rexp (2 * γ * u) := Nat.floor_le (by positivity)
  have h_one_le_exp : 1 ≤ rexp (2 * γ * u) := ((le_max_left _ _).trans_lt hexp).le
  have h_u_exp_ge : 1 ≤ u * rexp (2 * γ * u) := one_le_mul_of_one_le_of_one_le hu1 h_one_le_exp
  have hk1_le : (k : ℝ) + 1 ≤ 2 * (u * rexp (2 * γ * u)) := by linarith
  let H : ℝ := (k + 1) / u
  have hH_ge : rexp (2 * γ * u) ≤ H := (le_div_iff₀ hu_pos).2 (by linarith)
  have hH_le : H ≤ 2 * rexp (2 * γ * u) := (div_le_iff₀ hu_pos).2 (by linarith)
  have hH_gt : 1 < H := ((le_max_left _ _).trans_lt hexp).trans_le hH_ge
  have hH_pos : 0 < H := one_pos.trans hH_gt
  have hη_half_le : η / 2 ≤ H := (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hexp).le.trans hH_ge
  have hH_ratio : γ / H ≤ η / (H + η) := by
    have h1 : γ * η / (η - γ) ≤ H :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hexp).le.trans hH_ge
    have h2 : γ * η ≤ H * (η - γ) := (div_le_iff₀ (by linarith)).1 h1
    rw [div_le_div_iff₀ hH_pos (by positivity)]
    linarith
  let coeff : ℂ := (-H) ^ k * H / k ! * iteratedDeriv k (dslope F 1) (1 + H)
  let δ : ℝ := u * rexp (-(γ * u))
  have hδ_pos : 0 < δ := by positivity
  have h_close : ‖coeff - R u‖ ≤ L * (u + 1) * rexp (-(γ * u)) := by
    calc ‖coeff - R u‖ ≤ L * (δ + u ^ 2 / (k + 1) / δ) :=
          norm_taylorCoeff_transform_sub_le_of_lipschitz hR
            (fun x hx y hy ↦ abs_sub_le_of_unit_steps h_lip hx hy) Φ_eq hu_pos hδ_pos rfl hH_gt
      _ ≤ L * (u * rexp (-(γ * u)) +
            u ^ 2 / (u * rexp (2 * γ * u)) / (u * rexp (-(γ * u)))) := by
          gcongr
      _ = L * (u + 1) * rexp (-(γ * u)) := by
          have h_term : u ^ 2 / (u * rexp (2 * γ * u)) / (u * rexp (-(γ * u))) =
              rexp (-(γ * u)) := by
            rw [div_div, show u * rexp (2 * γ * u) * (u * rexp (-(γ * u))) =
              u ^ 2 * rexp (γ * u) by
              rw [show u * rexp (2 * γ * u) * (u * rexp (-(γ * u))) =
                u ^ 2 * (rexp (2 * γ * u) * rexp (-(γ * u))) by ring, ← Real.exp_add]
              congr 2; ring]
            rw [div_mul_eq_div_div, div_self (pow_ne_zero 2 hu_pos.ne'), one_div, Real.exp_neg]
          rw [h_term]; ring
  have h_disc (s : ℂ) (hs : s ∈ closedBall (1 + H : ℂ) (H + η)) :
      DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ M := by
    refine hF s ?_
    rw [mem_closedBall_iff_norm] at hs
    have h_re : |s.re - (1 + H)| ≤ H + η := by simpa using (abs_re_le_norm _).trans hs
    linarith [abs_le.1 h_re]
  have h_small : ‖coeff‖ ≤ M * rexp 1 * (C_log + 2 * γ * u) * rexp (-(γ * u)) := by
    have h_gain : γ * u - 1 ≤ (k : ℝ) * (η / (H + η)) := by
      have h1 : γ * u ≤ (k + 1 : ℝ) * (η / (H + η)) := by
        calc γ * u = (k + 1 : ℝ) * (γ / H) := by
              dsimp only [H]
              field_simp [hu_pos.ne', hH_pos.ne']
          _ ≤ (k + 1 : ℝ) * (η / (H + η)) := by gcongr
      have h2 : η / (H + η) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      linarith
    have h_log_max : 1 + Real.log (max 1 (2 * H / η)) ≤ C_log + 2 * γ * u := by
      have h1 : 1 ≤ 2 * H / η := (one_le_div hη).2 (by linarith)
      rw [max_eq_right h1]
      have h2 : 2 * H / η ≤ (4 / η) * rexp (2 * γ * u) := by
        calc 2 * H / η ≤ 2 * (2 * rexp (2 * γ * u)) / η := by gcongr
          _ = (4 / η) * rexp (2 * γ * u) := by ring
      have h3 : Real.log (2 * H / η) ≤ Real.log (4 / η) + 2 * γ * u := by
        calc Real.log (2 * H / η) ≤ Real.log ((4 / η) * rexp (2 * γ * u)) :=
              Real.log_le_log (by positivity) h2
          _ = Real.log (4 / η) + 2 * γ * u := by
              rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      dsimp only [C_log]
      linarith [le_abs_self (Real.log (4 / η))]
    calc ‖coeff‖ ≤ M * (1 + Real.log (max 1 (2 * H / η))) * rexp (-((k : ℝ) * (η / (H + η)))) :=
          norm_taylorCoeff_dslope_le hH_pos hη h_disc k
      _ ≤ M * (C_log + 2 * γ * u) * rexp (-(γ * u - 1)) := by gcongr
      _ = M * rexp 1 * (C_log + 2 * γ * u) * rexp (-(γ * u)) := by
          rw [neg_sub, sub_eq_add_neg, Real.exp_add]
          ring
  calc |R u| = ‖coeff - (coeff - R u)‖ := by simp
    _ ≤ ‖coeff‖ + ‖coeff - R u‖ := norm_sub_le _ _
    _ ≤ M * rexp 1 * (C_log + 2 * γ * u) * rexp (-(γ * u)) + L * (u + 1) * rexp (-(γ * u)) :=
        add_le_add h_small h_close
    _ = (L * (u + 1) + M * rexp 1 * (C_log + 2 * γ * u)) * rexp (-(γ * u)) := by ring
    _ ≤ rexp ((γ - c) * u) * rexp (-(γ * u)) := by gcongr
    _ = rexp (-c * u) := by rw [← Real.exp_add]; congr 1; ring

end New
