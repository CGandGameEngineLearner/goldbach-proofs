import Conjectures.EdgePublic.GeoSmoothSlowFieldLocalEnergyDecay.BetaAndGreen
import Conjectures.EdgePublic.GeoSmoothSlowFieldLocalEnergyDecay.PolyApprox

noncomputable section
namespace GeoSlowDecay

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical

/-! ### Smoothness and phase helpers for `exists_smooth_circle_phase` -/

lemma contDiff_smTop_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) f) :
    ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (deriv f) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) f := hf
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
    rw [contDiff_infty] at h1 ⊢
    intro n; exact (contDiff_succ_iff_deriv.mp (h1 (n + 1))).2.2
  exact h2

lemma contDiff_smTop_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hfg : ∀ θ : ℝ, HasDerivAt f (g θ) θ)
    (hg : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) g) :
    ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) f := by
  have hg1 : ContDiff ℝ (⊤ : ℕ∞) g := hg
  have hf1 : ContDiff ℝ (⊤ : ℕ∞) f := by
    rw [contDiff_infty] at hg1 ⊢
    intro n
    have hd_eq : deriv f = g := funext fun t => (hfg t).deriv
    have hsucc : ContDiff ℝ (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) f :=
      (contDiff_succ_iff_deriv (n := (n : ℕ∞))).mpr ⟨fun t => (hfg t).differentiableAt, fun h => by simp at h, by rw [hd_eq]; exact hg1 n⟩
    exact hsucc.of_le (by exact_mod_cast Nat.le_succ n)
  exact hf1

lemma deriv_comp_add_const_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Differentiable ℝ f) (c θ : ℝ) :
    deriv (fun t : ℝ => f (t + c)) θ = deriv f (θ + c) := by
  have h : HasDerivAt (fun t : ℝ => f (t + c)) ((1 : ℝ) • deriv f (θ + c)) θ :=
    (hf (θ + c)).hasDerivAt.scomp θ ((hasDerivAt_id θ).add_const c)
  exact (by simpa only [one_smul] using h : HasDerivAt (fun t : ℝ => f (t + c)) (deriv f (θ + c)) θ).deriv

lemma deriv_periodic_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Differentiable ℝ f) {p : ℝ} (hper : Function.Periodic f p) :
    Function.Periodic (deriv f) p := fun θ => by
  have h := deriv_comp_add_const_eq hf p θ
  rw [show (fun t : ℝ => f (t + p)) = f from funext hper] at h
  exact h.symm

/-- A smooth `2π`-periodic curve `u : ℝ → ℂ` with `∀ θ, 1/2 ≤ ‖u θ‖` admits
    a `C^∞` phase `φ : ℝ → ℝ` with `φ(θ + 2π) = φ(θ) + 2π m` (`m : ℤ`) such that
    `e^{-i φ(θ)} u(θ) = ‖u(θ)‖` everywhere! -/
lemma unit_circle_phase_lift {u : ℝ → ℂ} (hu : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) u)
    (hper : Function.Periodic u (2 * Real.pi)) (hlow : ∀ θ : ℝ, 1 / 2 ≤ ‖u θ‖) :
    ∃ (φ : ℝ → ℝ) (m : ℤ),
      ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) φ ∧
      (∀ θ : ℝ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi * (m : ℝ)) ∧
      (∀ θ : ℝ, Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ = (‖u θ‖ : ℂ)) ∧
      (∀ θ : ℝ, deriv φ θ = (starRingEnd ℂ (u θ) * deriv u θ).im / ‖u θ‖ ^ 2) := by
  have hpos : ∀ θ : ℝ, 0 < ‖u θ‖ := fun θ => lt_of_lt_of_le (by norm_num) (hlow θ)
  have hu_re : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun θ => (u θ).re) :=
    (Complex.reCLM.contDiff.of_le le_top).comp hu
  have hu_im : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun θ => (u θ).im) :=
    (Complex.imCLM.contDiff.of_le le_top).comp hu
  have hns_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun θ => (u θ).re ^ 2 + (u θ).im ^ 2) :=
    (hu_re.pow 2).add (hu_im.pow 2)
  have hns_eq : ∀ θ, (u θ).re ^ 2 + (u θ).im ^ 2 = ‖u θ‖ ^ 2 := fun θ => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hdu_cd := contDiff_smTop_deriv hu
  have hdφ_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ))
      (fun θ => (starRingEnd ℂ (u θ) * deriv u θ).im / ((u θ).re ^ 2 + (u θ).im ^ 2)) :=
    ((Complex.imCLM.contDiff.of_le le_top).comp
      (((Complex.conjCLE.toContinuousLinearMap.contDiff.of_le le_top).comp hu).mul hdu_cd)).div
      hns_cd fun θ => by rw [hns_eq]; positivity [hpos θ]
  let φ' : ℝ → ℝ := fun θ => (starRingEnd ℂ (u θ) * deriv u θ).im / ‖u θ‖ ^ 2
  have hφ'_eq : φ' = fun θ => (starRingEnd ℂ (u θ) * deriv u θ).im / ((u θ).re ^ 2 + (u θ).im ^ 2) :=
    funext fun θ => by dsimp [φ']; rw [hns_eq]
  have hφ'_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) φ' := hφ'_eq ▸ hdφ_cd
  have hφ'_per : Function.Periodic φ' (2 * Real.pi) := fun θ => by
    dsimp [φ']; rw [hper θ, deriv_periodic_of_periodic (hu.differentiable smTop_ne_zero) hper θ]
  let α₀ : ℝ := Complex.arg (u 0)
  let φ : ℝ → ℝ := fun θ => α₀ + ∫ t in (0 : ℝ)..θ, φ' t
  have hφ_hd : ∀ θ : ℝ, HasDerivAt φ (φ' θ) θ := fun θ =>
    (intervalIntegral.integral_hasDerivAt_right
      (hφ'_cd.continuous.intervalIntegrable 0 θ)
      (hφ'_cd.continuous.stronglyMeasurableAtFilter volume (nhds θ))
      hφ'_cd.continuous.continuousAt).const_add α₀
  have hφ_cd := contDiff_smTop_of_hasDerivAt hφ_hd hφ'_cd
  let w : ℝ → ℂ := fun θ => Complex.exp (-Complex.I * (φ θ : ℂ)) * (u θ / (‖u θ‖ : ℂ))
  have hw_hd : ∀ θ : ℝ, HasDerivAt w 0 θ := fun θ => by
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (φ t : ℂ)))
        (Complex.exp (-Complex.I * (φ θ : ℂ)) * (-Complex.I * (φ' θ : ℂ))) θ :=
      ((hφ_hd θ).ofReal_comp.const_mul (-Complex.I)).cexp
    have hu_d : HasDerivAt u (deriv u θ) θ := (hu.differentiable smTop_ne_zero θ).hasDerivAt
    have hn_d : HasDerivAt (fun t : ℝ => (‖u t‖ : ℂ))
        (((starRingEnd ℂ (u θ) * deriv u θ).re / ‖u θ‖ : ℝ) : ℂ) θ := by
      have heq : (fun t : ℝ => ‖u t‖) = fun t => Real.sqrt ((u t).re ^ 2 + (u t).im ^ 2) :=
        funext fun t => by rw [hns_eq, Real.sqrt_sq (norm_nonneg _)]
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hu_d
      have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hu_d
      have hsr := ((hre.pow 2).add (him.pow 2)).sqrt (show (u θ).re ^ 2 + (u θ).im ^ 2 ≠ 0 by rw [hns_eq]; positivity [hpos θ])
      refine ((heq ▸ hsr).congr_deriv ?_).ofReal_comp
      change (↑(2 : ℕ) * (u θ).re ^ (2 - 1) * (deriv u θ).re + ↑(2 : ℕ) * (u θ).im ^ (2 - 1) * (deriv u θ).im) /
        (2 * Real.sqrt ((u θ).re ^ 2 + (u θ).im ^ 2)) = _
      rw [hns_eq, Real.sqrt_sq (hpos θ).le]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      field_simp [(hpos θ).ne']; ring
    have hq_d := hu_d.div hn_d (Complex.ofReal_ne_zero.mpr (hpos θ).ne')
    refine (h1.mul hq_d).congr_deriv ?_
    have hne : (‖u θ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos θ).ne'
    have hsq : starRingEnd ℂ (u θ) * u θ = (‖u θ‖ : ℂ) ^ 2 := by rw [mul_comm, Complex.mul_conj']
    have hdu_decomp : (deriv u θ * (‖u θ‖ : ℂ) - u θ * (((starRingEnd ℂ (u θ) * deriv u θ).re / ‖u θ‖ : ℝ) : ℂ)) / (‖u θ‖ : ℂ) ^ 2 =
        Complex.I * (φ' θ : ℂ) * (u θ / (‖u θ‖ : ℂ)) := by
      have halg : ∀ (uz du : ℂ) (nr : ℝ), nr ≠ 0 → starRingEnd ℂ uz * uz = (nr : ℂ) ^ 2 →
          (du * (nr : ℂ) - uz * (((starRingEnd ℂ uz * du).re / nr : ℝ) : ℂ)) / (nr : ℂ) ^ 2 =
          Complex.I * (((starRingEnd ℂ uz * du).im / nr ^ 2 : ℝ) : ℂ) * (uz / (nr : ℂ)) := by
        intro uz du nr hnr hsq0
        have hnc : (nr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnr
        have hdu_eq : du = uz * (starRingEnd ℂ uz * du) / (nr : ℂ) ^ 2 := by
          rw [show uz * (starRingEnd ℂ uz * du) = (starRingEnd ℂ uz * uz) * du by ring, hsq0,
            mul_div_cancel_left₀ _ (pow_ne_zero 2 hnc)]
        have hre_im : starRingEnd ℂ uz * du =
            ((starRingEnd ℂ uz * du).re : ℂ) + Complex.I * ((starRingEnd ℂ uz * du).im : ℂ) := by
          apply Complex.ext <;> simp
        calc (du * (nr : ℂ) - uz * (((starRingEnd ℂ uz * du).re / nr : ℝ) : ℂ)) / (nr : ℂ) ^ 2
            = (uz * (starRingEnd ℂ uz * du) / (nr : ℂ) ^ 2 * (nr : ℂ) -
                uz * (((starRingEnd ℂ uz * du).re / nr : ℝ) : ℂ)) / (nr : ℂ) ^ 2 := by rw [← hdu_eq]
          _ = (uz * (((starRingEnd ℂ uz * du).re : ℂ) + Complex.I * ((starRingEnd ℂ uz * du).im : ℂ)) / (nr : ℂ) ^ 2 * (nr : ℂ) -
                uz * (((starRingEnd ℂ uz * du).re / nr : ℝ) : ℂ)) / (nr : ℂ) ^ 2 := by rw [← hre_im]
          _ = Complex.I * (((starRingEnd ℂ uz * du).im / nr ^ 2 : ℝ) : ℂ) * (uz / (nr : ℂ)) := by
              push_cast; field_simp [hnc]; ring
      exact halg (u θ) (deriv u θ) ‖u θ‖ (hpos θ).ne' hsq
    rw [hdu_decomp]; change Complex.exp (-Complex.I * (φ θ : ℂ)) * (-Complex.I * (φ' θ : ℂ)) * (u θ / (‖u θ‖ : ℂ)) +
      Complex.exp (-Complex.I * (φ θ : ℂ)) * (Complex.I * (φ' θ : ℂ) * (u θ / (‖u θ‖ : ℂ))) = 0; ring
  have hw_const : ∀ θ : ℝ, w θ = w 0 := fun θ =>
    is_const_of_deriv_eq_zero (fun t => (hw_hd t).differentiableAt) (fun t => (hw_hd t).deriv) θ 0
  have hw0 : w 0 = 1 := by
    dsimp [w, φ]; rw [intervalIntegral.integral_same, add_zero]
    have hpolar : (‖u 0‖ : ℂ) * Complex.exp ((α₀ : ℂ) * Complex.I) = u 0 := Complex.norm_mul_exp_arg_mul_I (u 0)
    rw [show -Complex.I * (α₀ : ℂ) = -((α₀ : ℂ) * Complex.I) by ring]
    have hne : (‖u 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos 0).ne'
    have hexp_ne : Complex.exp ((α₀ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    calc Complex.exp (-((α₀ : ℂ) * Complex.I)) * (u 0 / (‖u 0‖ : ℂ))
        = (Complex.exp ((α₀ : ℂ) * Complex.I))⁻¹ * (((‖u 0‖ : ℂ) * Complex.exp ((α₀ : ℂ) * Complex.I)) / (‖u 0‖ : ℂ)) := by
            rw [Complex.exp_neg, hpolar]
      _ = 1 := by field_simp [hne, hexp_ne]
  have heq_u : ∀ θ : ℝ, Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ = (‖u θ‖ : ℂ) := fun θ => by
    have h := (hw_const θ).trans hw0; dsimp [w] at h
    have hne : (‖u θ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos θ).ne'
    rw [← mul_div_assoc] at h; exact (div_eq_one_iff_eq hne).mp h
  have hdiff_2pi : ∀ θ : ℝ, φ (θ + 2 * Real.pi) - φ θ = φ (2 * Real.pi) - φ 0 := fun θ => by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hφ'_cd.continuous.intervalIntegrable (μ := volume) 0 θ)
      (hφ'_cd.continuous.intervalIntegrable (μ := volume) θ (θ + 2 * Real.pi))
    have h2 : (∫ t in θ..(θ + 2 * Real.pi), φ' t) = ∫ t in (0 : ℝ)..(2 * Real.pi), φ' t := by
      simpa only [zero_add] using hφ'_per.intervalIntegral_add_eq θ 0
    dsimp only [φ]; rw [← h1, h2, intervalIntegral.integral_same]; ring
  have hexp_1 : Complex.exp (((φ (2 * Real.pi) - φ 0 : ℝ) : ℂ) * Complex.I) = 1 := by
    have h1 := heq_u (2 * Real.pi); rw [show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hper 0] at h1
    have h0 := heq_u 0
    have heq_e : Complex.exp (-Complex.I * (φ (0 + 2 * Real.pi) : ℂ)) = Complex.exp (-Complex.I * (φ 0 : ℂ)) :=
      mul_right_cancel₀ (norm_ne_zero_iff.mp (hpos 0).ne') (h1.trans h0.symm)
    rw [show ((φ (2 * Real.pi) - φ 0 : ℝ) : ℂ) * Complex.I =
        -Complex.I * (φ 0 : ℂ) - (-Complex.I * (φ (0 + 2 * Real.pi) : ℂ)) by push_cast; ring,
      Complex.exp_sub, heq_e, div_self (Complex.exp_ne_zero _)]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_1
  have hm_real : φ (2 * Real.pi) - φ 0 = 2 * Real.pi * (m : ℝ) := by
    have h := congr_arg Complex.im hm
    simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h; linarith
  exact ⟨φ, m, hφ_cd, fun θ => by linarith [hdiff_2pi θ], heq_u, fun θ => (hφ_hd θ).deriv⟩

/-- Pointwise bound relating gauge derivative mismatch to covariant derivative `D_y`. -/
lemma arc_alpha_bd {ρ : ℝ} (hρ_pos : 0 < ρ) {u : ℝ → ℂ} {a : ℝ → ℝ} {θ : ℝ} (hlow : 1 / 2 ≤ ‖u θ‖) :
    let D_y := (ρ : ℂ)⁻¹ * deriv u θ - Complex.I * (a θ : ℂ) * u θ
    (a θ - ρ⁻¹ * ((starRingEnd ℂ (u θ) * deriv u θ).im / ‖u θ‖ ^ 2)) ^ 2 ≤ 4 * ‖D_y‖ ^ 2 := by
  intro D_y
  have hpos : 0 < ‖u θ‖ := by linarith
  have heq : a θ - ρ⁻¹ * ((starRingEnd ℂ (u θ) * deriv u θ).im / ‖u θ‖ ^ 2) =
      -(starRingEnd ℂ (u θ) * D_y).im / ‖u θ‖ ^ 2 := by
    dsimp [D_y]
    have hsq : starRingEnd ℂ (u θ) * u θ = ((‖u θ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    rw [mul_sub, show starRingEnd ℂ (u θ) * (Complex.I * (a θ : ℂ) * u θ) =
        Complex.I * (a θ : ℂ) * (starRingEnd ℂ (u θ) * u θ) by ring, hsq,
      show starRingEnd ℂ (u θ) * ((ρ : ℂ)⁻¹ * deriv u θ) = ((ρ⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ (u θ) * deriv u θ) by push_cast; ring,
      Complex.sub_im]
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp [hpos.ne', hρ_pos.ne']; ring
  rw [heq, div_pow, neg_sq]
  have hcs : (starRingEnd ℂ (u θ) * D_y).im ^ 2 ≤ ‖u θ‖ ^ 2 * ‖D_y‖ ^ 2 := by
    have h : |(starRingEnd ℂ (u θ) * D_y).im| ≤ ‖u θ‖ * ‖D_y‖ :=
      (Complex.abs_im_le_norm (starRingEnd ℂ (u θ) * D_y)).trans_eq (by rw [norm_mul, Complex.norm_conj])
    calc (starRingEnd ℂ (u θ) * D_y).im ^ 2 = |(starRingEnd ℂ (u θ) * D_y).im| ^ 2 := (sq_abs _).symm
      _ ≤ (‖u θ‖ * ‖D_y‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = ‖u θ‖ ^ 2 * ‖D_y‖ ^ 2 := mul_pow _ _ 2
  have hsimp : ‖u θ‖ ^ 2 * ‖D_y‖ ^ 2 / (‖u θ‖ ^ 2) ^ 2 = ‖D_y‖ ^ 2 / ‖u θ‖ ^ 2 := by field_simp [hpos.ne']
  have hq : 1 / 4 ≤ ‖u θ‖ ^ 2 := by nlinarith only [hlow]
  exact (div_le_div_of_nonneg_right hcs (sq_nonneg _)).trans
    (by rw [hsimp, div_le_iff₀ (by linarith only [hq])]; nlinarith only [hq, sq_nonneg ‖D_y‖])

/-- Constant-shift phase `φ'(θ) = ρ a(θ) + c` used for both Case 2 and Subcase 3a. -/
lemma arc_const_shift_phase {s ρ K_u K_c : ℝ} (hs : 0 ≤ s) (hρ : 4 ≤ ρ) (_hKu : 0 ≤ K_u) (_hKc : 0 ≤ K_c)
    {u : ℝ → ℂ} {a : ℝ → ℝ}
    (hu : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) u)
    (ha : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) a)
    (hap : Function.Periodic a (2 * Real.pi))
    (hpt_u : ∀ θ : ℝ, ‖u θ‖ ≤ K_u)
    (hpt_c : (K_u + 1) ^ 2 + 1 / 64 ≤ K_c) :
    let D_y : ℝ → ℂ := fun θ => (ρ : ℂ)⁻¹ * deriv u θ - Complex.I * (a θ : ℂ) * u θ
    ∃ (φ : ℝ → ℝ) (m : ℤ),
      ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) φ ∧
      (∀ θ : ℝ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi * (m : ℝ)) ∧
      ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (‖Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ - 1‖ ^ 2 +
         ‖D_y θ‖ ^ 2 + (a θ - ρ⁻¹ * deriv φ θ) ^ 2)) ≤
      ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi), (‖D_y θ‖ ^ 2 + (s / 4) * (1 - ‖u θ‖ ^ 2) ^ 2)) +
        K_c * (2 * Real.pi * ρ) := by
  intro D_y
  have hρ_pos : 0 < ρ := by linarith only [hρ]
  have hD_y_c : Continuous D_y :=
    (continuous_const.mul (hu.continuous_deriv one_le_smTop)).sub
      ((continuous_const.mul (Complex.continuous_ofReal.comp ha.continuous)).mul hu.continuous)
  let avgA : ℝ := (∫ θ in (0 : ℝ)..(2 * Real.pi), ρ * a θ) / (2 * Real.pi)
  let m : ℤ := round avgA
  let c : ℝ := (m : ℝ) - avgA
  have hc_bd : |c| ≤ 1 / 2 := by dsimp [c]; rw [abs_sub_comm]; exact abs_sub_round avgA
  let φ : ℝ → ℝ := fun θ => ∫ t in (0 : ℝ)..θ, (ρ * a t + c)
  have hφ_hd : ∀ θ : ℝ, HasDerivAt φ (ρ * a θ + c) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right
      (((continuous_const.mul ha.continuous).add continuous_const).intervalIntegrable 0 θ)
      (((continuous_const.mul ha.continuous).add continuous_const).stronglyMeasurableAtFilter volume (nhds θ))
      ((continuous_const.mul ha.continuous).add continuous_const).continuousAt
  have hφ_cd := contDiff_smTop_of_hasDerivAt hφ_hd ((contDiff_const.mul ha).add contDiff_const)
  have hφ_per : ∀ θ : ℝ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi * (m : ℝ) := fun θ => by
    have hp : Function.Periodic (fun t => ρ * a t + c) (2 * Real.pi) := fun t => by dsimp; rw [hap t]
    have hc_fn : Continuous (fun t : ℝ => ρ * a t + c) := (continuous_const.mul ha.continuous).add continuous_const
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hc_fn.intervalIntegrable (μ := volume) 0 θ) (hc_fn.intervalIntegrable (μ := volume) θ (θ + 2 * Real.pi))
    have h2 : (∫ t in θ..(θ + 2 * Real.pi), (ρ * a t + c)) = ∫ t in (0 : ℝ)..(2 * Real.pi), (ρ * a t + c) := by
      simpa only [zero_add] using hp.intervalIntegral_add_eq θ 0
    have h3 : (∫ t in (0 : ℝ)..(2 * Real.pi), (ρ * a t + c)) = 2 * Real.pi * (m : ℝ) := by
      rw [intervalIntegral.integral_add (f := fun t => ρ * a t) (g := fun _ => c)
          ((continuous_const.mul ha.continuous).intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      dsimp [c, avgA]; field_simp [Real.pi_pos.ne']; ring
    dsimp only [φ]; rw [← h1, h2, h3]
  have hpt : ∀ θ : ℝ,
      ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ - 1‖ ^ 2 + ‖D_y θ‖ ^ 2 + (a θ - ρ⁻¹ * deriv φ θ) ^ 2 ≤
      ‖D_y θ‖ ^ 2 + K_c := fun θ => by
    rw [(hφ_hd θ).deriv]
    have h1 : ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ - 1‖ ^ 2 ≤ (K_u + 1) ^ 2 := by
      have hn : ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ‖ ≤ K_u := by
        rw [norm_mul, show -Complex.I * (φ θ : ℂ) = (-(φ θ) : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]; exact hpt_u θ
      have htri := norm_sub_le (Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ) 1
      rw [norm_one] at htri
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith only [htri, hn]) 2
    have h2 : (a θ - ρ⁻¹ * (ρ * a θ + c)) ^ 2 ≤ 1 / 64 := by
      have heq : a θ - ρ⁻¹ * (ρ * a θ + c) = -c / ρ := by field_simp [hρ_pos.ne']; ring
      rw [heq, div_pow, neg_sq, div_le_iff₀ (sq_pos_of_pos hρ_pos)]
      have hcsq : c ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ (abs_nonneg c) hc_bd 2
        rw [sq_abs] at this; norm_num at this; exact this
      nlinarith only [hcsq, hρ]
    linarith only [h1, h2, hpt_c]
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi)
    (f := fun θ => ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ - 1‖ ^ 2 + ‖D_y θ‖ ^ 2 + (a θ - ρ⁻¹ * deriv φ θ) ^ 2)
    (g := fun θ => ‖D_y θ‖ ^ 2 + K_c)
    (((((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ_cd.continuous))).mul hu.continuous).sub continuous_const).norm.pow 2 |>.add
      (hD_y_c.norm.pow 2) |>.add ((ha.continuous.sub (continuous_const.mul (hφ_cd.continuous_deriv one_le_smTop))).pow 2)).intervalIntegrable _ _)
    (((hD_y_c.norm.pow 2).add continuous_const).intervalIntegrable _ _)
    fun θ _ => hpt θ
  rw [intervalIntegral.integral_add (f := fun θ => ‖D_y θ‖ ^ 2) (g := fun _ => K_c)
      ((hD_y_c.norm.pow 2).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  have hD_le : ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖D_y θ‖ ^ 2 ≤
      ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (‖D_y θ‖ ^ 2 + (s / 4) * (1 - ‖u θ‖ ^ 2) ^ 2) :=
    mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (μ := volume) (by linarith only [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi)
      ((hD_y_c.norm.pow 2).intervalIntegrable _ _)
      (((hD_y_c.norm.pow 2).add (continuous_const.mul ((continuous_const.sub (hu.continuous.norm.pow 2)).pow 2))).intervalIntegrable _ _)
      fun θ _ => by nlinarith only [hs, sq_nonneg (1 - ‖u θ‖ ^ 2)]) hρ_pos.le
  refine ⟨φ, m, hφ_cd, hφ_per, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hmono hρ_pos.le
  linarith only [hmul, hD_le, show ρ * (2 * Real.pi * K_c) = K_c * (2 * Real.pi * ρ) by ring]

/-- Lower bound on the local Ginzburg-Landau energy of any arc containing a point with `‖v θ‖ ≤ 1/2`. -/
lemma arc_bad_lb {s ρ h a₀ : ℝ} (hs : 1 ≤ s) (hρ : 4 ≤ ρ) (hh_pos : 0 < h)
    (hℓ_lo : 1 ≤ ρ * h) (hℓ_hi : ρ * h ≤ 2) {v : ℝ → ℂ} {a_fn : ℝ → ℝ}
    (hv : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) v) (ha_c : Continuous a_fn)
    (hbad : ∃ θ ∈ Icc a₀ (a₀ + h), ‖v θ‖ ≤ 1 / 2) :
    (49 / 2048 : ℝ) ≤ ρ * ∫ θ in a₀..(a₀ + h),
      (‖(ρ : ℂ)⁻¹ * deriv v θ - Complex.I * (a_fn θ : ℂ) * v θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) := by
  have hρ_pos : 0 < ρ := by linarith only [hρ]
  obtain ⟨θ₀, hθ₀, hv₀⟩ := hbad
  let Dv : ℝ → ℂ := fun θ => (ρ : ℂ)⁻¹ * deriv v θ - Complex.I * (a_fn θ : ℂ) * v θ
  have hDv_c : Continuous Dv :=
    (continuous_const.mul (hv.continuous_deriv one_le_smTop)).sub
      ((continuous_const.mul (Complex.continuous_ofReal.comp ha_c)).mul hv.continuous)
  have hint_c : Continuous (fun θ => ‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) :=
    (hDv_c.norm.pow 2).add (continuous_const.mul ((continuous_const.sub (hv.continuous.norm.pow 2)).pow 2))
  by_cases hsub : ∀ θ ∈ Icc a₀ (a₀ + h), ‖v θ‖ ≤ 3 / 4
  · have h1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [hh_pos] : a₀ ≤ a₀ + h)
      (f := fun _ => (49 / 1024 : ℝ)) (g := fun θ => ‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2)
      intervalIntegrable_const (hint_c.intervalIntegrable _ _)
      fun θ hθ => by
        have hlt := hsub θ hθ
        have hsq : ‖v θ‖ ^ 2 ≤ 9 / 16 := by nlinarith only [hlt, norm_nonneg (v θ)]
        have h1m : 49 / 256 ≤ (1 - ‖v θ‖ ^ 2) ^ 2 := by nlinarith only [hsq]
        nlinarith only [hs, h1m, sq_nonneg ‖Dv θ‖]
    rw [intervalIntegral.integral_const, smul_eq_mul, show a₀ + h - a₀ = h by ring] at h1
    nlinarith only [h1, hρ_pos, hh_pos, hℓ_lo]
  · push Not at hsub; obtain ⟨θ₁, hθ₁, hv₁⟩ := hsub
    let lo := min θ₀ θ₁; let hi := max θ₀ θ₁
    have hlo_ge : a₀ ≤ lo := le_min hθ₀.1 hθ₁.1
    have hhi_le : hi ≤ a₀ + h := max_le hθ₀.2 hθ₁.2
    have hdiff_v : (1 / 4 : ℝ) ≤ |‖v θ₁‖ - ‖v θ₀‖| := by rw [abs_of_pos (by linarith only [hv₀, hv₁])]; linarith only [hv₀, hv₁]
    have hlip : ∀ (x y : ℝ), x ≤ y → |‖v y‖ - ‖v x‖| ≤ ∫ θ in x..y, ρ * ‖Dv θ‖ := fun x y hxy => by
      let A : ℝ → ℝ := fun t => ∫ τ in x..t, ρ * a_fn τ
      have hA_hd : ∀ t : ℝ, HasDerivAt A (ρ * a_fn t) t := fun t =>
        intervalIntegral.integral_hasDerivAt_right
          ((continuous_const.mul ha_c).intervalIntegrable x t)
          ((continuous_const.mul ha_c).stronglyMeasurableAtFilter volume (nhds t))
          (continuous_const.mul ha_c).continuousAt
      let w : ℝ → ℂ := fun t => Complex.exp (-Complex.I * (A t : ℂ)) * v t
      have hw_hd : ∀ t : ℝ, HasDerivAt w (Complex.exp (-Complex.I * (A t : ℂ)) * ((ρ : ℂ) * Dv t)) t := fun t => by
        have h1 := ((hA_hd t).ofReal_comp.const_mul (-Complex.I)).cexp
        have h2 := (hv.differentiable smTop_ne_zero t).hasDerivAt
        refine (h1.mul h2).congr_deriv ?_
        dsimp [Dv]; field_simp [Complex.ofReal_ne_zero.mpr hρ_pos.ne']; push_cast; ring
      have hftc : w y - w x = ∫ θ in x..y, Complex.exp (-Complex.I * (A θ : ℂ)) * ((ρ : ℂ) * Dv θ) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hw_hd t)
          (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_iff_continuousAt.mpr fun t => (hA_hd t).continuousAt)))).mul
            (continuous_const.mul hDv_c)).intervalIntegrable x y)).symm
      have hwn : ∀ t, ‖w t‖ = ‖v t‖ := fun t => by
        dsimp [w]; rw [norm_mul, show -Complex.I * (A t : ℂ) = (-(A t) : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      calc |‖v y‖ - ‖v x‖| = |‖w y‖ - ‖w x‖| := by rw [hwn, hwn]
        _ ≤ ‖w y - w x‖ := abs_norm_sub_norm_le _ _
        _ = ‖∫ θ in x..y, Complex.exp (-Complex.I * (A θ : ℂ)) * ((ρ : ℂ) * Dv θ)‖ := by rw [hftc]
        _ ≤ ∫ θ in x..y, ‖Complex.exp (-Complex.I * (A θ : ℂ)) * ((ρ : ℂ) * Dv θ)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hxy
        _ = ∫ θ in x..y, ρ * ‖Dv θ‖ := intervalIntegral.integral_congr fun θ _ => by
              rw [norm_mul, show -Complex.I * (A θ : ℂ) = (-(A θ) : ℝ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    have h1 : (1 / 4 : ℝ) ≤ ∫ θ in a₀..(a₀ + h), ρ * ‖Dv θ‖ := by
      have hlo_hi : (1 / 4 : ℝ) ≤ ∫ θ in lo..hi, ρ * ‖Dv θ‖ := by
        rcases le_total θ₀ θ₁ with h01 | h10
        · have := hlip θ₀ θ₁ h01; dsimp [lo, hi]; rw [min_eq_left h01, max_eq_right h01]; linarith only [this, hdiff_v]
        · have := hlip θ₁ θ₀ h10; dsimp [lo, hi]; rw [min_eq_right h10, max_eq_left h10]
          rw [abs_sub_comm] at hdiff_v; linarith only [this, hdiff_v]
      have ha1 := intervalIntegral.integral_add_adjacent_intervals (f := fun θ => ρ * ‖Dv θ‖)
        ((continuous_const.mul hDv_c.norm).intervalIntegrable (μ := volume) a₀ lo)
        ((continuous_const.mul hDv_c.norm).intervalIntegrable (μ := volume) lo hi)
      have ha2 := intervalIntegral.integral_add_adjacent_intervals (f := fun θ => ρ * ‖Dv θ‖)
        ((continuous_const.mul hDv_c.norm).intervalIntegrable (μ := volume) a₀ hi)
        ((continuous_const.mul hDv_c.norm).intervalIntegrable (μ := volume) hi (a₀ + h))
      have hnn1 : 0 ≤ ∫ θ in a₀..lo, ρ * ‖Dv θ‖ := intervalIntegral.integral_nonneg hlo_ge fun θ _ => by positivity
      have hnn2 : 0 ≤ ∫ θ in hi..(a₀ + h), ρ * ‖Dv θ‖ := intervalIntegral.integral_nonneg hhi_le fun θ _ => by positivity
      linarith only [hlo_hi, ha1, ha2, hnn1, hnn2]
    have hcs : (∫ θ in a₀..(a₀ + h), ρ * ‖Dv θ‖) ^ 2 ≤ h * ∫ θ in a₀..(a₀ + h), (ρ * ‖Dv θ‖) ^ 2 := by
      set I := ∫ θ in a₀..(a₀ + h), ρ * ‖Dv θ‖
      set c := I / h
      have hnn : 0 ≤ ∫ θ in a₀..(a₀ + h), (ρ * ‖Dv θ‖ - c) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith only [hh_pos]) fun θ _ => sq_nonneg _
      have h1i : (∫ θ in a₀..(a₀ + h), (ρ * ‖Dv θ‖ - c) ^ 2) =
          (∫ θ in a₀..(a₀ + h), (ρ * ‖Dv θ‖) ^ 2) - 2 * c * I + h * c ^ 2 := by
        rw [show (fun θ : ℝ => (ρ * ‖Dv θ‖ - c) ^ 2) = fun θ => ((ρ * ‖Dv θ‖) ^ 2 - 2 * c * (ρ * ‖Dv θ‖)) + c ^ 2 from funext fun θ => by ring,
          intervalIntegral.integral_add (f := fun θ => (ρ * ‖Dv θ‖) ^ 2 - 2 * c * (ρ * ‖Dv θ‖)) (g := fun _ => c ^ 2)
            ((((continuous_const.mul hDv_c.norm).pow 2).sub (continuous_const.mul (continuous_const.mul hDv_c.norm))).intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_sub (f := fun θ => (ρ * ‖Dv θ‖) ^ 2) (g := fun θ => 2 * c * (ρ * ‖Dv θ‖))
            (((continuous_const.mul hDv_c.norm).pow 2).intervalIntegrable _ _)
            ((continuous_const.mul (continuous_const.mul hDv_c.norm)).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
          show a₀ + h - a₀ = h by ring]
      rw [h1i] at hnn
      have hmul := mul_le_mul_of_nonneg_left hnn hh_pos.le
      rw [mul_zero, mul_add, mul_sub] at hmul
      dsimp only [c] at hmul; field_simp [hh_pos.ne'] at hmul
      simp only [mul_pow] at hmul ⊢; nlinarith only [hmul]
    have hsq_eq : h * ∫ θ in a₀..(a₀ + h), (ρ * ‖Dv θ‖) ^ 2 =
        (ρ * h) * (ρ * ∫ θ in a₀..(a₀ + h), ‖Dv θ‖ ^ 2) := by
      have : (fun θ => (ρ * ‖Dv θ‖) ^ 2) = fun θ => ρ ^ 2 * ‖Dv θ‖ ^ 2 := funext fun θ => by ring
      rw [this, intervalIntegral.integral_const_mul]; ring
    have hD_le : ρ * ∫ θ in a₀..(a₀ + h), ‖Dv θ‖ ^ 2 ≤
        ρ * ∫ θ in a₀..(a₀ + h), (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (μ := volume) (by linarith only [hh_pos] : a₀ ≤ a₀ + h)
        ((hDv_c.norm.pow 2).intervalIntegrable _ _) (hint_c.intervalIntegrable _ _)
        fun θ _ => by nlinarith only [hs, sq_nonneg (1 - ‖v θ‖ ^ 2)]) hρ_pos.le
    have hI2 : (1 / 16 : ℝ) ≤ (∫ θ in a₀..(a₀ + h), ρ * ‖Dv θ‖) ^ 2 := by nlinarith only [h1]
    have hD_nn : 0 ≤ ρ * ∫ θ in a₀..(a₀ + h), ‖Dv θ‖ ^ 2 :=
      mul_nonneg hρ_pos.le (intervalIntegral.integral_nonneg (by linarith only [hh_pos]) fun θ _ => sq_nonneg _)
    nlinarith only [hI2, hcs, hsq_eq, hℓ_hi, hD_nn, hD_le]

/-- Existence of a smooth bump `β₀ : ℝ → ℝ` supported in `(1/8, 7/8)` with `∫_0^1 β₀ = 1`. -/
lemma arc_exists_bump :
    ∃ (β₀ : ℝ → ℝ) (Mβ : ℝ),
      ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) β₀ ∧
      (∫ t in (0 : ℝ)..1, β₀ t = 1) ∧
      (∀ t : ℝ, (t ≤ 1 / 8 ∨ 7 / 8 ≤ t) → β₀ t = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖β₀ t‖ ≤ Mβ) := by
  let rawB : ℝ → ℝ := fun t => smoothStep (1 / 8) (1 / 4) t * (1 - smoothStep (3 / 4) (7 / 8) t)
  have hrawB_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) rawB :=
    (smoothStep_contDiff (by norm_num : (1 / 8 : ℝ) < 1 / 4)).mul
      (contDiff_const.sub (smoothStep_contDiff (by norm_num : (3 / 4 : ℝ) < 7 / 8)))
  have hrawB_nn : ∀ t, 0 ≤ rawB t := fun t => mul_nonneg (smoothStep_mem_Icc (by norm_num) t).1
    (by linarith [(smoothStep_mem_Icc (by norm_num : (3 / 4 : ℝ) < 7 / 8) t).2])
  have hrawB_pos : 0 < ∫ t in (0 : ℝ)..1, rawB t := by
    refine intervalIntegral.integral_pos zero_lt_one hrawB_cd.continuous.continuousOn (fun t _ => hrawB_nn t)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp [rawB]
    rw [smoothStep_of_ge (by norm_num : (1 / 8 : ℝ) < 1 / 4) (by norm_num),
      smoothStep_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)]; norm_num
  let Iβ : ℝ := ∫ t in (0 : ℝ)..1, rawB t
  let β₀ : ℝ → ℝ := fun t => rawB t / Iβ
  have hβ₀_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) β₀ := hrawB_cd.div_const Iβ
  obtain ⟨Mβ, hMβ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hβ₀_cd.continuous.continuousOn
  exact ⟨β₀, Mβ, hβ₀_cd,
    by dsimp [β₀]; rw [intervalIntegral.integral_div, div_self hrawB_pos.ne'],
    fun t ht => by
      dsimp [β₀, rawB]; rcases ht with h | h
      · rw [smoothStep_of_le h, zero_mul, zero_div]
      · rw [smoothStep_of_ge (by norm_num : (3 / 4 : ℝ) < 7 / 8) h, sub_self, mul_zero, zero_div],
    hMβ⟩

/-- Smooth `2π`-periodic arc indicator `arcChi n k` equal to `1` on `[k h - h/16, (k+1) h + h/16]`
    and `0` on `[0, 2π] \ (k h - h/4, (k+1) h + h/4)` for `1 ≤ k < n`. -/
lemma arc_exists_chi {n : ℕ} (hn_ge : 24 ≤ n) :
    let h : ℝ := 2 * Real.pi / (n : ℝ)
    ∃ arcChi : ℕ → ℝ → ℝ,
      (∀ k, ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (arcChi k)) ∧
      (∀ k, Function.Periodic (arcChi k) (2 * Real.pi)) ∧
      (∀ k θ, 0 ≤ arcChi k θ ∧ arcChi k θ ≤ 1) ∧
      (∀ (k : ℕ) (θ : ℝ), (k : ℝ) * h - h / 16 ≤ θ → θ ≤ ((k : ℝ) + 1) * h + h / 16 → arcChi k θ = 1) ∧
      (∀ (k : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 2 * Real.pi →
        (k + 1 < n ∨ (h / 4 ≤ θ ∧ θ ≤ 2 * Real.pi - h / 4)) →
        (θ ≤ (k : ℝ) * h - h / 4 ∨ ((k : ℝ) + 1) * h + h / 4 ≤ θ) →
        1 ≤ k → k < n → arcChi k θ = 0) := by
  intro h
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hnh : (n : ℝ) * h = 2 * Real.pi := by dsimp [h]; exact mul_div_cancel₀ _ hnr_pos.ne'
  have hh_lt : 3 * h / 4 < Real.pi := by
    have h24 : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have : h ≤ 2 * Real.pi / 24 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Real.pi) (by norm_num) h24
    linarith only [this, Real.pi_pos]
  let s1 : ℝ := Real.sin (9 * h / 32) ^ 2
  let s2 : ℝ := Real.sin (3 * h / 8) ^ 2
  have hs1_lt_s2 : s1 < s2 := by
    have h1 : 0 < 9 * h / 32 := by linarith only [hh_pos]
    have h2 : 9 * h / 32 < 3 * h / 8 := by linarith only [hh_pos]
    have h3 : 3 * h / 8 < Real.pi / 2 := by linarith only [hh_lt]
    have hlt := Real.strictMonoOn_sin
      ⟨by linarith only [h1, Real.pi_pos], by linarith only [h2, h3]⟩
      ⟨by linarith only [h1, h2, Real.pi_pos], h3.le⟩ h2
    have hpos : 0 < Real.sin (9 * h / 32) := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith only [h2, h3, Real.pi_pos])
    dsimp [s1, s2]; nlinarith only [hlt, hpos]
  refine ⟨fun k θ => 1 - smoothStep s1 s2 (Real.sin ((θ - ((k : ℝ) + 1 / 2) * h) / 2) ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact contDiff_const.sub ((smoothStep_contDiff hs1_lt_s2).comp
      (((Real.contDiff_sin.of_le le_top).comp ((contDiff_id.sub contDiff_const).div_const 2)).pow 2))
  · intro k θ
    dsimp only
    rw [show (θ + 2 * Real.pi - ((k : ℝ) + 1 / 2) * h) / 2 =
        (θ - ((k : ℝ) + 1 / 2) * h) / 2 + Real.pi by ring, Real.sin_add_pi, neg_sq]
  · intro k θ
    have hb := smoothStep_mem_Icc hs1_lt_s2 (Real.sin ((θ - ((k : ℝ) + 1 / 2) * h) / 2) ^ 2)
    exact ⟨by linarith only [hb.2], by linarith only [hb.1]⟩
  · intro k θ h1 h2
    dsimp only
    set x := (θ - ((k : ℝ) + 1 / 2) * h) / 2
    have habs : |x| ≤ 9 * h / 32 := abs_le.mpr ⟨by dsimp [x]; linarith only [h1], by dsimp [x]; linarith only [h2]⟩
    have hle : Real.sin x ^ 2 ≤ s1 := by
      have hsin_abs : |Real.sin x| = Real.sin |x| := by
        by_cases hx : 0 ≤ x
        · have hx_hi : x ≤ Real.pi := by linarith only [(abs_le.mp habs).2, hh_lt, hh_pos]
          rw [abs_of_nonneg hx, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx hx_hi)]
        · push Not at hx
          have hx_hi : -x ≤ Real.pi := by linarith only [(abs_le.mp habs).1, hh_lt, hh_pos]
          rw [abs_of_neg hx, abs_of_nonpos]
          · exact (Real.sin_neg x).symm
          · have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hx]) hx_hi
            rw [Real.sin_neg] at hnn; linarith only [hnn]
      have hmono := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith only [abs_nonneg x, Real.pi_pos], by linarith only [habs, hh_lt, hh_pos]⟩
        ⟨by linarith only [hh_pos, Real.pi_pos], by linarith only [hh_lt, hh_pos]⟩ habs
      have hnn := abs_nonneg (Real.sin x)
      dsimp [s1]; rw [← sq_abs (Real.sin x), hsin_abs]
      exact pow_le_pow_left₀ (by rw [← hsin_abs]; exact hnn) hmono 2
    rw [smoothStep_of_le hle, sub_zero]
  · intro k θ h0 h2pi hwrap hout hk1 hkn
    dsimp only
    set x := (θ - ((k : ℝ) + 1 / 2) * h) / 2
    have hk_lo : h ≤ (k : ℝ) * h := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith only [this, hh_pos]
    have hk_hi : ((k : ℝ) + 1) * h ≤ 2 * Real.pi := by
      have hkn' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show k + 1 ≤ n by omega)
      nlinarith only [hkn', hh_pos, hnh]
    have hge_d : 3 * h / 8 ≤ |x| ∧ |x| ≤ Real.pi - 3 * h / 8 := by
      rcases hout with hl | hr
      · have hx_neg : x ≤ 0 := by dsimp [x]; linarith only [hl, hh_pos]
        rw [abs_of_nonpos hx_neg]
        refine ⟨by dsimp [x]; linarith only [hl], ?_⟩
        rcases hwrap with hk2 | ⟨hlo_θ, _⟩
        · have hk2' : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (show k + 2 ≤ n by omega)
          have hkh : ((k : ℝ) + 2) * h ≤ 2 * Real.pi := by nlinarith only [hk2', hh_pos, hnh]
          dsimp [x]; linarith only [h0, hkh, hh_pos]
        · dsimp [x]; linarith only [hlo_θ, hk_hi]
      · have hx_pos : 0 ≤ x := by dsimp [x]; linarith only [hr, hh_pos]
        rw [abs_of_nonneg hx_pos]
        exact ⟨by dsimp [x]; linarith only [hr], by dsimp [x]; linarith only [h2pi, hk_lo, hh_pos]⟩
    have hsin_ge : Real.sin (3 * h / 8) ≤ |Real.sin x| := by
      have habs_eq : |Real.sin x| = Real.sin |x| := by
        by_cases hx : 0 ≤ x
        · have hx_hi : x ≤ Real.pi := by have := hge_d.2; rw [abs_of_nonneg hx] at this; linarith only [this, hh_pos]
          rw [abs_of_nonneg hx, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx hx_hi)]
        · push Not at hx
          have hx_hi : -x ≤ Real.pi := by have := hge_d.2; rw [abs_of_neg hx] at this; linarith only [this, hh_pos]
          rw [abs_of_neg hx, abs_of_nonpos]
          · exact (Real.sin_neg x).symm
          · have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hx]) hx_hi
            rw [Real.sin_neg] at hnn; linarith only [hnn]
      rw [habs_eq]
      by_cases hle2 : |x| ≤ Real.pi / 2
      · exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith only [hh_pos, Real.pi_pos], by linarith only [hh_lt]⟩
          ⟨by linarith only [abs_nonneg x, Real.pi_pos], hle2⟩ hge_d.1
      · push Not at hle2
        have hmono := Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith only [hh_pos, Real.pi_pos], by linarith only [hh_lt]⟩
          ⟨by linarith only [hge_d.2, hh_pos, Real.pi_pos], by linarith only [hle2]⟩
          (show 3 * h / 8 ≤ Real.pi - |x| by linarith only [hge_d.2])
        rwa [Real.sin_pi_sub] at hmono
    have hsq : s2 ≤ Real.sin x ^ 2 := by
      have hpos : 0 ≤ Real.sin (3 * h / 8) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hh_pos]) (by linarith only [hh_lt, Real.pi_pos])
      dsimp [s2]; rw [← sq_abs (Real.sin x)]
      exact pow_le_pow_left₀ hpos hsin_ge 2
    rw [smoothStep_of_ge hs1_lt_s2 hsq, sub_self]

end GeoSlowDecay
