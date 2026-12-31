import Conjectures.TriangleLogSaving.Gi03.HTransform

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Goldbach Proofs, Goldbach.SingleNGallagherMajorArcGrh,
   at 133b0fd6fb. Modularized for GI03 and changed the input on zeros
   to unit interval estimates and compact finiteness. -/

namespace GIB.Harmonic
open MeasureTheory

/-! ### Group H: low zeros, analytic part (Plancherel and the kernel bound) -/

/-- Bessel form of Plancherel on a window of frequencies. -/
theorem fourier_window_L2_le (G : ℝ → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    IntervalIntegrable (fun β : ℝ => ‖∫ x : ℝ, G x * ee (β * x)‖ ^ 2) MeasureTheory.volume
      (-Δ) Δ ∧
    intervalIntegral (fun β : ℝ => ‖∫ x : ℝ, G x * ee (β * x)‖ ^ 2) (-Δ) Δ
      MeasureTheory.volume ≤ ∫ x : ℝ, ‖G x‖ ^ 2 := by
  have key : ∀ β : ℝ, ∫ x : ℝ, G x * ee (β * x) =
      (FourierTransform.fourier (hGc.toSchwartzMap hG)) (-β) := by
    intro β
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    simp only [ee, smul_eq_mul, HasCompactSupport.toSchwartzMap_toFun]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hcontF : Continuous (fun β : ℝ => (FourierTransform.fourier (hGc.toSchwartzMap hG)) β) :=
    (FourierTransform.fourier (hGc.toSchwartzMap hG)).continuous
  have hcont : Continuous
      (fun β : ℝ => ‖(FourierTransform.fourier (hGc.toSchwartzMap hG)) (-β)‖ ^ 2) := by
    fun_prop
  have hint : Integrable
      (fun β : ℝ => ‖(FourierTransform.fourier (hGc.toSchwartzMap hG)) β‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hcontF.aestronglyMeasurable).mp
      (SchwartzMap.memLp (FourierTransform.fourier (hGc.toSchwartzMap hG)) 2)
  have hint' : Integrable
      (fun β : ℝ => ‖(FourierTransform.fourier (hGc.toSchwartzMap hG)) (-β)‖ ^ 2) :=
    hint.comp_neg
  have hfun : (fun β : ℝ => ‖∫ x : ℝ, G x * ee (β * x)‖ ^ 2) =
      (fun β : ℝ => ‖(FourierTransform.fourier (hGc.toSchwartzMap hG)) (-β)‖ ^ 2) := by
    funext β
    rw [key β]
  rw [hfun]
  refine ⟨hcont.intervalIntegrable _ _, ?_⟩
  rw [intervalIntegral.integral_of_le (by linarith)]
  calc ∫ β in Set.Ioc (-Δ) Δ, ‖(FourierTransform.fourier (hGc.toSchwartzMap hG)) (-β)‖ ^ 2
      ≤ ∫ β : ℝ, ‖(FourierTransform.fourier (hGc.toSchwartzMap hG)) (-β)‖ ^ 2 :=
        setIntegral_le_integral hint' (Filter.Eventually.of_forall (fun β => by positivity))
    _ = ∫ β : ℝ, ‖(FourierTransform.fourier (hGc.toSchwartzMap hG)) β‖ ^ 2 :=
        integral_neg_eq_self
          (fun β : ℝ => ‖(FourierTransform.fourier (hGc.toSchwartzMap hG)) β‖ ^ 2) volume
    _ = ∫ x : ℝ, ‖(hGc.toSchwartzMap hG) x‖ ^ 2 :=
        SchwartzMap.integral_norm_sq_fourier (hGc.toSchwartzMap hG)
    _ = ∫ x : ℝ, ‖G x‖ ^ 2 := rfl

/-- Physical-side function whose Fourier transform is the weighted sum of LC over ordinates. -/
noncomputable def lowKernelFun (W : ℝ → ℝ) (N : ℕ) (S : Finset ℝ) (m : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((W (x / (N : ℝ)) : ℝ) : ℂ) * Finset.sum S (fun γ => (m γ : ℂ) *
    (x : ℂ) ^ ((-1 / 2 : ℂ) + (γ : ℂ) * Complex.I))

/-- The scaled weight x -> W (x / N) vanishes off the interval from N/5 to 4N/5. -/
theorem H_scaled_weight_mem (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) {x : ℝ}
    (hx : W (x / (N : ℝ)) ≠ 0) : x ∈ Set.Icc ((N : ℝ) / 5) (4 * (N : ℝ) / 5) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hmem := hsupp (Function.mem_support.mpr hx)
  constructor
  · have h := (le_div_iff₀ hNpos).mp hmem.1
    linarith
  · have h := (div_le_iff₀ hNpos).mp hmem.2
    linarith

theorem H_scaled_weight_eq_zero (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) {x : ℝ}
    (hx : x < (N : ℝ) / 5) : W (x / (N : ℝ)) = 0 := by
  by_contra h
  have := (H_scaled_weight_mem W hsupp N hN h).1
  linarith

/-- Any multiple of the scaled weight has compact support. -/
theorem H_hasCompactSupport_weight_mul (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (F : ℝ → ℂ) :
    HasCompactSupport (fun x : ℝ => ((W (x / (N : ℝ)) : ℝ) : ℂ) * F x) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (N : ℝ) / 5) (b := 4 * (N : ℝ) / 5))
    (fun x hx => ?_)
  have h0 : W (x / (N : ℝ)) = 0 := by
    by_contra h
    exact hx (H_scaled_weight_mem W hsupp N hN h)
  simp [h0]

/-- One term of the physical-side function is smooth. -/
theorem H_term_contDiff (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => ((W (x / (N : ℝ)) : ℝ) : ℂ) * (x : ℂ) ^ s) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hWs : ContDiff ℝ (⊤ : ℕ∞) W := contDiff_infty.mpr hW
  rw [contDiff_iff_contDiffAt]
  intro x0
  rcases lt_or_ge x0 ((N : ℝ) / 5) with hx | hx
  · have hev : (fun x : ℝ => ((W (x / (N : ℝ)) : ℝ) : ℂ) * (x : ℂ) ^ s) =ᶠ[nhds x0]
        (fun _ => (0 : ℂ)) := by
      filter_upwards [Iio_mem_nhds hx] with x hxlt
      rw [H_scaled_weight_eq_zero W hsupp N hN hxlt]
      simp
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hx0 : 0 < x0 := lt_of_lt_of_le (by positivity) hx
    have hev : (fun x : ℝ => ((W (x / (N : ℝ)) : ℝ) : ℂ) * (x : ℂ) ^ s) =ᶠ[nhds x0]
        (fun x : ℝ => ((W (x / (N : ℝ)) : ℝ) : ℂ) *
          Complex.exp (((Real.log x : ℝ) : ℂ) * s)) := by
      filter_upwards [Ioi_mem_nhds hx0] with x hxpos
      have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hxpos)
      rw [Complex.cpow_def_of_ne_zero hxne, Complex.ofReal_log (le_of_lt hxpos)]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => ((W (x / (N : ℝ)) : ℝ) : ℂ)) x0 :=
      (Complex.ofRealCLM.contDiff.comp (hWs.comp (contDiff_id.div_const _))).contDiffAt
    have hlog : ContDiffAt ℝ (⊤ : ℕ∞) Real.log x0 := Real.contDiffAt_log.mpr hx0.ne'
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => ((Real.log x : ℝ) : ℂ) * s) x0 :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp x0 hlog).mul contDiffAt_const
    exact h1.mul h2.cexp

/-- The physical-side function is smooth. -/
theorem H_lowKernelFun_contDiff (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N)
    (S : Finset ℝ) (m : ℝ → ℝ) : ContDiff ℝ (⊤ : ℕ∞) (lowKernelFun W N S m) := by
  have hfun : lowKernelFun W N S m = fun x : ℝ => Finset.sum S (fun γ => (m γ : ℂ) *
      (((W (x / (N : ℝ)) : ℝ) : ℂ) * (x : ℂ) ^ ((-1 / 2 : ℂ) + (γ : ℂ) * Complex.I))) := by
    funext x
    unfold lowKernelFun
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    ring
  rw [hfun]
  exact ContDiff.sum (fun γ _ => contDiff_const.mul (H_term_contDiff W hW hsupp N hN _))

theorem H_lowKernelFun_hasCompactSupport (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N)
    (S : Finset ℝ) (m : ℝ → ℝ) : HasCompactSupport (lowKernelFun W N S m) :=
  H_hasCompactSupport_weight_mul W hsupp N hN _

/-- The physical-side function on the exponential scale. -/
theorem H_kernel_exp (W : ℝ → ℝ) (N : ℕ) (S : Finset ℝ) (m : ℝ → ℝ) (y : ℝ) :
    Real.exp y * ‖lowKernelFun W N S m (Real.exp y)‖ ^ 2 =
      W (Real.exp y / (N : ℝ)) ^ 2 * ‖Finset.sum S (fun γ => (m γ : ℂ) *
        Complex.exp (((γ * y : ℝ) : ℂ) * Complex.I))‖ ^ 2 := by
  have hterm : ∀ γ : ℝ, ((Real.exp y : ℝ) : ℂ) ^ ((-1 / 2 : ℂ) + (γ : ℂ) * Complex.I) =
      ((Real.exp (-y / 2) : ℝ) : ℂ) * Complex.exp (((γ * y : ℝ) : ℂ) * Complex.I) := by
    intro γ
    rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]), Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsum : Finset.sum S (fun γ => (m γ : ℂ) *
      ((Real.exp y : ℝ) : ℂ) ^ ((-1 / 2 : ℂ) + (γ : ℂ) * Complex.I)) =
      ((Real.exp (-y / 2) : ℝ) : ℂ) * Finset.sum S (fun γ => (m γ : ℂ) *
        Complex.exp (((γ * y : ℝ) : ℂ) * Complex.I)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    rw [hterm γ]
    ring
  have hE : Real.exp y * Real.exp (-y / 2) ^ 2 = 1 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    have h0 : y + (-y / 2 + -y / 2) = 0 := by ring
    rw [h0, Real.exp_zero]
  unfold lowKernelFun
  rw [hsum, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, mul_pow, sq_abs]
  linear_combination (W (Real.exp y / (N : ℝ)) ^ 2 * ‖Finset.sum S (fun γ => (m γ : ℂ) *
        Complex.exp (((γ * y : ℝ) : ℂ) * Complex.I))‖ ^ 2) * hE

/-- Expansion of the weighted mean square of an exponential polynomial into Laplace
transforms of the weight on the imaginary axis. -/
theorem H_quad_expand (h : ℝ → ℝ) (hh : Continuous h) (hhc : HasCompactSupport h)
    (S : Finset ℝ) (c : ℝ → ℂ) :
    (((∫ u : ℝ, h u * ‖Finset.sum S (fun γ => c γ *
        Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I))‖ ^ 2 : ℝ)) : ℂ) =
      Finset.sum S (fun γ => Finset.sum S (fun γ' =>
        c γ * (starRingEnd ℂ) (c γ') *
          GoldbachR581.laplaceTransform h (((γ - γ' : ℝ) : ℂ) * Complex.I))) := by
  rw [← integral_complex_ofReal]
  have hpt : ∀ u : ℝ, ((h u * ‖Finset.sum S (fun γ => c γ *
        Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) =
      Finset.sum S (fun γ => Finset.sum S (fun γ' =>
        c γ * (starRingEnd ℂ) (c γ') * ((h u : ℂ) *
          Complex.exp ((((γ - γ' : ℝ) : ℂ) * Complex.I) * (u : ℂ))))) := by
    intro u
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_sum,
      Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun γ' _ => ?_)
    have hexp : Complex.exp ((((γ - γ' : ℝ) : ℂ) * Complex.I) * (u : ℂ)) =
        Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I) *
          (starRingEnd ℂ) (Complex.exp (((γ' * u : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1
      push_cast
      ring
    rw [hexp, map_mul]
    ring
  simp only [hpt]
  have hI : ∀ γ γ' : ℝ, Integrable (fun u : ℝ => c γ * (starRingEnd ℂ) (c γ') * ((h u : ℂ) *
      Complex.exp ((((γ - γ' : ℝ) : ℂ) * Complex.I) * (u : ℂ)))) := by
    intro γ γ'
    refine Integrable.const_mul ?_ _
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact (hhc.comp_left Complex.ofReal_zero).mul_right
  rw [integral_finsetSum S (fun γ _ => integrable_finsetSum S (fun γ' _ => hI γ γ'))]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  rw [integral_finsetSum S (fun γ' _ => hI γ γ')]
  refine Finset.sum_congr rfl (fun γ' _ => ?_)
  rw [integral_const_mul]
  rfl

/-- Support of the squared weight on the logarithmic scale. -/
theorem H_sq_weight_tsupport (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    tsupport (fun v : ℝ => W (Real.exp v) ^ 2) ⊆
      Set.Icc (Real.log (1 / 5)) (Real.log (4 / 5)) := by
  refine closure_minimal (fun v hv => ?_) isClosed_Icc
  have hW0 : W (Real.exp v) ≠ 0 := by
    intro h0
    apply hv
    simp [h0]
  have hmem := hsupp (Function.mem_support.mpr hW0)
  constructor
  · have h := Real.log_le_log (by norm_num) hmem.1
    rwa [Real.log_exp] at h
  · have h := Real.log_le_log (Real.exp_pos v) hmem.2
    rwa [Real.log_exp] at h

/-- Quadratic decay of the Mellin kernel of the squared weight on the imaginary axis. -/
theorem H_sq_weight_laplace_bound (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ,
      ‖GoldbachR581.laplaceTransform (fun v : ℝ => W (Real.exp v) ^ 2)
        ((t : ℂ) * Complex.I)‖ ≤ K * (4 / (4 + t ^ 2)) := by
  have hWs : ContDiff ℝ (⊤ : ℕ∞) W := contDiff_infty.mpr hW
  have hh1 : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => W (Real.exp v) ^ 2) :=
    (hWs.comp Real.contDiff_exp).pow 2
  have hts := H_sq_weight_tsupport W hsupp
  have hK0 : 0 ≤ (∫ x : ℝ, ‖(fun v : ℝ => W (Real.exp v) ^ 2) x‖) +
      (∫ x : ℝ, ‖iteratedDeriv 2 (fun v : ℝ => W (Real.exp v) ^ 2) x‖) := by
    refine add_nonneg ?_ ?_
    · exact integral_nonneg (fun _ => norm_nonneg _)
    · exact integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨(∫ x : ℝ, ‖(fun v : ℝ => W (Real.exp v) ^ 2) x‖) +
    (∫ x : ℝ, ‖iteratedDeriv 2 (fun v : ℝ => W (Real.exp v) ^ 2) x‖), hK0, ?_⟩
  intro t
  have hb := GoldbachR581.laplaceTransform_contour_bound hh1 hts 2 ((t : ℂ) * Complex.I)
  have hre : ((t : ℂ) * Complex.I).re = 0 := by simp
  have him : ((t : ℂ) * Complex.I).im = t := by simp
  rw [hre, him, zero_mul, zero_mul, max_self, Real.exp_zero, mul_one, sq_abs] at hb
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h1 : ‖GoldbachR581.laplaceTransform (fun v : ℝ => W (Real.exp v) ^ 2)
      ((t : ℂ) * Complex.I)‖ ≤
      ((∫ x : ℝ, ‖(fun v : ℝ => W (Real.exp v) ^ 2) x‖) +
        (∫ x : ℝ, ‖iteratedDeriv 2 (fun v : ℝ => W (Real.exp v) ^ 2) x‖)) / (1 + t ^ 2) := by
    rw [le_div_iff₀ hpos]
    linarith
  refine h1.trans ?_
  rw [div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  rw [div_le_div_iff₀ hpos (by positivity)]
  nlinarith [sq_nonneg t]

/-- Energy of the physical-side function: Mellin kernel of W squared with quadratic decay. -/
theorem lowKernelFun_energy_bound (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (S : Finset ℝ) (m : ℝ → ℝ), 1 ≤ N → (∀ γ ∈ S, 0 ≤ m γ) →
      ∫ x : ℝ, ‖lowKernelFun W N S m x‖ ^ 2 ≤
        C * Finset.sum S (fun γ => Finset.sum S (fun γ' =>
          m γ * m γ' * (4 / (4 + (γ - γ') ^ 2)))) := by
  have hWs : ContDiff ℝ (⊤ : ℕ∞) W := contDiff_infty.mpr hW
  have hh1 : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => W (Real.exp v) ^ 2) :=
    (hWs.comp Real.contDiff_exp).pow 2
  have hhc : HasCompactSupport (fun v : ℝ => W (Real.exp v) ^ 2) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (H_sq_weight_tsupport W hsupp)
  obtain ⟨K, hK0, hLbound⟩ := H_sq_weight_laplace_bound W hW hsupp
  refine ⟨K, hK0, ?_⟩
  intro N S m hN hm
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hzero : ∀ x : ℝ, x ∉ Set.Ioi (0 : ℝ) → ‖lowKernelFun W N S m x‖ ^ 2 = 0 := by
    intro x hx
    have hx0 : x ≤ 0 := not_lt.mp hx
    have h0 : W (x / (N : ℝ)) = 0 :=
      H_scaled_weight_eq_zero W hsupp N hN (lt_of_le_of_lt hx0 (by positivity))
    simp [lowKernelFun, h0]
  have hstep : ∫ x : ℝ, ‖lowKernelFun W N S m x‖ ^ 2 =
      ∫ u : ℝ, (fun v : ℝ => W (Real.exp v) ^ 2) u * ‖Finset.sum S (fun γ =>
        ((m γ : ℂ) * Complex.exp (((γ * Real.log (N : ℝ) : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I))‖ ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      ← integral_comp_exp (fun x : ℝ => ‖lowKernelFun W N S m x‖ ^ 2),
      ← integral_add_right_eq_self
        (fun v : ℝ => Real.exp v • ‖lowKernelFun W N S m (Real.exp v)‖ ^ 2) (Real.log (N : ℝ))]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    simp only [smul_eq_mul]
    rw [H_kernel_exp]
    have hexp : Real.exp (u + Real.log (N : ℝ)) / (N : ℝ) = Real.exp u := by
      rw [Real.exp_add, Real.exp_log hNpos]
      field_simp
    rw [hexp]
    have hs : Finset.sum S (fun γ => (m γ : ℂ) *
        Complex.exp (((γ * (u + Real.log (N : ℝ)) : ℝ) : ℂ) * Complex.I)) =
        Finset.sum S (fun γ =>
          ((m γ : ℂ) * Complex.exp (((γ * Real.log (N : ℝ) : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I)) := by
      refine Finset.sum_congr rfl (fun γ _ => ?_)
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hs]
  rw [hstep]
  have hreal := H_quad_expand (fun v : ℝ => W (Real.exp v) ^ 2) hh1.continuous hhc S
    (fun γ => (m γ : ℂ) * Complex.exp (((γ * Real.log (N : ℝ) : ℝ) : ℂ) * Complex.I))
  have hnormc : ∀ γ ∈ S,
      ‖(m γ : ℂ) * Complex.exp (((γ * Real.log (N : ℝ) : ℝ) : ℂ) * Complex.I)‖ = m γ := by
    intro γ hγ
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hm γ hγ)]
  calc ∫ u : ℝ, (fun v : ℝ => W (Real.exp v) ^ 2) u * ‖Finset.sum S (fun γ =>
        ((m γ : ℂ) * Complex.exp (((γ * Real.log (N : ℝ) : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I))‖ ^ 2
      ≤ ‖(((∫ u : ℝ, (fun v : ℝ => W (Real.exp v) ^ 2) u * ‖Finset.sum S (fun γ =>
        ((m γ : ℂ) * Complex.exp (((γ * Real.log (N : ℝ) : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I))‖ ^ 2 : ℝ)) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact le_abs_self _
    _ ≤ Finset.sum S (fun γ => Finset.sum S (fun γ' =>
          m γ * m γ' * (K * (4 / (4 + (γ - γ') ^ 2))))) := by
        rw [hreal]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun γ hγ => ?_))
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun γ' hγ' => ?_))
        rw [norm_mul, norm_mul, RCLike.norm_conj, hnormc γ hγ, hnormc γ' hγ']
        exact mul_le_mul_of_nonneg_left (hLbound (γ - γ')) (mul_nonneg (hm γ hγ) (hm γ' hγ'))
    _ = K * Finset.sum S (fun γ => Finset.sum S (fun γ' =>
          m γ * m γ' * (4 / (4 + (γ - γ') ^ 2)))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun γ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun γ' _ => ?_)
        ring

/-- One value of LC on the critical line as a Fourier integral over the whole line. -/
theorem H_term_integral (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N) (β γ : ℝ) :
    LC W N β ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) =
      ∫ x : ℝ, (((W (x / (N : ℝ)) : ℝ) : ℂ) *
        (x : ℂ) ^ ((-1 / 2 : ℂ) + (γ : ℂ) * Complex.I)) * ee (β * x) := by
  have hz : ∀ x : ℝ, x ∉ Set.Ioi (0 : ℝ) → ((W (x / (N : ℝ)) : ℝ) : ℂ) * ee (β * x) *
      (x : ℂ) ^ ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I - 1) = 0 := by
    intro x hx
    have hx0 : x ≤ 0 := not_lt.mp hx
    rw [H_scaled_weight_eq_zero W hsupp N hN (lt_of_le_of_lt hx0 (by positivity))]
    simp
  rw [LC_eq_integral W (hW 0).continuous hsupp N hN β _,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  have he : (1 / 2 : ℂ) + (γ : ℂ) * Complex.I - 1 = (-1 / 2 : ℂ) + (γ : ℂ) * Complex.I := by
    ring
  simp only [he]
  ring

/-- The weighted sum of LC over ordinates is the Fourier integral of the physical-side
function. -/
theorem H_sum_LC_eq (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N : ℕ) (hN : 1 ≤ N)
    (S : Finset ℝ) (m : ℝ → ℝ) (β : ℝ) :
    Finset.sum S (fun γ => (m γ : ℂ) * LC W N β ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)) =
      ∫ x : ℝ, lowKernelFun W N S m x * ee (β * x) := by
  have hee : Continuous (fun x : ℝ => ee (β * x)) := by
    unfold ee
    fun_prop
  have hI : ∀ γ : ℝ, Integrable (fun x : ℝ => (m γ : ℂ) * ((((W (x / (N : ℝ)) : ℝ) : ℂ) *
      (x : ℂ) ^ ((-1 / 2 : ℂ) + (γ : ℂ) * Complex.I)) * ee (β * x))) := by
    intro γ
    refine Integrable.const_mul ?_ _
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (H_term_contDiff W hW hsupp N hN _).continuous.mul hee
    · exact (H_hasCompactSupport_weight_mul W hsupp N hN _).mul_right
  have hfun : (fun x : ℝ => lowKernelFun W N S m x * ee (β * x)) =
      fun x : ℝ => Finset.sum S (fun γ => (m γ : ℂ) * ((((W (x / (N : ℝ)) : ℝ) : ℂ) *
        (x : ℂ) ^ ((-1 / 2 : ℂ) + (γ : ℂ) * Complex.I)) * ee (β * x))) := by
    funext x
    unfold lowKernelFun
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    ring
  rw [hfun, integral_finsetSum S (fun γ _ => hI γ)]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  rw [integral_const_mul, H_term_integral W hW hsupp N hN β γ]

theorem low_sum_L2_kernel_bound (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (S : Finset ℝ) (m : ℝ → ℝ) (Δ : ℝ), 1 ≤ N → 0 ≤ Δ →
      (∀ γ ∈ S, 0 ≤ m γ) →
      IntervalIntegrable (fun β : ℝ => ‖Finset.sum S (fun γ => (m γ : ℂ) *
        LC W N β ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I))‖ ^ 2) MeasureTheory.volume (-Δ) Δ ∧
      intervalIntegral (fun β : ℝ => ‖Finset.sum S (fun γ => (m γ : ℂ) *
        LC W N β ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I))‖ ^ 2) (-Δ) Δ MeasureTheory.volume ≤
        C * Finset.sum S (fun γ => Finset.sum S (fun γ' =>
          m γ * m γ' * (4 / (4 + (γ - γ') ^ 2)))) := by
  obtain ⟨C, hC, h⟩ := lowKernelFun_energy_bound W hW hsupp
  refine ⟨C, hC, ?_⟩
  intro N S m Δ hN hΔ hm
  have hfun : (fun β : ℝ => ‖Finset.sum S (fun γ => (m γ : ℂ) *
      LC W N β ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I))‖ ^ 2) =
      (fun β : ℝ => ‖∫ x : ℝ, lowKernelFun W N S m x * ee (β * x)‖ ^ 2) := by
    funext β
    rw [H_sum_LC_eq W hW hsupp N hN S m β]
  rw [hfun]
  obtain ⟨h1, h2⟩ := fourier_window_L2_le (lowKernelFun W N S m)
    (H_lowKernelFun_contDiff W hW hsupp N hN S m)
    (H_lowKernelFun_hasCompactSupport W hsupp N hN S m) Δ hΔ
  exact ⟨h1, h2.trans (h N S m hN hm)⟩

end GIB.Harmonic
