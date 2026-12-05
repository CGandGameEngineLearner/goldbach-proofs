import Mathlib

/-!
# Prime harmonic sum asymptotics and two-sided Mertens products

Tool module derived from verified work on the movan.tech Goldbach desk
(derivation session 2026-11-30). All contents depend only on `Mathlib`.

Main results (packaged as the root theorem `PrimeHarmonicAsymptotic`):

* `PrimeHarmonicAsymptotic_aux.invPrimeSum_asymptotic`:
  the prime harmonic sum satisfies the relative asymptotic
  `|sum_{p <= y} 1/p - log log y| <= (1/10) log log y` for all sufficiently
  large `y`. The proof goes through the Abel identity for `Theta(t)`, the
  standard `Phi(t) = log log t - 1 / log t` antiderivative comparisons, and
  PNT in the theta form (`Chebyshev.tendsto_theta_div_atTop`).

* `PrimeHarmonicAsymptotic_aux.oddProduct_bounds_of_sum_asymptotic`:
  the two-sided Mertens-type window
  `exp(-18) (log y)^(-2.2) <= prod_{5 <= p <= y} (1 - 2/p) <= (log y)^(-1.7)`
  eventually, derived from the prime harmonic asymptotic together with
  per-term logarithm bounds and a telescoping prime reciprocal-square bound.

中文说明：本模块把「素数调和和相对渐近」与「Mertens 型双侧乘积窗」整理为可
直接导入复用的工具模块；仅依赖 Mathlib。`_aux` 命名空间内含全部可复用的定义
与中间引理（Abel 恒等式实例、Theta 可测性、Phi/Psi 微积分、积分比较等）。

## Main results
- `Conjectures.Goldbach.PrimeHarmonicAsymptotic`
-/

namespace Conjectures.Goldbach.PrimeHarmonicAsymptotic_aux

open Finset Filter


/-- Sum of  over primes . -/
noncomputable def invPrimeSumNat (y : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (y + 1)).filter Nat.Prime, (p : ℝ)⁻¹

/-- Product of  over primes . -/
noncomputable def oddProduct (y : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (y + 1)).filter (fun p => Nat.Prime p ∧ 5 ≤ p),
    (1 - 2 / (p : ℝ))

/-- Two-sided per-term log bound for primes :
. -/
theorem log_one_sub_two_div_bounds {p : ℕ} (hp : Nat.Prime p) (h5 : 5 ≤ p) :
    -((2 : ℝ) / p) - 8 / (p : ℝ) ^ 2 ≤ Real.log (1 - 2 / (p : ℝ)) ∧
      Real.log (1 - 2 / (p : ℝ)) ≤ -((2 : ℝ) / p) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h5
  have ht : (0 : ℝ) < 2 / (p : ℝ) := div_pos (by norm_num) hp0
  have h4 : (2 : ℝ) / (p : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 2)]
    push_cast
    linarith
  have hpos : (0 : ℝ) < 1 - 2 / (p : ℝ) := by linarith
  constructor
  · have hkey := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hkey
    have h1 : (p : ℝ) - 2 ≠ 0 := by
      have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      exact hp2.ne' 
    have h2 : (p : ℝ) ≠ 0 := hp0.ne'
    have hsimp : (1 - 2 / (p : ℝ))⁻¹ - 1 = (2 / (p : ℝ)) / (1 - 2 / (p : ℝ)) := by
      field_simp
      ring
    rw [hsimp] at hkey
    have hsplit : (2 / (p : ℝ)) / (1 - 2 / (p : ℝ))
        = 2 / (p : ℝ) + (2 / (p : ℝ)) ^ 2 / (1 - 2 / (p : ℝ)) := by
      field_simp
      ring
    rw [hsplit] at hkey
    have hb : (2 / (p : ℝ)) ^ 2 / (1 - 2 / (p : ℝ)) ≤ 8 / (p : ℝ) ^ 2 := by
      have hexp : (2 / (p : ℝ)) ^ 2 = 4 / (p : ℝ) ^ 2 := by
        field_simp
        ring
      rw [hexp, div_le_div_iff₀ hpos (by positivity)]
      have hpp : (4 / (p : ℝ) ^ 2) * (p : ℝ) ^ 2 = 4 := by
        field_simp
      rw [hpp]
      linarith
    linarith
  · have hkey := Real.log_le_sub_one_of_pos hpos
    linarith


/-! ### Abel-summation infrastructure (Chunk 1) -/

section AbelInfra

open MeasureTheory intervalIntegral

/-- Weighted prime indicator whose cumulative sums are `Chebyshev.theta`. -/
noncomputable def cfun (k : ℕ) : ℝ := if k.Prime then Real.log k else 0

/-- The test function `t ↦ 1/(t log t)`. -/
noncomputable def phi (t : ℝ) : ℝ := 1 / (t * Real.log t)

/-- Companion function: `Phi' = (log t + 1)/(t (log t)^2)`. -/
noncomputable def Phi (t : ℝ) : ℝ := Real.log (Real.log t) - 1 / Real.log t

/-- Derivative of `Phi`. -/
noncomputable def Psi (t : ℝ) : ℝ := (Real.log t + 1) / (t * (Real.log t) ^ 2)

lemma csum_eq_theta (t : ℝ) :
    Chebyshev.theta t = ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, cfun k := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  rfl

lemma theta_measurable : Measurable fun t : ℝ => Chebyshev.theta t := by
  have hfun : (fun t : ℝ => Chebyshev.theta t)
      = fun t => ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, cfun k := funext csum_eq_theta
  rw [hfun]
  exact (Measurable.of_discrete (f := fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, cfun k)).comp
    Nat.measurable_floor

lemma hasDerivAt_phi {t : ℝ} (ht : 1 < t) :
    HasDerivAt phi (-((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))) t := by
  have ht0 : t ≠ 0 := by linarith
  have hne : t * Real.log t ≠ 0 := by
    have h1 : (0 : ℝ) < t := by linarith
    have h2 : (0 : ℝ) < Real.log t := Real.log_pos ht
    positivity
  have hmul : HasDerivAt (fun s : ℝ => s * Real.log s) (Real.log t + 1) t := by
    have h1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun s : ℝ => Real.log s) (1 / t) t := by
      simpa [one_div] using Real.hasDerivAt_log ht0
    have h3 := h1.mul h2
    convert h3 using 1
    field_simp
    try ring
  have hinv := hmul.inv hne
  have hphi : phi = (fun s : ℝ => s * Real.log s)⁻¹ := by
    funext s
    simp [phi]
  rw [hphi]
  exact hinv.congr_deriv (by field_simp; try ring)

lemma hasDerivAt_Phi {t : ℝ} (ht : 1 < t) : HasDerivAt Phi (Psi t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlogt : 0 < Real.log t := Real.log_pos ht
  have hlog : Real.log t ≠ 0 := hlogt.ne'
  have h1 : HasDerivAt (fun s : ℝ => Real.log (Real.log s)) (1 / (t * Real.log t)) t := by
    have h := (Real.hasDerivAt_log ht0).log hlog
    convert h using 1
    field_simp
  have h3 : HasDerivAt (fun s : ℝ => 1 / Real.log s) (-(1 / (t * (Real.log t) ^ 2))) t := by
    have h := (Real.hasDerivAt_log ht0).inv hlog
    have hfun : (fun s : ℝ => 1 / Real.log s) = Real.log⁻¹ := by
      funext s
      simp
    rw [hfun]
    exact h.congr_deriv (by rw [one_div]; field_simp; try ring)
  have h4 := h1.sub h3
  have key : 1 / (t * Real.log t) - -(1 / (t * (Real.log t) ^ 2)) = Psi t := by
    rw [Psi]
    field_simp
    ring
  rw [key] at h4
  exact h4

lemma Psi_pos {t : ℝ} (ht : 1 < t) : 0 < Psi t := by
  have h1 : (0 : ℝ) < t := by linarith
  have h2 : (0 : ℝ) < Real.log t := Real.log_pos ht
  unfold Psi
  positivity

lemma Psi_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ Psi t := (Psi_pos ht).le

lemma continuousOn_Psi {T y : ℝ} (hT : 1 < T) : ContinuousOn Psi (Set.Icc T y) := by
  have hsub : Set.Icc T y ⊆ {0}ᶜ := by
    intro x hx
    rw [Set.mem_Icc] at hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h0
    subst h0
    linarith [hx.1]
  have hlog : ContinuousOn Real.log (Set.Icc T y) := Real.continuousOn_log.mono hsub
  have hne : ∀ x ∈ Set.Icc T y, x * (Real.log x) ^ 2 ≠ 0 := by
    intro x hx
    rw [Set.mem_Icc] at hx
    have h1 : (0 : ℝ) < x := by linarith [hx.1]
    have h3 : (0 : ℝ) < x * (Real.log x) ^ 2 := by
      have h2 : (0 : ℝ) < Real.log x := Real.log_pos (by linarith [hx.1])
      positivity
    exact h3.ne'
  unfold Psi
  exact (hlog.add continuousOn_const).div (continuous_id.continuousOn.mul (hlog.pow 2)) hne

end AbelInfra


/-! ### Abel-summation infrastructure (Chunk 2): integral estimates -/

section AbelEstimates

open MeasureTheory intervalIntegral

/-- Fundamental theorem of calculus for `Phi` on `[T, y]`. -/
lemma integral_Psi_Ioc {T y : ℝ} (hT : 1 < T) (hTy : T ≤ y) :
    ∫ t in Set.Ioc T y, Psi t = Phi y - Phi T := by
  rw [← intervalIntegral.integral_of_le hTy]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Phi)
    (fun x hx => by
      rw [Set.uIcc_of_le hTy] at hx
      exact hasDerivAt_Phi (by linarith [hx.1]))
    (by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hTy]
      exact (continuousOn_Psi hT).integrableOn_Icc)

/-- `deriv phi` at any `t > 1` equals `-Psi t / t`. -/
lemma deriv_phi_eq {t : ℝ} (ht : 1 < t) : deriv phi t = -Psi t / t := by
  rw [(hasDerivAt_phi ht).deriv]
  unfold Psi
  field_simp
  try ring

/-- Domination: the integrand `deriv phi * theta` is bounded by `log 4 * Psi`. -/
lemma theta_phi_norm_le {t : ℝ} (ht : 1 < t) :
    ‖deriv phi t * Chebyshev.theta t‖ ≤ Real.log 4 * Psi t := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hΨ : 0 ≤ Psi t := (Psi_pos ht).le
  have hθt : Chebyshev.theta t / t ≤ Real.log 4 := by
    rw [div_le_iff₀ ht0]
    have := Chebyshev.theta_le_log4_mul_x (by linarith : (0 : ℝ) ≤ t)
    linarith
  have hθ0 : 0 ≤ Chebyshev.theta t := Chebyshev.theta_nonneg t
  rw [deriv_phi_eq ht]
  have hnn : (0 : ℝ) ≤ Psi t / t * Chebyshev.theta t := by positivity
  rw [show -Psi t / t * Chebyshev.theta t = -(Psi t / t * Chebyshev.theta t) by ring,
    norm_neg, Real.norm_eq_abs, abs_of_nonneg hnn]
  calc Psi t / t * Chebyshev.theta t = Psi t * (Chebyshev.theta t / t) := by ring
    _ ≤ Psi t * Real.log 4 := mul_le_mul_of_nonneg_left hθt hΨ
    _ = Real.log 4 * Psi t := by ring

/-- The `deriv phi * theta` integrand is integrable on `Ioc T y`. -/
lemma integrable_theta_phi {T y : ℝ} (hT : 1 < T) (hTy : T ≤ y) :
    IntegrableOn (fun t => deriv phi t * Chebyshev.theta t) (Set.Icc T y) := by
  have hint : IntegrableOn (fun t => Real.log 4 * Psi t) (Set.Icc T y) := by
    have hc : ContinuousOn (fun t => Real.log 4 * Psi t) (Set.Icc T y) :=
      continuousOn_const.mul (continuousOn_Psi hT)
    exact hc.integrableOn_Icc
  have hmeas : AEStronglyMeasurable (fun t => deriv phi t * Chebyshev.theta t)
      (volume.restrict (Set.Icc T y)) := by
    have hcongr : (fun t => deriv phi t * Chebyshev.theta t)
        =ᵐ[volume.restrict (Set.Icc T y)]
        (fun t => (-Psi t / t) * Chebyshev.theta t) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [deriv_phi_eq (by linarith [ht.1])]
    refine AEStronglyMeasurable.congr ?_ hcongr.symm
    have hmf : Measurable (fun t : ℝ => -Psi t / t) := by
      unfold Psi
      measurability
    exact (hmf.mul theta_measurable).aestronglyMeasurable
  refine MeasureTheory.Integrable.mono hint hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht1 : 1 < t := by linarith [ht.1]
  have hgnn : (0 : ℝ) ≤ Real.log 4 * Psi t := by
    have h4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    have hΨ : 0 < Psi t := Psi_pos ht1
    positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg hgnn]
  exact theta_phi_norm_le ht1

/-- Lower bound for the theta integral on `[T, y]`. -/
lemma integral_theta_lower {T y ε : ℝ} (hT : 1 < T) (hTy : T ≤ y)
    (hε : ∀ t ∈ Set.Ioc T y, Chebyshev.theta t / t ≤ 1 + ε) :
    -(1 + ε) * (Phi y - Phi T) ≤ ∫ t in Set.Ioc T y, deriv phi t * Chebyshev.theta t := by
  rw [← intervalIntegral.integral_of_le hTy]
  have hpoint : ∀ x ∈ Set.Ioo T y,
      (1 + ε) * (-Psi x) ≤ deriv phi x * Chebyshev.theta x := by
    intro x hx
    have hx' := hx
    rw [Set.mem_Ioo] at hx'
    have hx1 : 1 < x := by linarith [hx'.1]
    have hx0 : (0 : ℝ) < x := by linarith
    have hΨ : 0 < Psi x := Psi_pos hx1
    have hθ : Chebyshev.theta x / x ≤ 1 + ε := hε x (Set.mem_Ioc.mpr ⟨hx'.1, hx'.2.le⟩)
    have heq : -Psi x / x * Chebyshev.theta x = -(Psi x * (Chebyshev.theta x / x)) := by
      field_simp
      try ring
    rw [deriv_phi_eq hx1, heq]
    have hkey := mul_le_mul_of_nonneg_left hθ hΨ.le
    linarith
  have hint1 : IntervalIntegrable (fun x => deriv phi x * Chebyshev.theta x) volume T y := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hTy]
    exact integrable_theta_phi hT hTy
  have hint2 : IntervalIntegrable (fun x => (1 + ε) * (-Psi x)) volume T y := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hTy]
    exact ((continuousOn_const.mul (continuousOn_Psi hT).neg)).integrableOn_Icc
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hTy hint2 hint1 hpoint
  have hPsiint : ∫ x in T..y, Psi x = Phi y - Phi T := by
    rw [intervalIntegral.integral_of_le hTy]
    exact integral_Psi_Ioc hT hTy
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, hPsiint] at hmono
  linarith

/-- Upper bound for the theta integral on `[T, y]`. -/
lemma integral_theta_upper {T y ε : ℝ} (hT : 1 < T) (hTy : T ≤ y)
    (hε : ∀ t ∈ Set.Ioc T y, 1 - ε ≤ Chebyshev.theta t / t) :
    ∫ t in Set.Ioc T y, deriv phi t * Chebyshev.theta t ≤ -(1 - ε) * (Phi y - Phi T) := by
  rw [← intervalIntegral.integral_of_le hTy]
  have hpoint : ∀ x ∈ Set.Ioo T y,
      deriv phi x * Chebyshev.theta x ≤ (1 - ε) * (-Psi x) := by
    intro x hx
    have hx' := hx
    rw [Set.mem_Ioo] at hx'
    have hx1 : 1 < x := by linarith [hx'.1]
    have hx0 : (0 : ℝ) < x := by linarith
    have hΨ : 0 < Psi x := Psi_pos hx1
    have hθ : 1 - ε ≤ Chebyshev.theta x / x := hε x (Set.mem_Ioc.mpr ⟨hx'.1, hx'.2.le⟩)
    have heq : -Psi x / x * Chebyshev.theta x = -(Psi x * (Chebyshev.theta x / x)) := by
      field_simp
      try ring
    rw [deriv_phi_eq hx1, heq]
    have hkey := mul_le_mul_of_nonneg_left hθ hΨ.le
    linarith
  have hint1 : IntervalIntegrable (fun x => deriv phi x * Chebyshev.theta x) volume T y := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hTy]
    exact integrable_theta_phi hT hTy
  have hint2 : IntervalIntegrable (fun x => (1 - ε) * (-Psi x)) volume T y := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hTy]
    exact ((continuousOn_const.mul (continuousOn_Psi hT).neg)).integrableOn_Icc
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hTy hint1 hint2 hpoint
  have hPsiint : ∫ x in T..y, Psi x = Phi y - Phi T := by
    rw [intervalIntegral.integral_of_le hTy]
    exact integral_Psi_Ioc hT hTy
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, hPsiint] at hmono
  linarith

/-- The small piece `[2, T]` of the theta integral is bounded and nonpositive. -/
lemma integral_theta_small {T : ℝ} (hT : 2 < T) :
    -Real.log 4 * (Phi T - Phi 2) ≤ ∫ t in Set.Ioc (2 : ℝ) T, deriv phi t * Chebyshev.theta t
      ∧ ∫ t in Set.Ioc (2 : ℝ) T, deriv phi t * Chebyshev.theta t ≤ 0 := by
  have h2T : (2 : ℝ) ≤ T := by linarith
  have hT1 : (1 : ℝ) < T := by linarith
  rw [← intervalIntegral.integral_of_le h2T]
  constructor
  · have hpoint : ∀ x ∈ Set.Ioo (2 : ℝ) T,
        Real.log 4 * (-Psi x) ≤ deriv phi x * Chebyshev.theta x := by
      intro x hx
      have hx' := hx
      rw [Set.mem_Ioo] at hx'
      have hx1 : 1 < x := by linarith [hx'.1]
      have hbound := theta_phi_norm_le hx1
      rw [Real.norm_eq_abs] at hbound
      have hgoal : -(deriv phi x * Chebyshev.theta x) ≤ Real.log 4 * Psi x := by
        calc -(deriv phi x * Chebyshev.theta x) ≤ |-(deriv phi x * Chebyshev.theta x)| :=
              le_abs_self _
          _ = |deriv phi x * Chebyshev.theta x| := by rw [abs_neg]
          _ ≤ Real.log 4 * Psi x := hbound
      linarith
    have hint1 : IntervalIntegrable (fun x => deriv phi x * Chebyshev.theta x) volume 2 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le h2T]
      exact integrable_theta_phi (by linarith) h2T
    have hint2 : IntervalIntegrable (fun x => Real.log 4 * (-Psi x)) volume 2 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le h2T]
      exact ((continuousOn_const.mul (continuousOn_Psi (by linarith : (1 : ℝ) < 2)).neg)).integrableOn_Icc
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo h2T hint2 hint1 hpoint
    have hPsiint : ∫ x in (2 : ℝ)..T, Psi x = Phi T - Phi 2 := by
      rw [intervalIntegral.integral_of_le h2T]
      exact integral_Psi_Ioc (by linarith) h2T
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, hPsiint] at hmono
    linarith
  · have hpoint : ∀ x ∈ Set.Ioo (2 : ℝ) T, deriv phi x * Chebyshev.theta x ≤ 0 := by
      intro x hx
      have hx' := hx
      rw [Set.mem_Ioo] at hx'
      have hx1 : 1 < x := by linarith [hx'.1]
      have hx0 : (0 : ℝ) < x := by linarith
      have hΨ0 : 0 ≤ Chebyshev.theta x := Chebyshev.theta_nonneg x
      have hΨ : 0 < Psi x := Psi_pos hx1
      rw [deriv_phi_eq hx1]
      have hnn : (0 : ℝ) ≤ Psi x / x * Chebyshev.theta x := by positivity
      have heq2 : -Psi x / x * Chebyshev.theta x = -(Psi x / x * Chebyshev.theta x) := by ring
      rw [heq2]
      linarith
    have hint1 : IntervalIntegrable (fun x => deriv phi x * Chebyshev.theta x) volume 2 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le h2T]
      exact integrable_theta_phi (by linarith) h2T
    have hint2 : IntervalIntegrable (fun x => (0 : ℝ)) volume 2 T := intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo h2T hint1 hint2 hpoint
    rw [intervalIntegral.integral_zero] at hmono
    exact hmono

end AbelEstimates

/-! ### Abel-summation infrastructure (Chunk 3): instantiation and main theorem -/

section AbelMain

open MeasureTheory intervalIntegral

/-- Split off the prime `2` from the prime harmonic sum. -/
lemma invPrimeSum_nat_split {y : ℕ} (hy : 2 ≤ y) :
    invPrimeSumNat y = 1/2 + ∑ p ∈ (Finset.Ioc 2 y).filter Nat.Prime, (p : ℝ)⁻¹ := by
  have hset : (Finset.range (y + 1)).filter Nat.Prime
      = insert 2 ((Finset.Ioc 2 y).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
    constructor
    · rintro ⟨hp, hpr⟩
      rcases eq_or_lt_of_le hpr.two_le with h2 | h2
      · exact Or.inl h2.symm
      · exact Or.inr ⟨⟨h2, by omega⟩, hpr⟩
    · rintro (h2 | ⟨⟨h1, h2⟩, h3⟩)
      · subst h2
        exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨by omega, h3⟩
  have h2mem : (2 : ℕ) ∉ (Finset.Ioc 2 y).filter Nat.Prime := by
    simp only [Finset.mem_filter, Finset.mem_Ioc, not_and]
    intro h
    exact absurd h.1 (by norm_num : ¬ (2 < 2))
  rw [invPrimeSumNat, hset, Finset.sum_insert h2mem]
  norm_num

/-- Abel summation identity for the prime harmonic sum. -/
lemma invPrimeSum_abel {y : ℕ} (hy : 2 ≤ y) :
    invPrimeSumNat y = phi (y : ℝ) * Chebyshev.theta (y : ℝ)
      - ∫ t in Set.Ioc (2 : ℝ) (y : ℝ), deriv phi t * Chebyshev.theta t := by
  -- Abel identity applied to f = phi, c = cfun
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) (y : ℝ), DifferentiableAt ℝ phi t := by
    intro t ht
    have ht' := ht
    rw [Set.mem_Icc] at ht'
    exact (hasDerivAt_phi (by linarith [ht'.1])).differentiableAt
  have hcont : ContinuousOn (deriv phi) (Set.Icc (2 : ℝ) (y : ℝ)) := by
    have hdiv : ContinuousOn (fun t : ℝ => Psi t / t) (Set.Icc (2 : ℝ) (y : ℝ)) :=
      (continuousOn_Psi (by norm_num : (1 : ℝ) < 2)).div continuous_id.continuousOn
        (fun x hx => by
          have hx' := hx
          rw [Set.mem_Icc] at hx'
          have : (0 : ℝ) < x := by linarith [hx'.1]
          exact this.ne')
    refine hdiv.neg.congr ?_
    intro x hx
    have hx' := hx
    rw [Set.mem_Icc] at hx'
    rw [deriv_phi_eq (by linarith [hx'.1])]
    simp only [Pi.neg_apply]
    try ring
  have hint : IntegrableOn (deriv phi) (Set.Icc (2 : ℝ) (y : ℝ)) :=
    hcont.integrableOn_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul' (c := cfun) (f := phi) (n := 2) (m := y)
    hy hdiff hint
  -- left-hand side: sum over primes of `1/p`
  have hLHS : ∑ k ∈ Finset.Ioc 2 y, phi k * cfun k
      = ∑ p ∈ (Finset.Ioc 2 y).filter Nat.Prime, (p : ℝ)⁻¹ := by
    have hunfold : ∑ k ∈ Finset.Ioc 2 y, phi k * cfun k
        = ∑ k ∈ Finset.Ioc 2 y, (if k.Prime then phi k * Real.log k else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      unfold cfun
      split_ifs <;> ring
    rw [hunfold, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    have hk2 : 2 < k := (Finset.mem_Ioc.mp hk).1
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hlog : Real.log (k : ℝ) ≠ 0 := (Real.log_pos hk1).ne'
    unfold phi
    field_simp
    try ring
  -- boundary sums
  have hsum_y : ∑ k ∈ Finset.Icc 0 y, cfun k = Chebyshev.theta (y : ℝ) := by
    have hfloor : ⌊(y : ℝ)⌋₊ = y := Nat.floor_natCast y
    conv_lhs => rw [← hfloor]
    exact (csum_eq_theta (y : ℝ)).symm
  have hsum_2 : ∑ k ∈ Finset.Icc 0 2, cfun k = Real.log 2 := by
    have h : (Finset.Icc 0 2 : Finset ℕ) = {0, 1, 2} := by decide
    rw [h]
    simp [cfun, Nat.prime_two]
  have hInt : ∫ t in Set.Ioc (2 : ℝ) (y : ℝ),
        deriv phi t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, cfun k
      = ∫ t in Set.Ioc (2 : ℝ) (y : ℝ), deriv phi t * Chebyshev.theta t := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t _
    change deriv phi t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, cfun k) = deriv phi t * Chebyshev.theta t
    rw [← csum_eq_theta]
  have hphi2 : phi 2 * Real.log 2 = 1/2 := by
    unfold phi
    field_simp
    try ring
  have hkey : ∑ p ∈ (Finset.Ioc 2 y).filter Nat.Prime, (p : ℝ)⁻¹
      = phi (y : ℝ) * Chebyshev.theta (y : ℝ) - 1/2
        - ∫ t in Set.Ioc (2 : ℝ) (y : ℝ), deriv phi t * Chebyshev.theta t := by
    rw [← hLHS, habel, hsum_y, hsum_2]
    simp only [Nat.cast_ofNat]
    rw [hInt, hphi2]
    try ring_nf
  rw [invPrimeSum_nat_split hy, hkey]
  try ring

end AbelMain

/-- The full reciprocal-square sum below `y + 1` is at most `2`. -/
lemma sum_inv_sq_range (y : ℕ) :
    ∑ n ∈ Finset.range (y + 1), (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  rw [Finset.sum_range_succ']
  have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 = 0 := by norm_num
  rw [h0, add_zero]
  have key : ∀ k ≥ 1, ∑ i ∈ Finset.range k, (1 : ℝ) / (((i : ℕ) : ℝ) + 1) ^ 2
      ≤ 2 - 1 / (k : ℝ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [Finset.sum_range_succ]
      have hkpos : (0 : ℝ) < (k : ℝ) := by
        have : (1 : ℕ) ≤ k := hk
        exact_mod_cast (by omega : 0 < k)
      have hstep : (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
        have h1 : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
        have h2 : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by positivity
        rw [div_sub_div _ _ hkpos.ne' (by positivity)]
        rw [div_le_div_iff₀ h1 (by positivity)]
        nlinarith [hkpos]
      have hih := ih
      rw [show ∑ i ∈ Finset.range k, (1 : ℝ) / (((i : ℕ) : ℝ) + 1) ^ 2
          + (1 : ℝ) / ((((k : ℕ) : ℝ)) + 1) ^ 2
          = ∑ i ∈ Finset.range k, (1 : ℝ) / (((i : ℕ) : ℝ) + 1) ^ 2
            + (1 : ℝ) / ((k : ℝ) + 1) ^ 2 from by push_cast; ring_nf]
      push_cast at hih ⊢
      linarith [hih, hstep]
  have hfinal := key y hy
  have hpos : (0 : ℝ) ≤ 1 / (y : ℝ) := by positivity
  push_cast
  linarith

/-- Split `1/2 + 1/3` off the prime harmonic sum, leaving the primes `≥ 5`. -/
lemma invPrimeSum_eq_five {y : ℕ} (hy : 3 ≤ y) :
    invPrimeSumNat y = 1/2 + 1/3
      + ∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p), (p : ℝ)⁻¹ := by
  have hy2 : 2 ≤ y := by omega
  rw [invPrimeSum_nat_split hy2]
  have hset : (Finset.Ioc 2 y).filter Nat.Prime
      = insert 3 ((Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert, Finset.mem_range]
    constructor
    · rintro ⟨⟨h2, hle⟩, hpr⟩
      rcases eq_or_lt_of_le (show 3 ≤ p by omega) with hp3 | hp5
      · exact Or.inl hp3.symm
      · have hp4 : p ≠ 4 := by
          rintro rfl
          norm_num at hpr
        exact Or.inr ⟨by omega, hpr, by omega⟩
    · rintro (rfl | ⟨h1, hpr, h5⟩)
      · exact ⟨⟨by norm_num, hy⟩, Nat.prime_three⟩
      · exact ⟨⟨by omega, by omega⟩, hpr⟩
  have h3mem : (3 : ℕ) ∉ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p) := by
    simp only [Finset.mem_filter, Finset.mem_range, not_and, not_le]
    intro h
    omega
  rw [hset, Finset.sum_insert h3mem]
  push_cast
  ring

/-- If the prime harmonic sum is asymptotically `log log y` up to relative `o(1)`,
then the odd product is squeezed between two explicit powers of `log y`. -/
theorem oddProduct_bounds_of_sum_asymptotic
    (hS : ∀ᶠ y : ℕ in atTop,
      |invPrimeSumNat y - Real.log (Real.log y)| ≤ (1 / 10) * Real.log (Real.log y)) :
    ∃ X : ℕ, ∀ y ≥ X,
      Real.exp (-18) * (Real.log y) ^ ((-2.2 : ℝ)) ≤ oddProduct y ∧
        oddProduct y ≤ (Real.log y) ^ ((-1.7 : ℝ)) := by
  -- eventually: hypothesis, `3 ≤ y`, and a huge `log log y`
  have hLbig : ∀ᶠ y : ℕ in atTop,
      (1000 : ℝ) ≤ Real.log (Real.log (y : ℝ)) := by
    refine eventually_atTop.2
      ⟨⌈Real.exp (Real.exp 1000)⌉₊ + 2, fun y hy => ?_⟩
    have hyK : ⌈Real.exp (Real.exp 1000)⌉₊ ≤ y := by omega
    have hyE : Real.exp (Real.exp 1000) ≤ (y : ℝ) := by
      have h1 : Real.exp (Real.exp 1000) ≤ (⌈Real.exp (Real.exp 1000)⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h2 : ((⌈Real.exp (Real.exp 1000)⌉₊ : ℕ) : ℝ) ≤ (y : ℝ) := by
        exact_mod_cast hyK
      linarith
    have hlogEK : Real.exp 1000 ≤ Real.log (y : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos (Real.exp 1000)) hyE
      rwa [Real.log_exp] at h
    have h := Real.log_le_log (Real.exp_pos 1000) hlogEK
    rwa [Real.log_exp] at h
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hS.and (hLbig.and (eventually_ge_atTop 5)))
  refine ⟨X, fun y hy => ?_⟩
  obtain ⟨hSy, hLy, hy5⟩ := hX y hy
  have hy3 : 3 ≤ y := by omega
  set L : ℝ := Real.log (Real.log (y : ℝ)) with hLdef
  -- hypothesis consequences
  have habs := abs_le.mp hSy
  have hS_low : (1 - 1/10) * L ≤ invPrimeSumNat y := by
    have h := habs.1
    rw [hLdef]
    linarith
  have hS_up : invPrimeSumNat y ≤ (1 + 1/10) * L := by
    have h := habs.2
    rw [hLdef]
    linarith
  -- square sum bound
  have hsq : ∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
      (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 := by
    refine le_trans ?_ (sum_inv_sq_range y)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p _ _ => by positivity)
  -- log of the product
  have hprod_pos : 0 < oddProduct y := by
    apply Finset.prod_pos
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.2
    have h : (2 : ℝ) / (p : ℝ) ≤ 2 / 5 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp5
    linarith
  have hlog : Real.log (oddProduct y)
      = ∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
          Real.log (1 - 2 / (p : ℝ)) := by
    rw [oddProduct, Real.log_prod]
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.2
    have h2p : (2 : ℝ) / (p : ℝ) ≤ 2 / 5 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp5
    have : (1 : ℝ) - 2 / (p : ℝ) ≥ 3/5 := by linarith
    exact ne_of_gt (by linarith)
  -- per-term bounds summed
  have hterm_low : ∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
        (-(2 / (p : ℝ)) - 8 / (p : ℝ) ^ 2)
      ≤ Real.log (oddProduct y) := by
    rw [hlog]
    apply Finset.sum_le_sum
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact (log_one_sub_two_div_bounds hp.2.1 hp.2.2).1
  have hterm_up : Real.log (oddProduct y)
      ≤ ∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
          (-(2 / (p : ℝ))) := by
    rw [hlog]
    apply Finset.sum_le_sum
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact (log_one_sub_two_div_bounds hp.2.1 hp.2.2).2
  have hsum_eq : ∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
        (-(2 / (p : ℝ)) - 8 / (p : ℝ) ^ 2)
      = -2 * (∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
            (p : ℝ)⁻¹)
        - 8 * (∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
            (1 : ℝ) / (p : ℝ) ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro p _
      ring
    · apply Finset.sum_congr rfl
      intro p _
      ring
  have hsum_eq2 : ∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
        (-(2 / (p : ℝ)))
      = -2 * (∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
            (p : ℝ)⁻¹) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  -- final log bounds (in terms of the explicit sum `S5`)
  have hlog_low : -2 * (∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
        (p : ℝ)⁻¹) - 16 ≤ Real.log (oddProduct y) := by
    have h1 : -2 * (∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
          (p : ℝ)⁻¹)
        - 8 * (∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
            (1 : ℝ) / (p : ℝ) ^ 2) ≤ Real.log (oddProduct y) :=
      hsum_eq.ge.trans hterm_low
    have h8 : 8 * (∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
        (1 : ℝ) / (p : ℝ) ^ 2) ≤ 16 := by linarith [hsq]
    linarith [h1]
  have hlog_up : Real.log (oddProduct y)
      ≤ -2 * (∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
            (p : ℝ)⁻¹) :=
    hterm_up.trans hsum_eq2.le
  -- the explicit sum in terms of the harmonic sum
  have hS5 : (∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
        (p : ℝ)⁻¹) = invPrimeSumNat y - (1/2 + 1/3) := by
    linarith [invPrimeSum_eq_five hy3]
  -- logarithms of the two target powers
  have hlogy : 0 < Real.log (y : ℝ) := by
    have hy1 : (1 : ℝ) < (y : ℝ) := by
      have : (5 : ℕ) ≤ y := hy5
      have : (1 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 1 < y)
      exact this
    exact Real.log_pos hy1
  have hrpow1 : (Real.log (y : ℝ)) ^ ((-2.2 : ℝ))
      = Real.exp ((-2.2) * L) := by
    rw [Real.rpow_def_of_pos hlogy]
    congr 1
    rw [hLdef]
    ring
  have hrpow2 : (Real.log (y : ℝ)) ^ ((-1.7 : ℝ))
      = Real.exp ((-1.7) * L) := by
    rw [Real.rpow_def_of_pos hlogy]
    congr 1
    rw [hLdef]
    ring
  constructor
  · -- lower bound
    rw [hrpow1]
    have h1 : Real.exp (-18 + (-2.2) * L) ≤ oddProduct y := by
      rw [← Real.exp_log hprod_pos]
      apply Real.exp_le_exp.mpr
      linarith [hlog_low, hS_up, hS5]
    calc Real.exp (-18) * Real.exp ((-2.2) * L) = Real.exp (-18 + (-2.2) * L) := by
          rw [Real.exp_add]
      _ ≤ oddProduct y := h1
  · -- upper bound
    rw [hrpow2]
    rw [← Real.exp_log hprod_pos]
    apply Real.exp_le_exp.mpr
    linarith [hlog_up, hS_low, hS5, hLy]

open MeasureTheory intervalIntegral in
/-- The Abel-summation brick: relative-`o(1)` asymptotics of the prime harmonic sum,
via Abel summation against `Chebyshev.theta` and PNT in theta form. -/
theorem invPrimeSum_asymptotic :
    ∀ᶠ y : ℕ in atTop,
      |invPrimeSumNat y - Real.log (Real.log y)| ≤ (1 / 10) * Real.log (Real.log y) := by
  -- eventual absolute PNT bound
  have hPNT : ∀ᶠ t : ℝ in atTop, |Chebyshev.theta t / t - 1| ≤ (1/100 : ℝ) := by
    have hε : (0 : ℝ) < 1/100 := by norm_num
    have hball := Chebyshev.tendsto_theta_div_atTop.eventually
      (Metric.closedBall_mem_nhds (1 : ℝ) hε)
    filter_upwards [hball] with t ht
    rwa [Real.dist_eq] at ht
  obtain ⟨t0, ht0⟩ := eventually_atTop.1 (hPNT.and (eventually_gt_atTop (1 : ℝ)))
  set T : ℝ := max t0 100
  have hT0 : t0 ≤ T := le_max_left _ _
  have hT2 : (2 : ℝ) < T := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hT1 : (1 : ℝ) < T := by linarith
  set K : ℝ := max 1000 (100 * (Real.log 4 * (Phi T - Phi 2) + |Phi T| + 4)) with hK
  refine eventually_atTop.2 ⟨⌈Real.exp (Real.exp K)⌉₊ + ⌈T⌉₊ + 2, fun y hy => ?_⟩
  have hyK : ⌈Real.exp (Real.exp K)⌉₊ ≤ y := by omega
  have hyTceil : ⌈T⌉₊ ≤ y := by omega
  have hyT : T ≤ (y : ℝ) := by
    have h1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
    have h2 : ((⌈T⌉₊ : ℕ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast hyTceil
    linarith
  have hyE : Real.exp (Real.exp K) ≤ (y : ℝ) := by
    have h1 : Real.exp (Real.exp K) ≤ (⌈Real.exp (Real.exp K)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp (Real.exp K)⌉₊ : ℕ) : ℝ) ≤ (y : ℝ) := by
      exact_mod_cast hyK
    linarith
  have hy1 : (1 : ℝ) < (y : ℝ) := by linarith
  have hy2 : 2 ≤ y := by
    have h : (2 : ℝ) < (y : ℝ) := by linarith
    exact_mod_cast (by omega : 2 ≤ y)
  have hy2R : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy2
  have hlogEK : Real.exp K ≤ Real.log (y : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos (Real.exp K)) hyE
    rwa [Real.log_exp] at h
  have hlogy1 : (1 : ℝ) ≤ Real.log (y : ℝ) := by
    have h1 : K ≤ Real.exp K := by
      have := Real.add_one_le_exp K
      linarith
    have h2 : (1 : ℝ) ≤ K := le_trans (by norm_num) (le_max_left _ _)
    linarith
  have hlogyp : (0 : ℝ) < Real.log (y : ℝ) := by linarith
  have hLK : K ≤ Real.log (Real.log (y : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos K) hlogEK
    rwa [Real.log_exp] at h
  have hL1000 : (1000 : ℝ) ≤ Real.log (Real.log (y : ℝ)) :=
    le_trans (le_max_left _ _) hLK
  -- PNT bounds
  have hεP : ∀ t ∈ Set.Ioc T (y : ℝ), |Chebyshev.theta t / t - 1| ≤ (1/100 : ℝ) := by
    intro t ht
    exact (ht0 t (le_trans hT0 ht.1.le)).1
  have hlow : ∀ t ∈ Set.Ioc T (y : ℝ), 1 - 1/100 ≤ Chebyshev.theta t / t := by
    intro t ht
    have h := (abs_le.mp (hεP t ht)).1
    linarith
  have hup : ∀ t ∈ Set.Ioc T (y : ℝ), Chebyshev.theta t / t ≤ 1 + 1/100 := by
    intro t ht
    have h := (abs_le.mp (hεP t ht)).2
    linarith
  have hεy : |Chebyshev.theta (y : ℝ) / (y : ℝ) - 1| ≤ (1/100 : ℝ) :=
    (ht0 (y : ℝ) (le_trans hT0 hyT)).1
  -- integral estimates
  have hbig := integral_theta_lower hT1 hyT hup
  have hbig' := integral_theta_upper hT1 hyT hlow
  have hsmall := integral_theta_small hT2
  have h2yT : (2 : ℝ) ≤ T := by linarith
  have hsplit : ∫ t in Set.Ioc (2 : ℝ) (y : ℝ), deriv phi t * Chebyshev.theta t
      = (∫ t in Set.Ioc (2 : ℝ) T, deriv phi t * Chebyshev.theta t)
        + ∫ t in Set.Ioc T (y : ℝ), deriv phi t * Chebyshev.theta t := by
    rw [← intervalIntegral.integral_of_le hy2R, ← intervalIntegral.integral_of_le h2yT,
      ← intervalIntegral.integral_of_le hyT]
    have hi1 : IntervalIntegrable (fun t => deriv phi t * Chebyshev.theta t) volume 2 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le h2yT]
      exact integrable_theta_phi (by linarith) h2yT
    have hi2 : IntervalIntegrable (fun t => deriv phi t * Chebyshev.theta t) volume T (y : ℝ) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hyT]
      exact integrable_theta_phi hT1 hyT
    exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hS : invPrimeSumNat y = phi (y : ℝ) * Chebyshev.theta (y : ℝ)
      - ((∫ t in Set.Ioc (2 : ℝ) T, deriv phi t * Chebyshev.theta t)
        + ∫ t in Set.Ioc T (y : ℝ), deriv phi t * Chebyshev.theta t) := by
    rw [invPrimeSum_abel hy2, hsplit]
  -- boundary term
  have hpq_eq : phi (y : ℝ) * Chebyshev.theta (y : ℝ)
      = (Chebyshev.theta (y : ℝ) / (y : ℝ)) / Real.log (y : ℝ) := by
    unfold phi
    field_simp
  have hεy1 : 1 - (1/100 : ℝ) ≤ Chebyshev.theta (y : ℝ) / (y : ℝ) := by
    have h := (abs_le.mp hεy).1
    linarith
  have hεy2 : Chebyshev.theta (y : ℝ) / (y : ℝ) ≤ 1 + (1/100 : ℝ) := by
    have h := (abs_le.mp hεy).2
    linarith
  have hpq_low' : (1 - 1/100) * (Real.log (y : ℝ))⁻¹
      ≤ phi (y : ℝ) * Chebyshev.theta (y : ℝ) := by
    rw [hpq_eq]
    simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hεy1 (inv_nonneg.mpr hlogyp.le)
  have hpq_up' : phi (y : ℝ) * Chebyshev.theta (y : ℝ)
      ≤ (1 + 1/100) * (Real.log (y : ℝ))⁻¹ := by
    rw [hpq_eq]
    simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hεy2 (inv_nonneg.mpr hlogyp.le)
  -- nonnegative pieces and constant extraction
  have hA0 : 0 ≤ Phi (y : ℝ) - Phi T := by
    have he : Phi (y : ℝ) - Phi T = ∫ t in Set.Ioc T (y : ℝ), Psi t :=
      (integral_Psi_Ioc hT1 hyT).symm
    rw [he]
    apply MeasureTheory.setIntegral_nonneg measurableSet_Ioc
    intro t ht
    exact (Psi_pos (by linarith [ht.1])).le
  have hB0 : 0 ≤ Real.log 4 * (Phi T - Phi 2) := by
    have he : Phi T - Phi 2 = ∫ t in Set.Ioc (2 : ℝ) T, Psi t :=
      (integral_Psi_Ioc (by norm_num : (1 : ℝ) < 2) h2yT).symm
    have h4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    have hnn : 0 ≤ ∫ t in Set.Ioc (2 : ℝ) T, Psi t := by
      apply MeasureTheory.setIntegral_nonneg measurableSet_Ioc
      intro t ht
      exact (Psi_pos (by linarith [ht.1])).le
    rw [he]
    exact mul_nonneg h4.le hnn
  have hPhiY : Phi (y : ℝ)
      = Real.log (Real.log (y : ℝ)) - (Real.log (y : ℝ))⁻¹ := by
    unfold Phi
    rw [one_div]
  have hK2 : 100 * (Real.log 4 * (Phi T - Phi 2) + |Phi T| + 4) ≤ K := le_max_right _ _
  have hΦTK : |Phi T| ≤ K / 100 := by
    linarith [hK2, hB0, abs_nonneg (Phi T)]
  have hBK : Real.log 4 * (Phi T - Phi 2) ≤ K / 100 := by
    linarith [hK2, abs_nonneg (Phi T)]
  -- upper squeeze
  have hub1 : invPrimeSumNat y ≤ (1 + 1/100) * (Real.log (y : ℝ))⁻¹
      + Real.log 4 * (Phi T - Phi 2) + (1 + 1/100) * (Phi (y : ℝ) - Phi T) := by
    linarith [hS, hpq_up', hsmall.1, hsmall.2, hbig]
  have hub2 : (1 + 1/100) * (Real.log (y : ℝ))⁻¹
      + Real.log 4 * (Phi T - Phi 2) + (1 + 1/100) * (Phi (y : ℝ) - Phi T)
      ≤ (1 + 1/100) * Real.log (Real.log (y : ℝ))
        + Real.log 4 * (Phi T - Phi 2) + (1 + 1/100) * |Phi T| := by
    have h2 : (1 + 1/100) * (-(Phi T)) ≤ (1 + 1/100) * |Phi T| := by
      nlinarith [neg_le_abs (Phi T)]
    rw [hPhiY]
    linarith [h2]
  have hub3 : (1 + 1/100) * Real.log (Real.log (y : ℝ))
      + Real.log 4 * (Phi T - Phi 2) + (1 + 1/100) * |Phi T|
      ≤ (11/10) * Real.log (Real.log (y : ℝ)) := by
    linarith [hBK, hΦTK, hLK]
  -- lower squeeze
  have hlb1 : (1 - 1/100) * (Real.log (y : ℝ))⁻¹
      - Real.log 4 * (Phi T - Phi 2) + (1 - 1/100) * (Phi (y : ℝ) - Phi T)
      ≤ invPrimeSumNat y := by
    linarith [hS, hpq_low', hsmall.1, hbig']
  have hlb2 : (1 - 1/100) * Real.log (Real.log (y : ℝ))
      - Real.log 4 * (Phi T - Phi 2) - (1 - 1/100) * |Phi T|
      ≤ (1 - 1/100) * (Real.log (y : ℝ))⁻¹
        - Real.log 4 * (Phi T - Phi 2) + (1 - 1/100) * (Phi (y : ℝ) - Phi T) := by
    have h2 : (1 - 1/100) * Phi T ≤ (1 - 1/100) * |Phi T| := by
      nlinarith [le_abs_self (Phi T)]
    rw [hPhiY]
    linarith [h2]
  have hlb3 : (9/10) * Real.log (Real.log (y : ℝ))
      ≤ (1 - 1/100) * Real.log (Real.log (y : ℝ))
        - Real.log 4 * (Phi T - Phi 2) - (1 - 1/100) * |Phi T| := by
    linarith [hBK, hΦTK, hLK]
  have hubf : invPrimeSumNat y - Real.log (Real.log (y : ℝ))
      ≤ (1/10) * Real.log (Real.log (y : ℝ)) := by
    linarith [hub1, hub2, hub3]
  have hlbf : -((1/10) * Real.log (Real.log (y : ℝ)))
      ≤ invPrimeSumNat y - Real.log (Real.log (y : ℝ)) := by
    linarith [hlb1, hlb2, hlb3]
  exact abs_le.mpr ⟨hlbf, hubf⟩
end Conjectures.Goldbach.PrimeHarmonicAsymptotic_aux

namespace Conjectures.Goldbach

open Filter

/-- Root theorem of the module: the relative asymptotic of the prime harmonic
sum together with the two-sided product window for `prod (1 - 2/p)`. -/
theorem PrimeHarmonicAsymptotic :
    ((∀ᶠ y : ℕ in atTop,
        |PrimeHarmonicAsymptotic_aux.invPrimeSumNat y - Real.log (Real.log y)|
          ≤ (1 / 10) * Real.log (Real.log y)))
      ∧ (∃ X : ℕ, ∀ y ≥ X,
          Real.exp (-18) * (Real.log y) ^ ((-2.2 : ℝ))
              ≤ PrimeHarmonicAsymptotic_aux.oddProduct y
            ∧ PrimeHarmonicAsymptotic_aux.oddProduct y
                ≤ (Real.log y) ^ ((-1.7 : ℝ))) :=
  ⟨PrimeHarmonicAsymptotic_aux.invPrimeSum_asymptotic,
    PrimeHarmonicAsymptotic_aux.oddProduct_bounds_of_sum_asymptotic
      PrimeHarmonicAsymptotic_aux.invPrimeSum_asymptotic⟩

end Conjectures.Goldbach
