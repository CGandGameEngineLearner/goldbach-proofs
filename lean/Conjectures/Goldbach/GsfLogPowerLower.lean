import Mathlib

/-!
# Sharp lower bounds for the odd-squarefree sieve weight sum

Tool module derived from verified work on the movan.tech Goldbach desk
(derivation session 2026-11-30). All contents depend only on `Mathlib`.

The module proves, unconditionally, that the weighted odd-squarefree divisor
sum `Gsf z = sum_{k <= z, k odd squarefree} prod_{p | k} 2/(p-2)` dominates
any fixed power of `log z` strictly below the second:

* `Conjectures.Goldbach.GsfLogPowerLower`: for every `eta > 0` there are
  `c > 0` and a threshold `Z` with `c * (log z)^(2 - eta) <= Gsf z` for all
  `z >= Z`; the concrete instance `eta = 3/10` (exponent `1.7`) is included.

The proof is elementary and unconditional. It routes through:

* the log-moment identities of the weighted divisor measure (which is a
  product of independent Bernoulli variables with exact weights
  `g_p/(1+g_p) = 2/p`), giving `sum g(d) log d = Pi * E` and
  `sum g(d) (log d)^2 = Pi * (E^2 + V)`;
* discrete Abel summation against `Chebyshev.theta` for the estimates
  `E <= 4 log y` and `V <= 4 (log y)^2`, and a parametric relative
  asymptotic of the prime harmonic sum (`invPrimeSum_asymptotic_eps`);
* a variance identity plus Chebyshev's inequality, bounding the mass of
  divisors beyond `y^t` by `Pi / 8` (with `t >= 10`);
* the parametric two-sided product window for `prod (1 - 2/p)` and the
  assembly at `y = floor of a fourth root of z`.

中文说明：本模块无条件证明「奇无平方加权除子和 Gsf 支配任意低于二次的
log 幂」——对任意 η > 0，存在 c > 0 使 c·(log z)^{2−η} ≤ Gsf z 最终成立。
证明走「除子测度 = 独立 Bernoulli」的二阶矩路线，经离散 Abel 求和、Chebyshev
不等式与参数化乘积窗组装，仅依赖 Mathlib。

## Main results
- `Conjectures.Goldbach.GsfLogPowerLower`
-/

namespace Conjectures.Goldbach.GsfLogPowerLower_aux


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

namespace SieveG

/-- The local weight `g(k) = ∏_{p | k} 2/(p-2)`. -/
noncomputable def gval (k : ℕ) : ℝ :=
  ∏ p ∈ k.primeFactors, (2 : ℝ) / ((p : ℝ) - 2)

/-- The weighted odd-squarefree sum over `k ≤ z`. -/
noncomputable def Gsf (z : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range (z + 1)).filter (fun k => 0 < k ∧ Squarefree k ∧ k % 2 = 1),
    gval k

/-- Odd primes between `5` and `y`. -/
noncomputable def bigPrimes (y : ℕ) : Finset ℕ :=
  (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p)

lemma gval_one : gval 1 = 1 := by
  simp [gval]

lemma gval_mul_of_coprime {m n : ℕ} (hmn : Nat.Coprime m n) :
    gval (m * n) = gval m * gval n := by
  unfold gval
  rw [hmn.primeFactors_mul]
  exact Finset.prod_union hmn.disjoint_primeFactors

lemma gval_prime {p : ℕ} (hp : p.Prime) :
    gval p = 2 / ((p : ℝ) - 2) := by
  unfold gval
  rw [hp.primeFactors]
  simp

lemma gval_nonneg (k : ℕ) : 0 ≤ gval k := by
  unfold gval
  apply Finset.prod_nonneg
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
  apply div_nonneg (by norm_num)
  linarith

/-- Rankin tail bound: the divisors exceeding `z` contribute at most `z⁻¹` times
the `d`-weighted divisor sum. -/
lemma rankin_tail (Py z : ℕ) (hz : 0 < z) :
    ∑ d ∈ Py.divisors.filter (fun d => z < d), gval d
      ≤ (z : ℝ)⁻¹ * ∑ d ∈ Py.divisors, (d : ℝ) * gval d := by
  rw [Finset.mul_sum]
  have h1 : ∑ d ∈ Py.divisors.filter (fun d => z < d), gval d
      ≤ ∑ d ∈ Py.divisors.filter (fun d => z < d),
          (z : ℝ)⁻¹ * ((d : ℝ) * gval d) := by
    apply Finset.sum_le_sum
    intro d hd
    simp only [Finset.mem_filter] at hd
    have hzd : (z : ℝ) < (d : ℝ) := by exact_mod_cast hd.2
    have hz0 : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
    have hg : 0 ≤ gval d := gval_nonneg d
    have hinv : (1 : ℝ) ≤ (d : ℝ) * (z : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hz0]
      linarith
    calc gval d = 1 * gval d := (one_mul _).symm
      _ ≤ ((d : ℝ) * (z : ℝ)⁻¹) * gval d := mul_le_mul_of_nonneg_right hinv hg
      _ = (z : ℝ)⁻¹ * ((d : ℝ) * gval d) := by ring
  refine h1.trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro d _ _
  have hg : 0 ≤ gval d := gval_nonneg d
  positivity

/-- Prime split of a divisor sum: for a prime `q` coprime to `P`,
`Σ_{d | qP} f d = Σ_{a | q} Σ_{b | P} f (a·b)`. -/
lemma sum_divisors_mul_prime {q P : ℕ} (hq : q.Prime) (hqP : q.Coprime P) (f : ℕ → ℝ) :
    ∑ d ∈ (q * P).divisors, f d
      = ∑ a ∈ q.divisors, ∑ b ∈ P.divisors, f (a * b) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_right] at hqP
    exact hq.ne_one hqP
  have hqP' : ¬ q ∣ P := (hq.coprime_iff_not_dvd).mp hqP
  have hset : (q * P).divisors = P.divisors ∪ P.divisors.image (fun b => q * b) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hdvd, _⟩
      by_cases hqd : q ∣ d
      · obtain ⟨b, rfl⟩ := hqd
        have hb : b ∣ P := (Nat.mul_dvd_mul_iff_left hq.pos).mp hdvd
        exact Or.inr ⟨b, ⟨hb, hP0⟩, rfl⟩
      · left
        refine ⟨?_, hP0⟩
        have hcopqd : q.Coprime d := (hq.coprime_iff_not_dvd).mpr hqd
        have h : d ∣ P * q := by rw [mul_comm P q]; exact hdvd
        exact hcopqd.symm.dvd_of_dvd_mul_right h
    · rintro (⟨hdvd, _⟩ | ⟨b, ⟨hbP, _⟩, rfl⟩)
      · exact ⟨hdvd.trans (dvd_mul_left P q), mul_ne_zero hq0 hP0⟩
      · exact ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mpr hbP, mul_ne_zero hq0 hP0⟩
  have hdisj : Disjoint P.divisors (P.divisors.image (fun b => q * b)) := by
    rw [Finset.disjoint_left]
    intro b hb hb'
    obtain ⟨b', hb'P, hbb'⟩ := Finset.mem_image.mp hb'
    have hbP : b ∣ P := (Nat.mem_divisors.mp hb).1
    have hqb : q ∣ b := hbb'.symm ▸ dvd_mul_right q b'
    exact hqP' (hqb.trans hbP)
  rw [hset, Finset.sum_union hdisj, Finset.sum_image]
  · rw [hq.divisors]
    rw [Finset.sum_insert (by simpa using hq.ne_one.symm), Finset.sum_singleton]
    simp only [one_mul]
  · intro a _ b _ hab
    exact Nat.mul_left_cancel hq.pos hab

/-- Euler product identity for `gval` over divisors of a product of distinct primes. -/
lemma euler_sum_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∑ d ∈ (∏ p ∈ s, p).divisors, gval d
      = ∏ p ∈ s, (1 + 2 / ((p : ℝ) - 2)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Nat.divisors_one, Finset.sum_singleton]
    exact gval_one
  | insert q s hq ih =>
    have hqs : q.Prime := hs q (Finset.mem_insert_self q s)
    have hss : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hP0 : ∏ p ∈ s, p ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      exact (hss p hp).ne_zero
    have hcop : q.Coprime (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes hqs (hss p hp)).mpr (by
        intro h
        exact hq (h ▸ hp))
    rw [Finset.prod_insert hq, sum_divisors_mul_prime hqs hcop]
    have h1 : ∑ b ∈ (∏ p ∈ s, p).divisors, gval (1 * b)
        = ∑ b ∈ (∏ p ∈ s, p).divisors, gval b := by
      apply Finset.sum_congr rfl
      intro b _
      rw [one_mul]
    have h2 : ∑ b ∈ (∏ p ∈ s, p).divisors, gval (q * b)
        = gval q * ∑ b ∈ (∏ p ∈ s, p).divisors, gval b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      rw [gval_mul_of_coprime (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hb))]
    rw [hqs.divisors,
      Finset.sum_insert (by simpa using hqs.ne_one.symm), Finset.sum_singleton]
    rw [h1, h2, ih hss, Finset.prod_insert hq, gval_prime hqs]
    ring

/-- Euler product identity for the `d`-weighted sum. -/
lemma euler_sum_prod_mul (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∑ d ∈ (∏ p ∈ s, p).divisors, (d : ℝ) * gval d
      = ∏ p ∈ s, (1 + (p : ℝ) * (2 / ((p : ℝ) - 2))) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Nat.divisors_one, Finset.sum_singleton]
    norm_num [gval_one]
  | insert q s hq ih =>
    have hqs : q.Prime := hs q (Finset.mem_insert_self q s)
    have hss : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hP0 : ∏ p ∈ s, p ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      exact (hss p hp).ne_zero
    have hcop : q.Coprime (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes hqs (hss p hp)).mpr (by
        intro h
        exact hq (h ▸ hp))
    rw [Finset.prod_insert hq,
      sum_divisors_mul_prime hqs hcop (fun d => (d : ℝ) * gval d)]
    have h1 : ∑ b ∈ (∏ p ∈ s, p).divisors, (((1 * b : ℕ)) : ℝ) * gval (1 * b)
        = ∑ b ∈ (∏ p ∈ s, p).divisors, (b : ℝ) * gval b := by
      apply Finset.sum_congr rfl
      intro b _
      rw [one_mul]
    have h2 : ∑ b ∈ (∏ p ∈ s, p).divisors, (((q * b : ℕ)) : ℝ) * gval (q * b)
        = ((q : ℝ) * gval q) * ∑ b ∈ (∏ p ∈ s, p).divisors,
            (b : ℝ) * gval b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      rw [gval_mul_of_coprime (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hb)),
        Nat.cast_mul]
      ring
    rw [hqs.divisors,
      Finset.sum_insert (by simpa using hqs.ne_one.symm), Finset.sum_singleton]
    rw [h1, h2, ih hss, Finset.prod_insert hq, gval_prime hqs]
    ring

lemma prod_primes_squarefree (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) :=
  squarefree_prod_of_pairwise_isCoprime
    (fun _ hp _ hq hpq => Nat.coprime_iff_isRelPrime.mp <|
      (Nat.coprime_primes (hs _ hp) (hs _ hq)).mpr hpq)
    fun _ hp => (hs _ hp).prime.squarefree

lemma two_not_dvd_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (h2 : ∀ p ∈ s, p ≠ 2) : ¬ (2 ∣ ∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    have hss : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hq2 : q ≠ 2 := h2 q (Finset.mem_insert_self q s)
    rw [Finset.prod_insert hq]
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with h' | h'
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two
        (hs q (Finset.mem_insert_self q s))).mp h').symm
    · exact ih hss (fun p hp => h2 p (Finset.mem_insert_of_mem hp)) h' 

lemma bigPrimes_prime (y : ℕ) : ∀ p ∈ bigPrimes y, p.Prime := by
  intro p hp
  simp only [bigPrimes, Finset.mem_filter, Finset.mem_range] at hp
  exact hp.2.1

lemma bigPrimes_ne_two (y : ℕ) : ∀ p ∈ bigPrimes y, p ≠ 2 := by
  intro p hp
  simp only [bigPrimes, Finset.mem_filter, Finset.mem_range] at hp
  omega

lemma bigPrimes_prod_ne_zero (y : ℕ) : ∏ p ∈ bigPrimes y, p ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact (bigPrimes_prime y p hp).ne_zero

/-- Any divisor of the big-prime product below `z` is counted by `Gsf z`. -/
lemma Gsf_ge_divisor_partial (z y : ℕ) :
    ∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors.filter (fun d => d ≤ z), gval d
      ≤ Gsf z := by
  unfold Gsf
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdvd, _⟩, hdz⟩ := hd
    have hPsf : Squarefree (∏ p ∈ bigPrimes y, p) :=
      prod_primes_squarefree _ (bigPrimes_prime y)
    have hPodd : ¬ (2 ∣ ∏ p ∈ bigPrimes y, p) :=
      two_not_dvd_prod_primes _ (bigPrimes_prime y) (bigPrimes_ne_two y)
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero (bigPrimes_prod_ne_zero y))
    refine ⟨?_, hd0, ?_, ?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hdz)
    · exact hPsf.squarefree_of_dvd hdvd
    · rcases Nat.mod_two_eq_zero_or_one d with h | h
      · exact absurd (Nat.dvd_of_mod_eq_zero h |>.trans hdvd) hPodd
      · exact h
  · intro d _ _
    exact gval_nonneg d


-- § Assembly: unconditional lower bound for `Gsf` (Rankin-tail strength)

lemma bigPrimes_five (y : ℕ) : ∀ p ∈ bigPrimes y, 5 ≤ p := by
  intro p hp
  simp only [bigPrimes, Finset.mem_filter, Finset.mem_range] at hp
  exact hp.2.2

lemma two_lt_of_five {p : ℕ} (h5 : 5 ≤ p) : (2 : ℝ) < (p : ℝ) := by
  have h : (2 : ℕ) < p := by omega
  exact_mod_cast h

/-- Pointwise reciprocal identity for the local density factor. -/
lemma one_add_gval_eq_inv (p : ℕ) (hp : Nat.Prime p) (h5 : 5 ≤ p) :
    (1 + 2 / ((p : ℝ) - 2)) = (1 - 2 / (p : ℝ))⁻¹ := by
  have h2p := two_lt_of_five h5
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have h2ne : (p : ℝ) - 2 ≠ 0 := by
    have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    exact ne_of_gt this
  have hL : (1 : ℝ) + 2 / ((p : ℝ) - 2) = (p : ℝ) / ((p : ℝ) - 2) := by
    field_simp
    try ring
  have hR : (1 : ℝ) - 2 / (p : ℝ) = ((p : ℝ) - 2) / (p : ℝ) := by
    field_simp
    try ring
  rw [hL, hR, inv_div]

lemma oddProduct_eq_prod (y : ℕ) :
    oddProduct y = ∏ p ∈ bigPrimes y, (1 - 2 / (p : ℝ)) := by
  simp [oddProduct, bigPrimes]

lemma prod_one_add_gval_eq_inv_oddProduct (y : ℕ) :
    ∏ p ∈ bigPrimes y, (1 + 2 / ((p : ℝ) - 2)) = (oddProduct y)⁻¹ := by
  have h : (∏ p ∈ bigPrimes y, (1 + 2 / ((p : ℝ) - 2)))
      = ∏ p ∈ bigPrimes y, (1 - 2 / (p : ℝ))⁻¹ := by
    apply Finset.prod_congr rfl
    intro p hp
    exact one_add_gval_eq_inv p (bigPrimes_prime y p hp) (bigPrimes_five y p hp)
  rw [h, Finset.prod_inv_distrib, ← oddProduct_eq_prod]

lemma card_bigPrimes_le (y : ℕ) : (bigPrimes y).card ≤ y + 1 := by
  calc (bigPrimes y).card ≤ (Finset.range (y + 1)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = y + 1 := Finset.card_range (y + 1)

lemma divisor_sum_eq (y : ℕ) :
    ∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors, gval d = (oddProduct y)⁻¹ :=
  (euler_sum_prod (bigPrimes y) (bigPrimes_prime y)).trans
    (prod_one_add_gval_eq_inv_oddProduct y)

/-- Crude Rankin tail: the mass of divisors of the big-prime product beyond
`z` is at most `z⁻¹ · 3^(y+1) · (oddProduct y)⁻¹`. -/
lemma tail_le_three_pow (y z : ℕ) (hz : 0 < z) :
    ∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors.filter (fun d => z < d), gval d
      ≤ (z : ℝ)⁻¹ * (3 : ℝ) ^ (y + 1) * (oddProduct y)⁻¹ := by
  have hzR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  refine (rankin_tail (∏ p ∈ bigPrimes y, p) z hz).trans ?_
  have hper : ∀ p ∈ bigPrimes y, (1 + (p : ℝ) * (2 / ((p : ℝ) - 2)))
      ≤ 3 * (1 - 2 / (p : ℝ))⁻¹ := by
    intro p hp
    have hpp := bigPrimes_prime y p hp
    have h5 := bigPrimes_five y p hp
    rw [← one_add_gval_eq_inv p hpp h5]
    have h2p := two_lt_of_five h5
    have h2pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have hL : (1 : ℝ) + (p : ℝ) * (2 / ((p : ℝ) - 2))
        = (3 * (p : ℝ) - 2) / ((p : ℝ) - 2) := by
      field_simp
      try ring
    have hR : 3 * (1 + 2 / ((p : ℝ) - 2)) = 3 * (p : ℝ) / ((p : ℝ) - 2) := by
      have h1 : (1 : ℝ) + 2 / ((p : ℝ) - 2) = (p : ℝ) / ((p : ℝ) - 2) := by
        field_simp
        try ring
      rw [h1]
      ring
    rw [hL, hR]
    rw [div_le_div_iff_of_pos_right h2pos]
    linarith
  have hprod : ∏ p ∈ bigPrimes y, (1 + (p : ℝ) * (2 / ((p : ℝ) - 2)))
      ≤ ∏ p ∈ bigPrimes y, 3 * (1 - 2 / (p : ℝ))⁻¹ := by
    apply Finset.prod_le_prod₀
    · intro p hp
      have h2p := two_lt_of_five (bigPrimes_five y p hp)
      have hd : (0 : ℝ) < 2 / ((p : ℝ) - 2) := by
        apply div_pos (by norm_num)
        linarith
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
      have hm : (0 : ℝ) ≤ (p : ℝ) * (2 / ((p : ℝ) - 2)) :=
        mul_nonneg hp0.le hd.le
      linarith
    · exact hper
  have hsplit : ∏ p ∈ bigPrimes y, 3 * (1 - 2 / (p : ℝ))⁻¹
      = (3 : ℝ) ^ (bigPrimes y).card * (oddProduct y)⁻¹ := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    rw [Finset.prod_inv_distrib, ← oddProduct_eq_prod]
  have hpow : (3 : ℝ) ^ (bigPrimes y).card ≤ (3 : ℝ) ^ (y + 1) :=
    pow_le_pow_right₀ (by norm_num) (card_bigPrimes_le y)
  have hopinv : (0 : ℝ) ≤ (oddProduct y)⁻¹ := by
    apply inv_nonneg.mpr
    rw [oddProduct_eq_prod]
    apply Finset.prod_nonneg
    intro p hp
    have h2p := two_lt_of_five (bigPrimes_five y p hp)
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have : 2 / (p : ℝ) < 1 := by
      rw [div_lt_one hp0]
      linarith
    linarith
  calc (z : ℝ)⁻¹ * ∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors, (d : ℝ) * gval d
      = (z : ℝ)⁻¹ * ∏ p ∈ bigPrimes y, (1 + (p : ℝ) * (2 / ((p : ℝ) - 2))) := by
        rw [euler_sum_prod_mul (bigPrimes y) (bigPrimes_prime y)]
    _ ≤ (z : ℝ)⁻¹ * ((3 : ℝ) ^ (y + 1) * (oddProduct y)⁻¹) := by
        apply mul_le_mul_of_nonneg_left ?_ (le_of_lt (inv_pos.mpr hzR))
        exact hprod.trans (hsplit.le.trans (mul_le_mul_of_nonneg_right hpow hopinv))
    _ = (z : ℝ)⁻¹ * (3 : ℝ) ^ (y + 1) * (oddProduct y)⁻¹ := by ring

lemma short_divisor_sum_eq (y z : ℕ) :
    ∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors.filter (fun d => d ≤ z), gval d
      = (oddProduct y)⁻¹
        - ∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors.filter (fun d => z < d), gval d := by
  classical
  rw [eq_sub_iff_add_eq]
  have h : (∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors.filter (fun d => d ≤ z), gval d)
      + (∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors.filter (fun d => z < d), gval d)
      = ∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors, gval d := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hle : d ≤ z
    · rw [if_pos hle, if_neg (not_lt.mpr hle)]
      ring
    · rw [if_neg hle, if_pos (lt_of_not_ge hle)]
      ring
  rw [h, divisor_sum_eq]

/-- Unconditional lower bound: the weighted odd-squarefree divisor sum grows at
least like a constant times `log log z`. -/
theorem Gsf_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ Z : ℕ, ∀ z ≥ Z, c * Real.log (Real.log (z : ℝ)) ≤ Gsf z := by
  obtain ⟨X, hX⟩ := oddProduct_bounds_of_sum_asymptotic invPrimeSum_asymptotic
  refine ⟨1 / 4, by norm_num,
    ⌈Real.exp (8 * ((max X 3 : ℕ) : ℝ) + 256)⌉₊ + 1, ?_⟩
  intro z hz
  have hz0 : (0 : ℝ) < (z : ℝ) := by
    have : 0 < z := lt_of_lt_of_le (by norm_num) hz
    exact_mod_cast this
  have hE : Real.exp (8 * ((max X 3 : ℕ) : ℝ) + 256) ≤ (z : ℝ) := by
    have h1 : Real.exp (8 * ((max X 3 : ℕ) : ℝ) + 256)
        ≤ ((⌈Real.exp (8 * ((max X 3 : ℕ) : ℝ) + 256)⌉₊ : ℕ) : ℝ) :=
      Nat.le_ceil _
    have h2 : ((⌈Real.exp (8 * ((max X 3 : ℕ) : ℝ) + 256)⌉₊ : ℕ) : ℝ)
        ≤ (z : ℝ) := by
      have h3 : ⌈Real.exp (8 * ((max X 3 : ℕ) : ℝ) + 256)⌉₊
          ≤ ⌈Real.exp (8 * ((max X 3 : ℕ) : ℝ) + 256)⌉₊ + 1 := Nat.le_succ _
      exact_mod_cast le_trans h3 hz
    exact le_trans h1 h2
  have hlogz : 8 * ((max X 3 : ℕ) : ℝ) + 256 ≤ Real.log (z : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hE
    rwa [Real.log_exp] at this
  have h4z : (4 : ℝ) ≤ (z : ℝ) := by
    have hlog4 : Real.log 4 ≤ 8 * ((max X 3 : ℕ) : ℝ) + 256 := by
      have hlog4lt : Real.log 4 ≤ 2 := by
        have h2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        have hlog42 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 from by norm_num, Real.log_pow]
          push_cast
          ring
        rw [hlog42]
        linarith
      have hX0 : (0 : ℝ) ≤ ((max X 3 : ℕ) : ℝ) := by positivity
      linarith
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (8 * ((max X 3 : ℕ) : ℝ) + 256) := Real.exp_le_exp.mpr hlog4
      _ ≤ (z : ℝ) := hE
  -- y := floor(log z / 8)
  set y : ℕ := ⌊Real.log (z : ℝ) / 8⌋₊ with hy
  have hy_lt : Real.log (z : ℝ) / 8 < (y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hy_le : (y : ℝ) ≤ Real.log (z : ℝ) / 8 := Nat.floor_le (by positivity)
  have hmaxy : max X 3 ≤ y := by
    have h1 : ((max X 3 : ℕ) : ℝ) + 1 ≤ Real.log (z : ℝ) / 8 := by
      linarith
    have h2 : ((max X 3 : ℕ) : ℝ) < (y : ℝ) := by linarith
    exact_mod_cast le_of_lt h2
  have hyX : X ≤ y := le_trans (le_max_left X 3) hmaxy
  have hy3 : 3 ≤ y := le_trans (le_max_right X 3) hmaxy
  obtain ⟨hlo, hhi⟩ := hX y hyX
  have hoppos : 0 < oddProduct y := by
    rw [oddProduct_eq_prod]
    apply Finset.prod_pos
    intro p hp
    have h2p := two_lt_of_five (bigPrimes_five y p hp)
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have : 2 / (p : ℝ) < 1 := by
      rw [div_lt_one hp0]
      linarith
    linarith
  have hlogy_pos : 0 < Real.log (y : ℝ) := by
    apply Real.log_pos
    have h : (3 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy3
    linarith
  have hloglog_pos : 0 < Real.log (Real.log (z : ℝ)) := by
    apply Real.log_pos
    have h256 : (256 : ℝ) ≤ Real.log (z : ℝ) := by linarith
    linarith
  have hlogy_ge_half : Real.log (Real.log (z : ℝ)) / 2 ≤ Real.log (y : ℝ) := by
    have hy16 : Real.log (z : ℝ) / 16 ≤ (y : ℝ) := by linarith
    have h1 : Real.log (Real.log (z : ℝ) / 16) ≤ Real.log (y : ℝ) :=
      Real.log_le_log (by linarith) hy16
    have harg : (0 : ℝ) < Real.log (z : ℝ) := by linarith
    rw [Real.log_div (ne_of_gt harg) (by norm_num : (16 : ℝ) ≠ 0)] at h1
    have h256 : Real.log 256 ≤ Real.log (Real.log (z : ℝ)) :=
      Real.log_le_log (by norm_num) (by linarith : (256 : ℝ) ≤ Real.log (z : ℝ))
    have hlog256 : Real.log (256 : ℝ) = 2 * Real.log 16 := by
      rw [show (256 : ℝ) = 16 ^ 2 from by norm_num, Real.log_pow]
      push_cast
      ring
    linarith
  have hlogy_ge_one : 1 ≤ Real.log (y : ℝ) := by
    have hy3' : (3 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy3
    have h1 : Real.log (3 : ℝ) ≤ Real.log (y : ℝ) := Real.log_le_log (by norm_num) hy3'
    have h2 : (1 : ℝ) ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
      exact le_of_lt Real.exp_one_lt_three
    linarith
  have hSdiv_ge : (Real.log (y : ℝ)) ^ ((1.7 : ℝ)) ≤ (oddProduct y)⁻¹ := by
    have hwin : oddProduct y ≤ (Real.log (y : ℝ)) ^ ((-1.7 : ℝ)) := hhi
    rw [Real.rpow_neg (le_of_lt hlogy_pos)] at hwin
    have hpos : (0 : ℝ) < (Real.log (y : ℝ)) ^ ((1.7 : ℝ)) :=
      Real.rpow_pos_of_pos hlogy_pos _
    rw [le_inv_comm₀ hpos hoppos]
    exact hwin
  have hlog17 : Real.log (y : ℝ) ≤ (Real.log (y : ℝ)) ^ ((1.7 : ℝ)) := by
    have := Real.rpow_le_rpow_of_exponent_le hlogy_ge_one
      (by norm_num : (1 : ℝ) ≤ 1.7)
    rwa [Real.rpow_one] at this
  have hzinv3 : (z : ℝ)⁻¹ * (3 : ℝ) ^ (y + 1) ≤ 1 / 2 := by
    have hpow : (3 : ℝ) ^ (y + 1) ≤ Real.exp (Real.log (z : ℝ) / 2) := by
      have hcast : (3 : ℝ) ^ (y + 1) = (3 : ℝ) ^ (((y + 1 : ℕ)) : ℝ) :=
        (Real.rpow_natCast 3 (y + 1)).symm
      rw [hcast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
      apply Real.exp_le_exp.mpr
      have hy1 : ((y + 1 : ℕ) : ℝ) ≤ Real.log (z : ℝ) / 4 := by
        have hycast : ((y + 1 : ℕ) : ℝ) = (y : ℝ) + 1 := by push_cast; ring
        rw [hycast]
        have h1 : (1 : ℝ) ≤ Real.log (z : ℝ) / 8 := by linarith
        linarith
      have hlog3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
        linarith
      have hlog3pos : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      calc Real.log 3 * ((y + 1 : ℕ) : ℝ)
          ≤ Real.log 3 * (Real.log (z : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hy1 hlog3pos
        _ ≤ 2 * (Real.log (z : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right hlog3 (by linarith)
        _ = Real.log (z : ℝ) / 2 := by ring
    have hexp : (z : ℝ)⁻¹ = Real.exp (-Real.log (z : ℝ)) := by
      rw [Real.exp_neg, Real.exp_log hz0]
    rw [hexp]
    calc Real.exp (-Real.log (z : ℝ)) * (3 : ℝ) ^ (y + 1)
        ≤ Real.exp (-Real.log (z : ℝ)) * Real.exp (Real.log (z : ℝ) / 2) := by
          apply mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = Real.exp (-Real.log (z : ℝ) + Real.log (z : ℝ) / 2) := by
          rw [← Real.exp_add]
      _ = Real.exp (-(Real.log (z : ℝ)) / 2) := by
          congr 1
          ring
      _ ≤ Real.exp (-(Real.log 4 : ℝ) / 2) := by
          apply Real.exp_le_exp.mpr
          have h4' : Real.log 4 ≤ Real.log (z : ℝ) :=
            Real.log_le_log (by norm_num) h4z
          linarith
      _ = 1 / 2 := by
          have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 from by norm_num, Real.log_pow]
            push_cast
            ring
          rw [hlog4]
          rw [show -(2 * Real.log 2) / 2 = -Real.log 2 by ring]
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), inv_eq_one_div]
  -- assemble
  have hshort := Gsf_ge_divisor_partial z y
  rw [short_divisor_sum_eq y z] at hshort
  have htail := tail_le_three_pow y z (lt_of_lt_of_le (by norm_num) hz)
  have htail2 : (∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors.filter (fun d => z < d), gval d)
      ≤ (1 / 2) * (oddProduct y)⁻¹ := by
    refine htail.trans ?_
    calc (z : ℝ)⁻¹ * (3 : ℝ) ^ (y + 1) * (oddProduct y)⁻¹
        = ((z : ℝ)⁻¹ * (3 : ℝ) ^ (y + 1)) * (oddProduct y)⁻¹ := by ring
      _ ≤ (1 / 2) * (oddProduct y)⁻¹ :=
          mul_le_mul_of_nonneg_right hzinv3 (le_of_lt (inv_pos.mpr hoppos))
  have hfin : (1 / 2) * (oddProduct y)⁻¹ ≤ Gsf z := by
    linarith
  have hstep : (1 / 2) * ((1 / 2) * Real.log (Real.log (z : ℝ)))
      ≤ (1 / 2) * (oddProduct y)⁻¹ := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc (1 / 2) * Real.log (Real.log (z : ℝ)) ≤ Real.log (y : ℝ) := by
          linarith [hlogy_ge_half]
      _ ≤ (Real.log (y : ℝ)) ^ ((1.7 : ℝ)) := hlog17
      _ ≤ (oddProduct y)⁻¹ := hSdiv_ge
  linarith


-- § Log-moment identities for the weighted divisor measure

/-- First log-moment identity: weighted divisor measure times `log`. -/
lemma sum_gval_log_mul (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (h5s : ∀ p ∈ s, 5 ≤ p) :
    ∑ d ∈ (∏ p ∈ s, p).divisors, gval d * Real.log (d : ℝ)
      = (∏ p ∈ s, (1 + 2 / ((p : ℝ) - 2)))
        * ∑ p ∈ s, (2 / (p : ℝ)) * Real.log (p : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    have hqs : q.Prime := hs q (Finset.mem_insert_self q s)
    have hq5 : 5 ≤ q := h5s q (Finset.mem_insert_self q s)
    have hss : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have h5ss : ∀ p ∈ s, 5 ≤ p := fun p hp => h5s p (Finset.mem_insert_of_mem hp)
    have hP0 : ∏ p ∈ s, p ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      exact (hss p hp).ne_zero
    have hcop : q.Coprime (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes hqs (hss p hp)).mpr (by
        intro h
        exact hq (h ▸ hp))
    rw [Finset.prod_insert hq, sum_divisors_mul_prime hqs hcop]
    rw [hqs.divisors,
      Finset.sum_insert (by simpa using hqs.ne_one.symm), Finset.sum_singleton]
    have hPdiv0 : ∀ b ∈ (∏ p ∈ s, p).divisors, b ≠ 0 := by
      intro b hb
      exact Nat.ne_of_gt (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hb)
        (Nat.pos_of_ne_zero hP0))
    have h1 : (∑ b ∈ (∏ p ∈ s, p).divisors, gval (1 * b) * Real.log ((1 * b : ℕ) : ℝ))
        = ∑ b ∈ (∏ p ∈ s, p).divisors, gval b * Real.log (b : ℝ) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [one_mul]
    have h2 : (∑ b ∈ (∏ p ∈ s, p).divisors, gval (q * b) * Real.log ((q * b : ℕ) : ℝ))
        = gval q * (∑ b ∈ (∏ p ∈ s, p).divisors, gval b * Real.log (b : ℝ))
          + gval q * Real.log (q : ℝ)
              * (∑ b ∈ (∏ p ∈ s, p).divisors, gval b) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b hb
      have hbpos : (0 : ℝ) < (b : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (hPdiv0 b hb)
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqs.pos
      rw [gval_mul_of_coprime (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hb)),
        Nat.cast_mul, Real.log_mul (ne_of_gt hqpos) (ne_of_gt hbpos)]
      ring
    rw [h1, h2, ih hss h5ss,
      euler_sum_prod s hss, Finset.prod_insert hq,
      Finset.sum_insert hq, gval_prime hqs]
    have h2ne : (q : ℝ) - 2 ≠ 0 := by
      have h2p : (2 : ℝ) < (q : ℝ) := by
        have h : (2 : ℕ) < q := by omega
        exact_mod_cast h
      exact ne_of_gt (by linarith)
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hqs.ne_zero
    generalize hProd : (∏ p ∈ s, (1 + 2 / ((p : ℝ) - 2))) = P at *
    generalize hEs : (∑ p ∈ s, (2 / (p : ℝ)) * Real.log (p : ℝ)) = E at *
    field_simp
    ring

/-- Second log-moment identity: weighted divisor measure times `log^2`. -/
lemma sum_gval_log_sq_mul (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (h5s : ∀ p ∈ s, 5 ≤ p) :
    ∑ d ∈ (∏ p ∈ s, p).divisors, gval d * (Real.log (d : ℝ)) ^ 2
      = (∏ p ∈ s, (1 + 2 / ((p : ℝ) - 2)))
        * ((∑ p ∈ s, (2 / (p : ℝ)) * Real.log (p : ℝ)) ^ 2
          + ∑ p ∈ s, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ)))
              * (Real.log (p : ℝ)) ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    have hqs : q.Prime := hs q (Finset.mem_insert_self q s)
    have hq5 : 5 ≤ q := h5s q (Finset.mem_insert_self q s)
    have hss : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have h5ss : ∀ p ∈ s, 5 ≤ p := fun p hp => h5s p (Finset.mem_insert_of_mem hp)
    have hP0 : ∏ p ∈ s, p ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      exact (hss p hp).ne_zero
    have hcop : q.Coprime (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes hqs (hss p hp)).mpr (by
        intro h
        exact hq (h ▸ hp))
    rw [Finset.prod_insert hq, sum_divisors_mul_prime hqs hcop]
    rw [hqs.divisors,
      Finset.sum_insert (by simpa using hqs.ne_one.symm), Finset.sum_singleton]
    have hPdiv0 : ∀ b ∈ (∏ p ∈ s, p).divisors, b ≠ 0 := by
      intro b hb
      exact Nat.ne_of_gt (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hb)
        (Nat.pos_of_ne_zero hP0))
    have h1 : (∑ b ∈ (∏ p ∈ s, p).divisors,
        gval (1 * b) * (Real.log ((1 * b : ℕ) : ℝ)) ^ 2)
        = ∑ b ∈ (∏ p ∈ s, p).divisors, gval b * (Real.log (b : ℝ)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro b _
      rw [one_mul]
    have h2 : (∑ b ∈ (∏ p ∈ s, p).divisors,
        gval (q * b) * (Real.log ((q * b : ℕ) : ℝ)) ^ 2)
        = gval q * (∑ b ∈ (∏ p ∈ s, p).divisors, gval b * (Real.log (b : ℝ)) ^ 2)
          + 2 * (gval q * Real.log (q : ℝ))
              * (∑ b ∈ (∏ p ∈ s, p).divisors, gval b * Real.log (b : ℝ))
          + gval q * (Real.log (q : ℝ)) ^ 2
              * (∑ b ∈ (∏ p ∈ s, p).divisors, gval b) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b hb
      have hbpos : (0 : ℝ) < (b : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (hPdiv0 b hb)
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqs.pos
      rw [gval_mul_of_coprime (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hb)),
        Nat.cast_mul, Real.log_mul (ne_of_gt hqpos) (ne_of_gt hbpos)]
      ring
    rw [h1, h2, ih hss h5ss,
      sum_gval_log_mul s hss h5ss,
      euler_sum_prod s hss, Finset.prod_insert hq,
      Finset.sum_insert hq, Finset.sum_insert hq, gval_prime hqs]
    have h2ne : (q : ℝ) - 2 ≠ 0 := by
      have h2p : (2 : ℝ) < (q : ℝ) := by
        have h : (2 : ℕ) < q := by omega
        exact_mod_cast h
      exact ne_of_gt (by linarith)
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hqs.ne_zero
    generalize hProd : (∏ p ∈ s, (1 + 2 / ((p : ℝ) - 2))) = P at *
    generalize hEs : (∑ p ∈ s, (2 / (p : ℝ)) * Real.log (p : ℝ)) = E at *
    generalize hVs : (∑ p ∈ s, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ)))
      * (Real.log (p : ℝ)) ^ 2) = Vs at *
    field_simp
    ring


-- §h2: summation by parts and the first-moment asymptotics

lemma cfun_nonneg (k : ℕ) : 0 ≤ cfun k := by
  unfold cfun
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  · exact le_refl 0

lemma theta_nat (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), cfun k) = Chebyshev.theta (N : ℝ) := by
  rw [csum_eq_theta (N : ℝ)]
  have hfloor : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast N
  rw [hfloor]
  congr 1
  apply Finset.ext
  intro k
  simp [Nat.lt_succ_iff]

lemma abel_discrete (cc bb : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), cc k * bb k
      = (∑ k ∈ Finset.range (N + 1), cc k) * bb N -
        ∑ k ∈ Finset.range N, (∑ j ∈ Finset.range (k + 1), cc j) * (bb (k + 1) - bb k) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hL : (∑ k ∈ Finset.range (n + 1 + 1), cc k * bb k)
        = (∑ k ∈ Finset.range (n + 1), cc k * bb k) + cc (n + 1) * bb (n + 1) :=
      Finset.sum_range_succ _ _
    have hR : (∑ k ∈ Finset.range (n + 1 + 1), cc k)
        = (∑ k ∈ Finset.range (n + 1), cc k) + cc (n + 1) :=
      Finset.sum_range_succ _ _
    have hD : (∑ k ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (k + 1), cc j) * (bb (k + 1) - bb k))
        = (∑ k ∈ Finset.range n,
            (∑ j ∈ Finset.range (k + 1), cc j) * (bb (k + 1) - bb k))
          + (∑ j ∈ Finset.range (n + 1), cc j) * (bb (n + 1) - bb n) :=
      Finset.sum_range_succ _ _
    rw [hL, ih, hR, hD]
    ring

lemma harmonic_cast_eq (N : ℕ) :
    ((harmonic N : ℚ) : ℝ) = ∑ k ∈ Finset.range N, 1 / ((k + 1 : ℕ) : ℝ) := by
  rw [harmonic]
  push_cast
  simp only [one_div]

lemma log4_le_two : Real.log 4 ≤ 2 := by
  have h : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have h1 := Real.exp_one_gt_d9
    have h2 := Real.exp_pos 1
    nlinarith
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 4)]
  exact h

lemma log2_le_three_quarters : Real.log 2 ≤ 3 / 4 := by
  have h16 : (16 : ℝ) ≤ Real.exp 3 := by
    rw [show (3 : ℝ) = 1 + (1 + 1) by norm_num, Real.exp_add, Real.exp_add]
    have h1 := Real.exp_one_gt_d9
    have h2 := Real.exp_pos 1
    nlinarith
  have hlog16 : Real.log (16 : ℝ) ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 16)]
    exact h16
  have hpow : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 from by norm_num, Real.log_pow]
    push_cast
    ring
  linarith

lemma sum_cfun_inv_le (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), cfun k * (1 / (k : ℝ))
      ≤ Real.log 4 * (2 + Real.log (N : ℝ)) := by
  rw [abel_discrete cfun (fun k => 1 / (k : ℝ)) N]
  have h1 : (∑ k ∈ Finset.range (N + 1), cfun k) * (1 / (N : ℝ)) ≤ Real.log 4 := by
    rw [theta_nat]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      have h0 : Chebyshev.theta (((0 : ℕ)) : ℝ) = 0 := by
        rw [← theta_nat 0]
        simp [cfun]
      rw [h0]
      have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      simpa using hlog4
    · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hθ : Chebyshev.theta (N : ℝ) ≤ Real.log 4 * (N : ℝ) :=
        Chebyshev.theta_le_log4_mul_x (le_of_lt hNpos)
      rw [show Chebyshev.theta (N : ℝ) * (1 / (N : ℝ))
          = Chebyshev.theta (N : ℝ) / (N : ℝ) by ring]
      rw [div_le_iff₀ hNpos]
      exact hθ
  have h2 : -(∑ k ∈ Finset.range N,
        (∑ j ∈ Finset.range (k + 1), cfun j) * ((1 / ((k + 1 : ℕ) : ℝ)) - 1 / (k : ℝ)))
      ≤ Real.log 4 * ((harmonic N : ℚ) : ℝ) := by
    rw [harmonic_cast_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro k _
    have hθk : (∑ j ∈ Finset.range (k + 1), cfun j) = Chebyshev.theta (k : ℝ) :=
      theta_nat k
    rw [hθk]
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      have h0 : Chebyshev.theta (((0 : ℕ)) : ℝ) = 0 := by
        rw [← theta_nat 0]
        simp [cfun]
      rw [h0]
      have hnn : (0 : ℝ) ≤ Real.log 4 * (1 / (((0 + 1 : ℕ)) : ℝ)) := by
        apply mul_nonneg (Real.log_nonneg (by norm_num))
        positivity
      linarith
    · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
      have hθ : Chebyshev.theta (k : ℝ) ≤ Real.log 4 * (k : ℝ) :=
        Chebyshev.theta_le_log4_mul_x (le_of_lt hkpos)
      have hΔ : (1 / ((k + 1 : ℕ) : ℝ)) - 1 / (k : ℝ)
          = -(1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) := by
        have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hk1]
        field_simp
        try ring
      rw [hΔ]
      have h1e : -((Chebyshev.theta (k : ℝ)) * -(1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))))
          = Chebyshev.theta (k : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
        field_simp
        try ring
      rw [h1e]
      calc Chebyshev.theta (k : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))
          ≤ (Real.log 4 * (k : ℝ)) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
            apply div_le_div_of_nonneg_right hθ (by positivity)
        _ = Real.log 4 * (1 / ((k + 1 : ℕ) : ℝ)) := by
            field_simp
            try ring
  have hH : ((harmonic N : ℚ) : ℝ) ≤ 1 + Real.log (N : ℝ) :=
    harmonic_le_one_add_log N
  have hH2 : Real.log 4 * ((harmonic N : ℚ) : ℝ)
      ≤ Real.log 4 + Real.log 4 * Real.log (N : ℝ) := by
    have hstep := mul_le_mul_of_nonneg_left hH (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
    calc Real.log 4 * ((harmonic N : ℚ) : ℝ) ≤ Real.log 4 * (1 + Real.log (N : ℝ)) := hstep
      _ = Real.log 4 + Real.log 4 * Real.log (N : ℝ) := by ring
  have h2' : -(∑ k ∈ Finset.range N,
        (∑ j ∈ Finset.range (k + 1), cfun j) * ((1 / ((k + 1 : ℕ) : ℝ)) - 1 / (k : ℝ)))
      ≤ Real.log 4 + Real.log 4 * Real.log (N : ℝ) := h2.trans hH2
  rw [show Real.log 4 * (2 + Real.log (N : ℝ))
      = Real.log 4 + Real.log 4 + Real.log 4 * Real.log (N : ℝ) from by ring]
  linarith [h1, h2']

lemma E_le_eventually :
    ∃ Y : ℕ, ∀ y ≥ Y,
      ∑ p ∈ bigPrimes y, (2 / (p : ℝ)) * Real.log (p : ℝ) ≤ 4 * Real.log (y : ℝ) := by
  refine ⟨1000, ?_⟩
  intro y hy
  have hyR : (1000 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hypos : (0 : ℝ) < (y : ℝ) := by linarith
  have hlog6 : (6 : ℝ) ≤ Real.log (y : ℝ) := by
    have hexp6 : Real.exp 6 ≤ (y : ℝ) := by
      have h6 : Real.exp 6 ≤ (3 : ℝ) ^ 6 := by
        rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt Real.exp_one_lt_three) 6
      have h729 : (3 : ℝ) ^ 6 ≤ (1000 : ℝ) := by norm_num
      linarith
    rw [Real.le_log_iff_exp_le hypos]
    exact hexp6
  have hlog4pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  -- bridge to the cfun sum
  have hbridge : ∑ p ∈ bigPrimes y, Real.log (p : ℝ) * (1 / (p : ℝ))
      = ∑ p ∈ bigPrimes y, cfun p * (1 / (p : ℝ)) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpp : Nat.Prime p := bigPrimes_prime y p hp
    unfold cfun
    rw [if_pos hpp]
  have hsub : ∑ p ∈ bigPrimes y, cfun p * (1 / (p : ℝ))
      ≤ ∑ k ∈ Finset.range (y + 1), cfun k * (1 / (k : ℝ)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [bigPrimes, Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact hp.1
    · intro k _ _
      apply mul_nonneg (cfun_nonneg k)
      positivity
  have hmain := sum_cfun_inv_le y
  have h2eq : ∑ p ∈ bigPrimes y, (2 / (p : ℝ)) * Real.log (p : ℝ)
      = 2 * ∑ p ∈ bigPrimes y, Real.log (p : ℝ) * (1 / (p : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [h2eq, hbridge]
  -- numeric finish: 2·log4·(2 + L) ≤ 4L for L ≥ 6, using log4 ≤ 3/2
  have hlog4half : Real.log 4 ≤ 3 / 2 := by
    have h2' := log2_le_three_quarters
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 from by norm_num, Real.log_pow]
      push_cast
      ring
    linarith
  nlinarith [hsub, hmain, hlog6, hlog4pos, hlog4half]

lemma V_le_eventually :
    ∃ Y : ℕ, ∀ y ≥ Y,
      ∑ p ∈ bigPrimes y, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ))) * (Real.log (p : ℝ)) ^ 2
        ≤ 4 * (Real.log (y : ℝ)) ^ 2 := by
  obtain ⟨Y1, hE⟩ := E_le_eventually
  refine ⟨max Y1 1000, ?_⟩
  intro y hy
  have hy1 : Y1 ≤ y := le_trans (le_max_left _ _) hy
  have hlog6 : (6 : ℝ) ≤ Real.log (y : ℝ) := by
    have hyR : (1000 : ℝ) ≤ (y : ℝ) := by
      exact_mod_cast le_trans (le_max_right Y1 1000) hy
    have hypos : (0 : ℝ) < (y : ℝ) := by linarith
    have hexp6 : Real.exp 6 ≤ (y : ℝ) := by
      have h6 : Real.exp 6 ≤ (3 : ℝ) ^ 6 := by
        rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt Real.exp_one_lt_three) 6
      have h729 : (3 : ℝ) ^ 6 ≤ (1000 : ℝ) := by norm_num
      linarith
    rw [Real.le_log_iff_exp_le hypos]
    exact hexp6
  have hlogpos : (0 : ℝ) < Real.log (y : ℝ) := by linarith
  have h1 : ∑ p ∈ bigPrimes y, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ))) * (Real.log (p : ℝ)) ^ 2
      ≤ ∑ p ∈ bigPrimes y, (2 / (p : ℝ)) * (Real.log (p : ℝ)) ^ 2 := by
    apply Finset.sum_le_sum
    intro p hp
    have hpp : Nat.Prime p := bigPrimes_prime y p hp
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have h2p : (0 : ℝ) ≤ 2 / (p : ℝ) := by positivity
    have hfrac : (0 : ℝ) < 2 / (p : ℝ) := by positivity
    have hfac : (1 - 2 / (p : ℝ)) ≤ 1 := by linarith
    have hlogsq : (0 : ℝ) ≤ (Real.log (p : ℝ)) ^ 2 := sq_nonneg _
    calc ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ))) * (Real.log (p : ℝ)) ^ 2
        ≤ ((2 / (p : ℝ)) * 1) * (Real.log (p : ℝ)) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ hlogsq
          exact mul_le_mul_of_nonneg_left hfac h2p
      _ = (2 / (p : ℝ)) * (Real.log (p : ℝ)) ^ 2 := by ring
  have h2 : ∑ p ∈ bigPrimes y, (2 / (p : ℝ)) * (Real.log (p : ℝ)) ^ 2
      ≤ Real.log (y : ℝ) * ∑ p ∈ bigPrimes y, (2 / (p : ℝ)) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp : Nat.Prime p := bigPrimes_prime y p hp
    have hpy : (p : ℝ) ≤ (y : ℝ) := by
      have hp_le : p ≤ y := by
        simp only [bigPrimes, Finset.mem_filter, Finset.mem_range] at hp
        omega
      exact_mod_cast hp_le
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hlogp : Real.log (p : ℝ) ≤ Real.log (y : ℝ) :=
      Real.log_le_log hppos hpy
    have hlogp_nn : (0 : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have h2p : (0 : ℝ) ≤ 2 / (p : ℝ) := by positivity
    calc (2 / (p : ℝ)) * (Real.log (p : ℝ)) ^ 2
        = Real.log (p : ℝ) * ((2 / (p : ℝ)) * Real.log (p : ℝ)) := by ring
      _ ≤ Real.log (y : ℝ) * ((2 / (p : ℝ)) * Real.log (p : ℝ)) := by
          apply mul_le_mul_of_nonneg_right hlogp
          exact mul_nonneg h2p hlogp_nn
  have hE' := hE y hy1
  calc ∑ p ∈ bigPrimes y, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ))) * (Real.log (p : ℝ)) ^ 2
      ≤ Real.log (y : ℝ) * ∑ p ∈ bigPrimes y, (2 / (p : ℝ)) * Real.log (p : ℝ) :=
        h1.trans h2
    _ ≤ Real.log (y : ℝ) * (4 * Real.log (y : ℝ)) :=
        mul_le_mul_of_nonneg_left hE' (le_of_lt hlogpos)
    _ = 4 * (Real.log (y : ℝ)) ^ 2 := by ring


-- §h3: variance identity and the Chebyshev tail bound

lemma var_eq (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (h5s : ∀ p ∈ s, 5 ≤ p) :
    ∑ d ∈ (∏ p ∈ s, p).divisors,
        gval d * (Real.log (d : ℝ) - ∑ p ∈ s, (2 / (p : ℝ)) * Real.log (p : ℝ)) ^ 2
      = (∏ p ∈ s, (1 + 2 / ((p : ℝ) - 2)))
        * ∑ p ∈ s, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ))) * (Real.log (p : ℝ)) ^ 2 := by
  set E : ℝ := ∑ p ∈ s, (2 / (p : ℝ)) * Real.log (p : ℝ) with hEdef
  set V : ℝ := ∑ p ∈ s, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ)))
    * (Real.log (p : ℝ)) ^ 2 with hVdef
  set P : ℝ := ∏ p ∈ s, (1 + 2 / ((p : ℝ) - 2)) with hPdef
  have hm2 : ∑ d ∈ (∏ p ∈ s, p).divisors, gval d * (Real.log (d : ℝ)) ^ 2
      = P * (E ^ 2 + V) := sum_gval_log_sq_mul s hs h5s
  have hm1 : ∑ d ∈ (∏ p ∈ s, p).divisors, gval d * Real.log (d : ℝ) = P * E :=
    sum_gval_log_mul s hs h5s
  have m0 : ∑ d ∈ (∏ p ∈ s, p).divisors, gval d = P := euler_sum_prod s hs
  calc ∑ d ∈ (∏ p ∈ s, p).divisors,
        gval d * (Real.log (d : ℝ) - E) ^ 2
      = ∑ d ∈ (∏ p ∈ s, p).divisors,
          (gval d * (Real.log (d : ℝ)) ^ 2
            - (2 * E) * (gval d * Real.log (d : ℝ)) + E ^ 2 * gval d) := by
          apply Finset.sum_congr rfl
          intro d _
          ring
    _ = (∑ d ∈ (∏ p ∈ s, p).divisors, gval d * (Real.log (d : ℝ)) ^ 2)
        - (∑ d ∈ (∏ p ∈ s, p).divisors, (2 * E) * (gval d * Real.log (d : ℝ)))
        + (∑ d ∈ (∏ p ∈ s, p).divisors, E ^ 2 * gval d) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = (∑ d ∈ (∏ p ∈ s, p).divisors, gval d * (Real.log (d : ℝ)) ^ 2)
        - 2 * E * (∑ d ∈ (∏ p ∈ s, p).divisors, gval d * Real.log (d : ℝ))
        + E ^ 2 * (∑ d ∈ (∏ p ∈ s, p).divisors, gval d) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = P * (E ^ 2 + V) - 2 * E * (P * E) + E ^ 2 * P := by rw [hm2, hm1, m0]
    _ = P * V := by ring

lemma tail_chebyshev (y t : ℕ) (ht : 10 ≤ t)
    (hE : ∑ p ∈ bigPrimes y, (2 / (p : ℝ)) * Real.log (p : ℝ)
      ≤ 4 * Real.log (y : ℝ))
    (hV : ∑ p ∈ bigPrimes y, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ)))
        * (Real.log (p : ℝ)) ^ 2 ≤ 4 * (Real.log (y : ℝ)) ^ 2)
    (hy : 1000 ≤ y) :
    ∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors.filter (fun d => y ^ t < d), gval d
      ≤ (1 / 8) * ∏ p ∈ bigPrimes y, (1 + 2 / ((p : ℝ) - 2)) := by
  have hyR : (1000 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hypos : (0 : ℝ) < (y : ℝ) := by linarith
  have hlogy : (0 : ℝ) < Real.log (y : ℝ) := by
    apply Real.log_pos
    linarith
  have hP0 : ∏ p ∈ bigPrimes y, p ≠ 0 := bigPrimes_prod_ne_zero y
  set S := (∏ p ∈ bigPrimes y, p).divisors with hS
  set E : ℝ := ∑ p ∈ bigPrimes y, (2 / (p : ℝ)) * Real.log (p : ℝ) with hEdef
  set V : ℝ := ∑ p ∈ bigPrimes y, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ)))
    * (Real.log (p : ℝ)) ^ 2 with hVdef
  set P : ℝ := ∏ p ∈ bigPrimes y, (1 + 2 / ((p : ℝ) - 2)) with hPdef
  have hE4 : E ≤ 4 * Real.log (y : ℝ) := hE
  have hV4 : V ≤ 4 * (Real.log (y : ℝ)) ^ 2 := hV
  have hvar : ∑ d ∈ S, gval d * (Real.log (d : ℝ) - E) ^ 2 = P * V :=
    var_eq (bigPrimes y) (bigPrimes_prime y) (bigPrimes_five y)
  have hSpos : ∀ d ∈ S, (0 : ℝ) < (d : ℝ) := by
    intro d hd
    have hdvd : d ∣ ∏ p ∈ bigPrimes y, p := Nat.dvd_of_mem_divisors (hS ▸ hd)
    have hd0 : d ≠ 0 :=
      Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hP0))
    exact_mod_cast Nat.pos_of_ne_zero hd0
  have hpt : ∀ d ∈ S, y ^ t < d →
      ((t : ℝ) - 4) ^ 2 * (Real.log (y : ℝ)) ^ 2 ≤ (Real.log (d : ℝ) - E) ^ 2 := by
    intro d hd hdgt
    have hdpos : (0 : ℝ) < (d : ℝ) := hSpos d hd
    have hyt_d : (y : ℝ) ^ t < (d : ℝ) := by exact_mod_cast hdgt
    have hlogd : (t : ℝ) * Real.log (y : ℝ) < Real.log (d : ℝ) := by
      have h1 := Real.log_lt_log (pow_pos hypos t) hyt_d
      rwa [Real.log_pow] at h1
    have hlow : ((t : ℝ) - 4) * Real.log (y : ℝ) ≤ Real.log (d : ℝ) - E := by
      linarith [hlogd, hE4]
    have h6 : (6 : ℝ) ≤ (t : ℝ) - 4 := by
      have htR : (10 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    have hnonneg : (0 : ℝ) ≤ ((t : ℝ) - 4) * Real.log (y : ℝ) :=
      mul_nonneg (by linarith) hlogy.le
    nlinarith [hlow, hnonneg]
  have hsum_le : ∑ d ∈ S.filter (fun d => y ^ t < d),
        gval d * (((t : ℝ) - 4) ^ 2 * (Real.log (y : ℝ)) ^ 2)
      ≤ ∑ d ∈ S, gval d * (Real.log (d : ℝ) - E) ^ 2 := by
    have hstep1 : ∑ d ∈ S.filter (fun d => y ^ t < d),
        gval d * (((t : ℝ) - 4) ^ 2 * (Real.log (y : ℝ)) ^ 2)
        ≤ ∑ d ∈ S.filter (fun d => y ^ t < d),
            gval d * (Real.log (d : ℝ) - E) ^ 2 := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hdS, hdgt⟩ := Finset.mem_filter.mp hd
      exact mul_le_mul_of_nonneg_left (hpt d hdS hdgt) (gval_nonneg d)
    have hstep2 : ∑ d ∈ S.filter (fun d => y ^ t < d),
        gval d * (Real.log (d : ℝ) - E) ^ 2
        ≤ ∑ d ∈ S, gval d * (Real.log (d : ℝ) - E) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro d _ _
      exact mul_nonneg (gval_nonneg d) (sq_nonneg _)
    exact hstep1.trans hstep2
  have hfac : ∑ d ∈ S.filter (fun d => y ^ t < d),
        gval d * (((t : ℝ) - 4) ^ 2 * (Real.log (y : ℝ)) ^ 2)
      = (∑ d ∈ S.filter (fun d => y ^ t < d), gval d)
          * (((t : ℝ) - 4) ^ 2 * (Real.log (y : ℝ)) ^ 2) := by
    rw [Finset.sum_mul]
  have h36 : (36 : ℝ) ≤ ((t : ℝ) - 4) ^ 2 := by
    have htR : (10 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith
  have htail_nn : (0 : ℝ) ≤ ∑ d ∈ S.filter (fun d => y ^ t < d), gval d :=
    Finset.sum_nonneg (fun d _ => gval_nonneg d)
  have hPnn : (0 : ℝ) ≤ P := by
    rw [hPdef]
    apply Finset.prod_nonneg
    intro p hp
    have h2p : (2 : ℝ) < (p : ℝ) := by
      have h : (2 : ℕ) < p := by
        have h5 := bigPrimes_five y p hp
        omega
      exact_mod_cast h
    have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have h23 : (0 : ℝ) < 2 / ((p : ℝ) - 2) := by positivity
    linarith
  have hA : (∑ d ∈ S.filter (fun d => y ^ t < d), gval d)
        * (36 * (Real.log (y : ℝ)) ^ 2)
      ≤ (∑ d ∈ S.filter (fun d => y ^ t < d), gval d)
        * (((t : ℝ) - 4) ^ 2 * (Real.log (y : ℝ)) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ htail_nn
    exact mul_le_mul_of_nonneg_right h36 (sq_nonneg _)
  have hB : (∑ d ∈ S.filter (fun d => y ^ t < d), gval d)
        * (((t : ℝ) - 4) ^ 2 * (Real.log (y : ℝ)) ^ 2)
      ≤ P * (4 * (Real.log (y : ℝ)) ^ 2) := by
    rw [← hfac]
    exact (hsum_le.trans (le_of_eq hvar)).trans
      (mul_le_mul_of_nonneg_left hV4 hPnn)
  have hkey : (∑ d ∈ S.filter (fun d => y ^ t < d), gval d)
        * (36 * (Real.log (y : ℝ)) ^ 2)
      ≤ P * (4 * (Real.log (y : ℝ)) ^ 2) := hA.trans hB
  have hpos36 : (0 : ℝ) < 36 * (Real.log (y : ℝ)) ^ 2 := by positivity
  have heq : P * (4 * (Real.log (y : ℝ)) ^ 2)
      = (P * (4 / 36)) * (36 * (Real.log (y : ℝ)) ^ 2) := by ring
  rw [heq] at hkey
  have hfinal : (∑ d ∈ S.filter (fun d => y ^ t < d), gval d) ≤ P * (4 / 36) :=
    le_of_mul_le_mul_right hkey hpos36
  have htail_le : P * (4 / 36) ≤ (1 / 8) * P := by nlinarith [hPnn]
  exact hfinal.trans htail_le


-- §h4: assembly of the sharp lower bound for `Gsf`

/-- Sharp assembly: with the Chebyshev tail bound and the product window in
place, `Gsf z` dominates `(7/8)` of the window lower bound. -/
theorem Gsf_sharp_lower_bound (y t : ℕ) (ht : 10 ≤ t)
    (hE : ∑ p ∈ bigPrimes y, (2 / (p : ℝ)) * Real.log (p : ℝ)
      ≤ 4 * Real.log (y : ℝ))
    (hV : ∑ p ∈ bigPrimes y, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ)))
        * (Real.log (p : ℝ)) ^ 2 ≤ 4 * (Real.log (y : ℝ)) ^ 2)
    (hy : 1000 ≤ y)
    (hwin : (Real.log (y : ℝ)) ^ ((1.7 : ℝ))
      ≤ ∏ p ∈ bigPrimes y, (1 + 2 / ((p : ℝ) - 2)))
    (z : ℕ) (hz : y ^ t ≤ z) :
    (7 / 8) * (Real.log (y : ℝ)) ^ ((1.7 : ℝ)) ≤ Gsf z := by
  have hhw := tail_chebyshev y t ht hE hV hy
  have hshort := Gsf_ge_divisor_partial z y
  have hsplit : (∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors.filter (fun d => d ≤ z), gval d)
      + (∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors.filter (fun d => z < d), gval d)
      = ∏ p ∈ bigPrimes y, (1 + 2 / ((p : ℝ) - 2)) := by
    rw [Finset.sum_filter, Finset.sum_filter,
      ← euler_sum_prod (bigPrimes y) (bigPrimes_prime y),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hle : d ≤ z
    · rw [if_pos hle, if_neg (not_lt.mpr hle)]
      ring
    · rw [if_neg hle, if_pos (lt_of_not_ge hle)]
      ring
  have hmono : (∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors.filter (fun d => z < d), gval d)
      ≤ ∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors.filter (fun d => y ^ t < d), gval d := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨hdS, hdgt⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨hdS, lt_of_le_of_lt hz hdgt⟩
    · intro d _ _
      exact gval_nonneg d
  have hGsf : ∏ p ∈ bigPrimes y, (1 + 2 / ((p : ℝ) - 2))
      - ∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors.filter (fun d => y ^ t < d), gval d
      ≤ Gsf z := by
    linarith
  have h78 : (7 / 8) * ∏ p ∈ bigPrimes y, (1 + 2 / ((p : ℝ) - 2)) ≤ Gsf z := by
    linarith [hhw]
  have hfin : (7 / 8) * (Real.log (y : ℝ)) ^ ((1.7 : ℝ))
      ≤ (7 / 8) * ∏ p ∈ bigPrimes y, (1 + 2 / ((p : ℝ) - 2)) :=
    mul_le_mul_of_nonneg_left hwin (by norm_num)
  exact hfin.trans h78


-- §h5: the unconditional log-power lower bound for `Gsf`

/-- The blueprint goal: `Gsf z` dominates a positive constant times
`(log z)^(1.7) = (log z)^(2 - 0.3)` eventually, unconditionally. -/
theorem Gsf_log_power_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ Z : ℕ, ∀ z ≥ Z,
      c * (Real.log (z : ℝ)) ^ ((1.7 : ℝ)) ≤ Gsf z := by
  obtain ⟨Y1, hE⟩ := E_le_eventually
  obtain ⟨Y2, hV⟩ := V_le_eventually
  obtain ⟨Y3, hW⟩ := oddProduct_bounds_of_sum_asymptotic invPrimeSum_asymptotic
  set M : ℕ := max (max (max Y1 Y2) Y3) 1000 with hM
  refine ⟨(7 / 8) / (32 : ℝ) ^ ((1.7 : ℝ)), by positivity,
    ⌈Real.exp 100⌉₊ + (M + 1) ^ 16, ?_⟩
  intro z hz
  have hzexp : Real.exp 100 ≤ (z : ℝ) := by
    have h1 : Real.exp 100 ≤ ((⌈Real.exp 100⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp 100⌉₊ : ℕ) : ℝ) ≤ (z : ℝ) := by
      have hle : ⌈Real.exp 100⌉₊ ≤ ⌈Real.exp 100⌉₊ + (M + 1) ^ 16 :=
        Nat.le_add_right _ _
      exact_mod_cast le_trans hle hz
    exact le_trans h1 h2
  have hlogz100 : (100 : ℝ) ≤ Real.log (z : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 100) hzexp
    rwa [Real.log_exp] at this
  have hzpos : (0 : ℝ) < (z : ℝ) := by
    have h100 : (0 : ℝ) < Real.exp 100 := Real.exp_pos 100
    linarith
  have hMz : (M + 1) ^ 16 ≤ z := le_trans (Nat.le_add_left _ _) hz
  set s1 : ℝ := Real.sqrt (z : ℝ) with hs1
  set s2 : ℝ := Real.sqrt s1 with hs2
  set s3 : ℝ := Real.sqrt s2 with hs3
  set s4 : ℝ := Real.sqrt s3 with hs4
  set y : ℕ := ⌊s4⌋₊ with hydef
  -- the 16th power of y is at most z
  have hy_s4 : (y : ℝ) ≤ s4 := by
    rw [hydef]
    exact Nat.floor_le (by positivity)
  have h16 : (y : ℝ) ^ 16 ≤ (z : ℝ) := by
    have e1 : (y : ℝ) ^ 2 ≤ s3 := by
      calc (y : ℝ) ^ 2 ≤ s4 ^ 2 := pow_le_pow_left₀ (by positivity) hy_s4 2
        _ = s3 := by rw [hs4]; exact Real.sq_sqrt (by positivity)
    have e2 : (y : ℝ) ^ 4 ≤ s2 := by
      calc (y : ℝ) ^ 4 = ((y : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ s3 ^ 2 := pow_le_pow_left₀ (by positivity) e1 2
        _ = s2 := by rw [hs3]; exact Real.sq_sqrt (by positivity)
    have e3 : (y : ℝ) ^ 8 ≤ s1 := by
      calc (y : ℝ) ^ 8 = ((y : ℝ) ^ 4) ^ 2 := by ring
        _ ≤ s2 ^ 2 := pow_le_pow_left₀ (by positivity) e2 2
        _ = s1 := by rw [hs2]; exact Real.sq_sqrt (by positivity)
    calc (y : ℝ) ^ 16 = ((y : ℝ) ^ 8) ^ 2 := by ring
      _ ≤ s1 ^ 2 := pow_le_pow_left₀ (by positivity) e3 2
      _ = (z : ℝ) := by rw [hs1]; exact Real.sq_sqrt (le_of_lt hzpos)
  have hz16 : y ^ 16 ≤ z := by exact_mod_cast h16
  -- y dominates the thresholds
  have hM1s4 : ((M + 1 : ℕ) : ℝ) ≤ s4 := by
    have h0 : (((M + 1 : ℕ) : ℝ)) ^ 16 ≤ (z : ℝ) := by
      have hcast : (((M + 1 : ℕ) : ℝ)) ^ 16 = (((M + 1) ^ 16 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hcast]
      exact_mod_cast hMz
    have i1 : (((M + 1 : ℕ) : ℝ)) ^ 8 ≤ s1 := by
      rw [hs1]
      calc (((M + 1 : ℕ) : ℝ)) ^ 8 = Real.sqrt ((((M + 1 : ℕ) : ℝ)) ^ 16) := by
            rw [show ((((M + 1 : ℕ) : ℝ))) ^ 16 = ((((M + 1 : ℕ) : ℝ)) ^ 8) ^ 2 from by ring,
              Real.sqrt_sq (by positivity)]
        _ ≤ Real.sqrt (z : ℝ) := Real.sqrt_le_sqrt h0
    have i2 : (((M + 1 : ℕ) : ℝ)) ^ 4 ≤ s2 := by
      rw [hs2]
      calc (((M + 1 : ℕ) : ℝ)) ^ 4 = Real.sqrt ((((M + 1 : ℕ) : ℝ)) ^ 8) := by
            rw [show ((((M + 1 : ℕ) : ℝ))) ^ 8 = ((((M + 1 : ℕ) : ℝ)) ^ 4) ^ 2 from by ring,
              Real.sqrt_sq (by positivity)]
        _ ≤ Real.sqrt s1 := Real.sqrt_le_sqrt i1
    have i3 : (((M + 1 : ℕ) : ℝ)) ^ 2 ≤ s3 := by
      rw [hs3]
      calc (((M + 1 : ℕ) : ℝ)) ^ 2 = Real.sqrt ((((M + 1 : ℕ) : ℝ)) ^ 4) := by
            rw [show ((((M + 1 : ℕ) : ℝ))) ^ 4 = ((((M + 1 : ℕ) : ℝ)) ^ 2) ^ 2 from by ring,
              Real.sqrt_sq (by positivity)]
        _ ≤ Real.sqrt s2 := Real.sqrt_le_sqrt i2
    rw [hs4]
    calc (((M + 1 : ℕ) : ℝ)) = Real.sqrt ((((M + 1 : ℕ) : ℝ)) ^ 2) := by
          rw [Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt s3 := Real.sqrt_le_sqrt i3
  have hyM : M ≤ y := by
    rw [hydef]
    apply Nat.le_floor
    have h1 : ((M : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
      have hMnn : (0 : ℝ) ≤ ((M : ℕ) : ℝ) := Nat.cast_nonneg M
      push_cast
      linarith
    exact le_trans h1 hM1s4
  have hy1 : Y1 ≤ y :=
    le_trans (le_trans (le_trans (le_max_left Y1 Y2)
      (le_max_left (max Y1 Y2) Y3)) (le_max_left (max (max Y1 Y2) Y3) 1000)) hyM
  have hy2 : Y2 ≤ y :=
    le_trans (le_trans (le_max_right Y1 Y2)
      (le_max_left (max Y1 Y2) Y3)) (le_trans (le_max_left (max (max Y1 Y2) Y3) 1000) hyM)
  have hy3 : Y3 ≤ y :=
    le_trans (le_trans (le_max_right (max Y1 Y2) Y3)
      (le_max_left (max (max Y1 Y2) Y3) 1000)) hyM
  have hy1000 : 1000 ≤ y :=
    le_trans (le_max_right (max (max Y1 Y2) Y3) 1000) hyM
  -- logarithm comparison: log y ≥ log z / 32
  have hs4ge2 : (2 : ℝ) ≤ s4 := by
    have h1 : (2 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
      have hM1000 : 1000 ≤ M := le_max_right _ _
      have : (1000 : ℝ) ≤ ((M : ℕ) : ℝ) := by exact_mod_cast hM1000
      push_cast
      linarith
    linarith
  have hlog_s4 : Real.log s4 = Real.log (z : ℝ) / 16 := by
    rw [hs4, hs3, hs2, hs1,
      Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
      Real.log_sqrt (by positivity), Real.log_sqrt (le_of_lt hzpos)]
    ring
  have hy_ge : s4 / 2 ≤ (y : ℝ) := by
    have hfloor : s4 - 1 ≤ (y : ℝ) := by
      have := Nat.lt_floor_add_one s4
      linarith
    linarith
  have hly : Real.log (z : ℝ) / 32 ≤ Real.log (y : ℝ) := by
    have h1 : Real.log (s4 / 2) ≤ Real.log (y : ℝ) :=
      Real.log_le_log (by linarith) hy_ge
    have h2 : Real.log (s4 / 2) = Real.log (z : ℝ) / 16 - Real.log 2 := by
      rw [Real.log_div (ne_of_gt (by positivity : (0 : ℝ) < s4))
        (by norm_num : (2 : ℝ) ≠ 0), hlog_s4]
    have hlog2le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h32 : 32 * Real.log 2 ≤ Real.log (z : ℝ) := by linarith
    linarith
  have hlogy_pos : 0 < Real.log (y : ℝ) := by linarith
  -- the product window
  obtain ⟨hlo, hhi⟩ := hW y hy3
  have hoppos : 0 < oddProduct y := by
    have h1 : (0 : ℝ) < Real.exp (-18) := Real.exp_pos _
    have h2 : (0 : ℝ) < (Real.log (y : ℝ)) ^ ((-2.2 : ℝ)) :=
      Real.rpow_pos_of_pos hlogy_pos _
    have h3 : (0 : ℝ) < Real.exp (-18) * (Real.log (y : ℝ)) ^ ((-2.2 : ℝ)) :=
      mul_pos h1 h2
    linarith
  have hwin : (Real.log (y : ℝ)) ^ ((1.7 : ℝ))
      ≤ ∏ p ∈ bigPrimes y, (1 + 2 / ((p : ℝ) - 2)) := by
    rw [prod_one_add_gval_eq_inv_oddProduct]
    have hh := hhi
    rw [Real.rpow_neg (le_of_lt hlogy_pos)] at hh
    have hpos : (0 : ℝ) < (Real.log (y : ℝ)) ^ ((1.7 : ℝ)) :=
      Real.rpow_pos_of_pos hlogy_pos _
    rw [le_inv_comm₀ hpos hoppos]
    exact hh
  have hsharp := Gsf_sharp_lower_bound y 16 (by norm_num)
    (hE y hy1) (hV y hy2) hy1000 hwin z hz16
  -- final conversion
  have hlogz_pos : (0 : ℝ) < Real.log (z : ℝ) := by linarith
  have hconv : ((Real.log (z : ℝ)) / 32) ^ ((1.7 : ℝ))
      ≤ (Real.log (y : ℝ)) ^ ((1.7 : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hly (by norm_num)
  calc (7 / 8) / (32 : ℝ) ^ ((1.7 : ℝ)) * (Real.log (z : ℝ)) ^ ((1.7 : ℝ))
      = (7 / 8) * (((Real.log (z : ℝ)) / 32) ^ ((1.7 : ℝ))) := by
        rw [Real.div_rpow (le_of_lt hlogz_pos) (by norm_num : (0 : ℝ) ≤ 32)]
        ring
    _ ≤ (7 / 8) * (Real.log (y : ℝ)) ^ ((1.7 : ℝ)) :=
        mul_le_mul_of_nonneg_left hconv (by norm_num)
    _ ≤ Gsf z := hsharp


-- §h6: parametric versions (arbitrary precision)

open MeasureTheory intervalIntegral in
/-- Parametric Abel brick: relative-`o(eps)` asymptotics of the prime harmonic
sum for an arbitrary precision `eps > 0`. -/
theorem invPrimeSum_asymptotic_eps (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ y : ℕ in atTop,
      |invPrimeSumNat y - Real.log (Real.log y)| ≤ eps * Real.log (Real.log y) := by
  rcases le_total (1/10 : ℝ) eps with hbig | hsmall
  · filter_upwards [invPrimeSum_asymptotic, eventually_ge_atTop 100] with y hy hy100
    have h100 : (100 : ℕ) ≤ y := hy100
    have hyR : (100 : ℝ) ≤ (y : ℝ) := by exact_mod_cast h100
    have hlogy : (1 : ℝ) ≤ Real.log (y : ℝ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have hexp : Real.exp 1 ≤ (100 : ℝ) := by
        have h3 := Real.exp_one_lt_three
        linarith
      linarith
    have hLnn : (0 : ℝ) ≤ Real.log (Real.log (y : ℝ)) :=
      Real.log_nonneg hlogy
    have h2 := mul_le_mul_of_nonneg_right hbig hLnn
    have h3 : (1/10 : ℝ) * Real.log (Real.log (y : ℝ)) ≤ eps * Real.log (Real.log (y : ℝ)) :=
      mul_le_mul_of_nonneg_right hbig hLnn
    linarith
  · set e : ℝ := eps / 4 with he
    have he0 : 0 < e := by positivity
    have he_lt : e ≤ 1/40 := by
      have : eps / 4 ≤ (1/10) / 4 := by linarith
      linarith
    have he_le1 : e ≤ 1 := by linarith
    have he_eps : eps - e = 3 * eps / 4 := by rw [he]; ring
    have hdiff : 0 < eps - e := by linarith
    have hPNT : ∀ᶠ t : ℝ in atTop, |Chebyshev.theta t / t - 1| ≤ e := by
      have hball := Chebyshev.tendsto_theta_div_atTop.eventually
        (Metric.closedBall_mem_nhds (1 : ℝ) he0)
      filter_upwards [hball] with t ht
      rwa [Real.dist_eq] at ht
    obtain ⟨t0, ht0⟩ := eventually_atTop.1 (hPNT.and (eventually_gt_atTop (1 : ℝ)))
    set T : ℝ := max t0 100
    have hT0 : t0 ≤ T := le_max_left _ _
    have hT2 : (2 : ℝ) < T := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hT1 : (1 : ℝ) < T := by linarith
    set Kc : ℝ := (8 * (Real.log 4 * (Phi T - Phi 2) + |Phi T| + 1)) / (eps - e) with hKc
    set K : ℝ := max 1000 (Kc + 1) with hK
    have hKpos : (0 : ℝ) < K := by
      have : (1000 : ℝ) ≤ K := le_max_left _ _
      linarith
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
    have hεP : ∀ t ∈ Set.Ioc T (y : ℝ), |Chebyshev.theta t / t - 1| ≤ e := by
      intro t ht
      exact (ht0 t (le_trans hT0 ht.1.le)).1
    have hlow : ∀ t ∈ Set.Ioc T (y : ℝ), 1 - e ≤ Chebyshev.theta t / t := by
      intro t ht
      have h := (abs_le.mp (hεP t ht)).1
      linarith
    have hup : ∀ t ∈ Set.Ioc T (y : ℝ), Chebyshev.theta t / t ≤ 1 + e := by
      intro t ht
      have h := (abs_le.mp (hεP t ht)).2
      linarith
    have hεy : |Chebyshev.theta (y : ℝ) / (y : ℝ) - 1| ≤ e :=
      (ht0 (y : ℝ) (le_trans hT0 hyT)).1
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
    have hpq_eq : phi (y : ℝ) * Chebyshev.theta (y : ℝ)
        = (Chebyshev.theta (y : ℝ) / (y : ℝ)) / Real.log (y : ℝ) := by
      unfold phi
      field_simp
    have hεy1 : 1 - e ≤ Chebyshev.theta (y : ℝ) / (y : ℝ) := by
      have h := (abs_le.mp hεy).1
      linarith
    have hεy2 : Chebyshev.theta (y : ℝ) / (y : ℝ) ≤ 1 + e := by
      have h := (abs_le.mp hεy).2
      linarith
    have hpq_low' : (1 - e) * (Real.log (y : ℝ))⁻¹
        ≤ phi (y : ℝ) * Chebyshev.theta (y : ℝ) := by
      rw [hpq_eq]
      simp only [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hεy1 (inv_nonneg.mpr hlogyp.le)
    have hpq_up' : phi (y : ℝ) * Chebyshev.theta (y : ℝ)
        ≤ (1 + e) * (Real.log (y : ℝ))⁻¹ := by
      rw [hpq_eq]
      simp only [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hεy2 (inv_nonneg.mpr hlogyp.le)
    have hA0 : 0 ≤ Phi (y : ℝ) - Phi T := by
      have heq : Phi (y : ℝ) - Phi T = ∫ t in Set.Ioc T (y : ℝ), Psi t :=
        (integral_Psi_Ioc hT1 hyT).symm
      rw [heq]
      apply MeasureTheory.setIntegral_nonneg measurableSet_Ioc
      intro t ht
      exact (Psi_pos (by linarith [ht.1])).le
    have hB0 : 0 ≤ Real.log 4 * (Phi T - Phi 2) := by
      have heq : Phi T - Phi 2 = ∫ t in Set.Ioc (2 : ℝ) T, Psi t :=
        (integral_Psi_Ioc (by norm_num : (1 : ℝ) < 2) h2yT).symm
      have h4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
      have hnn : 0 ≤ ∫ t in Set.Ioc (2 : ℝ) T, Psi t := by
        apply MeasureTheory.setIntegral_nonneg measurableSet_Ioc
        intro t ht
        exact (Psi_pos (by linarith [ht.1])).le
      rw [heq]
      exact mul_nonneg h4.le hnn
    have hPhiY : Phi (y : ℝ)
        = Real.log (Real.log (y : ℝ)) - (Real.log (y : ℝ))⁻¹ := by
      unfold Phi
      rw [one_div]
    have hKc_le : Kc ≤ K := by
      have : Kc ≤ Kc + 1 := by linarith
      exact le_trans this (le_max_right _ _)
    have hBK : Real.log 4 * (Phi T - Phi 2) ≤ (eps - e) * K / 8 := by
      have h1 : Real.log 4 * (Phi T - Phi 2) ≤ Kc * (eps - e) / 8 := by
        rw [hKc]
        have hd := hdiff
        have hnum : Real.log 4 * (Phi T - Phi 2) * 8 ≤ 8 * (Real.log 4 * (Phi T - Phi 2) + |Phi T| + 1) := by
          nlinarith [abs_nonneg (Phi T), hB0]
        field_simp at hnum ⊢
        nlinarith
      have h2 : Kc * (eps - e) / 8 ≤ K * (eps - e) / 8 := by
        have hd : (0 : ℝ) ≤ (eps - e) / 8 := by linarith
        nlinarith [mul_le_mul_of_nonneg_right hKc_le hd]
      linarith
    have hΦTK : |Phi T| ≤ (eps - e) * K / 8 := by
      have h1 : |Phi T| ≤ Kc * (eps - e) / 8 := by
        rw [hKc]
        have hd := hdiff
        have hnum : |Phi T| * 8 ≤ 8 * (Real.log 4 * (Phi T - Phi 2) + |Phi T| + 1) := by
          nlinarith [abs_nonneg (Phi T), hB0]
        field_simp at hnum ⊢
        nlinarith
      have h2 : Kc * (eps - e) / 8 ≤ K * (eps - e) / 8 := by
        have hd : (0 : ℝ) ≤ (eps - e) / 8 := by linarith
        nlinarith [mul_le_mul_of_nonneg_right hKc_le hd]
      linarith
    have hub1 : invPrimeSumNat y ≤ (1 + e) * (Real.log (y : ℝ))⁻¹
        + Real.log 4 * (Phi T - Phi 2) + (1 + e) * (Phi (y : ℝ) - Phi T) := by
      linarith [hS, hpq_up', hsmall.1, hsmall.2, hbig]
    have hub2 : (1 + e) * (Real.log (y : ℝ))⁻¹
        + Real.log 4 * (Phi T - Phi 2) + (1 + e) * (Phi (y : ℝ) - Phi T)
        ≤ (1 + e) * Real.log (Real.log (y : ℝ))
          + Real.log 4 * (Phi T - Phi 2) + (1 + e) * |Phi T| := by
      have h2 : (1 + e) * (-(Phi T)) ≤ (1 + e) * |Phi T| :=
        mul_le_mul_of_nonneg_left (neg_le_abs (Phi T)) (by linarith)
      rw [hPhiY]
      linarith [h2]
    have hKterm : (1 + e) * |Phi T| ≤ (eps - e) * K / 4 := by
      have h1 : (1 + e) * |Phi T| ≤ (1 + e) * ((eps - e) * K / 8) :=
        mul_le_mul_of_nonneg_left hΦTK (by linarith)
      have h2 : (1 + e) * ((eps - e) * K / 8) ≤ 2 * ((eps - e) * K / 8) := by
        have hd : (0 : ℝ) ≤ (eps - e) * K / 8 := by
          have := hdiff; have := hKpos
          positivity
        nlinarith [mul_le_mul_of_nonneg_right (by linarith : (1:ℝ) + e ≤ 2) hd]
      linarith
    have hub3 : (1 + e) * Real.log (Real.log (y : ℝ))
        + Real.log 4 * (Phi T - Phi 2) + (1 + e) * |Phi T|
        ≤ (1 + eps) * Real.log (Real.log (y : ℝ)) := by
      have hL0 : (0 : ℝ) ≤ Real.log (Real.log (y : ℝ)) := by linarith
      have hKK : (eps - e) * K ≤ (eps - e) * Real.log (Real.log (y : ℝ)) :=
        mul_le_mul_of_nonneg_left hLK (le_of_lt hdiff)
      have hKf : (eps - e) * K / 4 ≤ (eps - e) * Real.log (Real.log (y : ℝ)) / 4 := by
        linarith
      have hK8 : (eps - e) * K / 8 ≤ (eps - e) * Real.log (Real.log (y : ℝ)) / 8 := by
        linarith
      have : Real.log 4 * (Phi T - Phi 2) ≤ (eps - e) * Real.log (Real.log (y : ℝ)) / 8 :=
        le_trans hBK hK8
      have h3 : (1 + e) * |Phi T| ≤ (eps - e) * Real.log (Real.log (y : ℝ)) / 4 :=
        le_trans hKterm hKf
      have hAB : Real.log 4 * (Phi T - Phi 2) + (1 + e) * |Phi T|
          ≤ (eps - e) * Real.log (Real.log (y : ℝ)) * (1/8 + 1/4) := by
        linarith
      have h34 : (eps - e) * Real.log (Real.log (y : ℝ)) * (1/8 + 1/4)
          ≤ (eps - e) * Real.log (Real.log (y : ℝ)) := by
        have hd : (0 : ℝ) ≤ (eps - e) * Real.log (Real.log (y : ℝ)) :=
          mul_nonneg (le_of_lt hdiff) hL0
        nlinarith
      linarith
    have hlb1 : (1 - e) * (Real.log (y : ℝ))⁻¹
        - Real.log 4 * (Phi T - Phi 2) + (1 - e) * (Phi (y : ℝ) - Phi T)
        ≤ invPrimeSumNat y := by
      linarith [hS, hpq_low', hsmall.1, hbig']
    have hlb2 : (1 - e) * Real.log (Real.log (y : ℝ))
        - Real.log 4 * (Phi T - Phi 2) - (1 - e) * |Phi T|
        ≤ (1 - e) * (Real.log (y : ℝ))⁻¹
          - Real.log 4 * (Phi T - Phi 2) + (1 - e) * (Phi (y : ℝ) - Phi T) := by
      have h2 : (1 - e) * Phi T ≤ (1 - e) * |Phi T| :=
        mul_le_mul_of_nonneg_left (le_abs_self (Phi T)) (by linarith)
      rw [hPhiY]
      linarith [h2]
    have hlb3 : (1 - eps) * Real.log (Real.log (y : ℝ))
        ≤ (1 - e) * Real.log (Real.log (y : ℝ))
          - Real.log 4 * (Phi T - Phi 2) - (1 - e) * |Phi T| := by
      have hL0 : (0 : ℝ) ≤ Real.log (Real.log (y : ℝ)) := by linarith
      have hKK : (eps - e) * K ≤ (eps - e) * Real.log (Real.log (y : ℝ)) :=
        mul_le_mul_of_nonneg_left hLK (le_of_lt hdiff)
      have hKf : (eps - e) * K / 4 ≤ (eps - e) * Real.log (Real.log (y : ℝ)) / 4 := by
        linarith
      have hK8 : (eps - e) * K / 8 ≤ (eps - e) * Real.log (Real.log (y : ℝ)) / 8 := by
        linarith
      have h1 : Real.log 4 * (Phi T - Phi 2) ≤ (eps - e) * Real.log (Real.log (y : ℝ)) / 8 :=
        le_trans hBK hK8
      have h2 : (1 - e) * |Phi T| ≤ (eps - e) * Real.log (Real.log (y : ℝ)) / 4 := by
        have h1' : (1 - e) * |Phi T| ≤ 1 * |Phi T| := by
          nlinarith [abs_nonneg (Phi T), he_le1]
        have h2' : (1 : ℝ) * |Phi T| ≤ (eps - e) * K / 8 := by
          linarith
        have h3' : (eps - e) * K / 8 ≤ (eps - e) * Real.log (Real.log (y : ℝ)) / 8 := hK8
        have h4' : (eps - e) * Real.log (Real.log (y : ℝ)) / 8
            ≤ (eps - e) * Real.log (Real.log (y : ℝ)) / 4 := by
          have hd : (0 : ℝ) ≤ (eps - e) * Real.log (Real.log (y : ℝ)) :=
            mul_nonneg (le_of_lt hdiff) hL0
          linarith
        linarith
      have hAB : Real.log 4 * (Phi T - Phi 2) + (1 - e) * |Phi T|
          ≤ (eps - e) * Real.log (Real.log (y : ℝ)) * (1/8 + 1/4) := by
        linarith
      have h34 : (eps - e) * Real.log (Real.log (y : ℝ)) * (1/8 + 1/4)
          ≤ (eps - e) * Real.log (Real.log (y : ℝ)) := by
        have hd : (0 : ℝ) ≤ (eps - e) * Real.log (Real.log (y : ℝ)) :=
          mul_nonneg (le_of_lt hdiff) hL0
        nlinarith
      linarith
    have hubf : invPrimeSumNat y - Real.log (Real.log (y : ℝ))
        ≤ eps * Real.log (Real.log (y : ℝ)) := by
      linarith [hub1, hub2, hub3]
    have hlbf : -(eps * Real.log (Real.log (y : ℝ)))
        ≤ invPrimeSumNat y - Real.log (Real.log (y : ℝ)) := by
      linarith [hlb1, hlb2, hlb3]
    exact abs_le.mpr ⟨hlbf, hubf⟩

/-- Parametric product window (upper side): for every `eta > 0`, eventually
`oddProduct y ≤ (log y)^(-(2 - eta))`. -/
theorem oddProduct_upper_eps (eta : ℝ) (heta : 0 < eta) :
    ∃ X : ℕ, ∀ y ≥ X,
      oddProduct y ≤ (Real.log (y : ℝ)) ^ ((-(2 - eta) : ℝ)) := by
  set e : ℝ := eta / 4 with he
  have he0 : 0 < e := by positivity
  have he_eta : eta - 2 * e = eta / 2 := by rw [he]; ring
  have hLbig : ∀ᶠ y : ℕ in atTop, max (4 / eta) 1 ≤ Real.log (Real.log (y : ℝ)) := by
    set Kb : ℝ := max (4 / eta) 1
    have hKb1 : (1 : ℝ) ≤ Kb := le_max_right _ _
    refine eventually_atTop.2 ⟨⌈Real.exp (Real.exp Kb)⌉₊ + 2, fun y hy => ?_⟩
    have hyK : ⌈Real.exp (Real.exp Kb)⌉₊ ≤ y := by omega
    have hyE : Real.exp (Real.exp Kb) ≤ (y : ℝ) := by
      have h1 : Real.exp (Real.exp Kb) ≤ (⌈Real.exp (Real.exp Kb)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈Real.exp (Real.exp Kb)⌉₊ : ℕ) : ℝ) ≤ (y : ℝ) := by
        exact_mod_cast hyK
      linarith
    have hlogEK : Real.exp Kb ≤ Real.log (y : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos (Real.exp Kb)) hyE
      rwa [Real.log_exp] at h
    have h := Real.log_le_log (Real.exp_pos Kb) hlogEK
    rwa [Real.log_exp] at h
  obtain ⟨X, hX⟩ := eventually_atTop.1
    ((invPrimeSum_asymptotic_eps e he0).and (hLbig.and (eventually_ge_atTop 5)))
  refine ⟨X, fun y hy => ?_⟩
  obtain ⟨hSy, hLy, hy5⟩ := hX y hy
  have hy3 : 3 ≤ y := by omega
  have hy1 : (1 : ℝ) < (y : ℝ) := by
    have : (1 : ℕ) < y := by omega
    exact_mod_cast this
  have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos hy1
  set L : ℝ := Real.log (Real.log (y : ℝ)) with hLdef
  have habs := abs_le.mp hSy
  have hS_low : (1 - e) * L ≤ invPrimeSumNat y := by
    have h := habs.1
    rw [hLdef]
    linarith
  have hsq : ∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
      (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p _ _ => by positivity)) (sum_inv_sq_range y)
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
  have hterm_up : Real.log (oddProduct y)
      ≤ ∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
          (-(2 / (p : ℝ))) := by
    rw [hlog]
    apply Finset.sum_le_sum
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact (log_one_sub_two_div_bounds hp.2.1 hp.2.2).2
  have hsum_eq2 : ∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
        (-(2 / (p : ℝ)))
      = -2 * (∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
            (p : ℝ)⁻¹) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hlog_up : Real.log (oddProduct y)
      ≤ -2 * (∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
            (p : ℝ)⁻¹) :=
    hterm_up.trans hsum_eq2.le
  have hS5 : (∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
        (p : ℝ)⁻¹) = invPrimeSumNat y - (1/2 + 1/3) := by
    linarith [invPrimeSum_eq_five hy3]
  have hLy2 : (4 / eta) ≤ L := le_trans (le_max_left _ _) hLy
  have hetaL : (5/3 : ℝ) ≤ (eta - 2 * e) * L := by
    rw [he_eta]
    have h1 : (eta / 2) * (4 / eta) = 2 := by
      field_simp
      ring
    have h2 : (eta / 2) * (4 / eta) ≤ (eta / 2) * L := by
      apply mul_le_mul_of_nonneg_left hLy2 (by positivity)
    linarith
  have hmain : Real.log (oddProduct y) ≤ (-(2 - eta)) * L := by
    have h1 : -2 * (invPrimeSumNat y - (1/2 + 1/3)) ≤ -2 * ((1 - e) * L - (1/2 + 1/3)) := by
      have : (1 - e) * L ≤ invPrimeSumNat y := hS_low
      linarith
    have h2 : -2 * ((1 - e) * L - (1/2 + 1/3)) ≤ (-(2 - eta)) * L := by
      linarith [hetaL]
    calc Real.log (oddProduct y)
        ≤ -2 * (∑ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p),
              (p : ℝ)⁻¹) := hlog_up
      _ = -2 * (invPrimeSumNat y - (1/2 + 1/3)) := by rw [hS5]
      _ ≤ (-(2 - eta)) * L := h1.trans h2
  have hrpow : (Real.log (y : ℝ)) ^ ((-(2 - eta) : ℝ)) = Real.exp ((-(2 - eta)) * L) := by
    rw [Real.rpow_def_of_pos hlogy]
    congr 1
    rw [hLdef]
    ring
  rw [hrpow, ← Real.exp_log hprod_pos]
  exact Real.exp_le_exp.mpr hmain

-- §h7: parametric assembly and the final arbitrary-exponent theorem

lemma Gsf_ge_one (z : ℕ) (hz : 1 ≤ z) : 1 ≤ Gsf z := by
  have hmem : 1 ∈ (Finset.range (z + 1)).filter (fun k => 0 < k ∧ Squarefree k ∧ k % 2 = 1) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by norm_num, squarefree_one, by norm_num⟩
  have h := Finset.single_le_sum (f := gval) (fun k _ => gval_nonneg k) hmem
  rwa [gval_one] at h

/-- Parametric sharp assembly. -/
theorem Gsf_sharp_lower_bound_eps (eta : ℝ) (y t : ℕ) (ht : 10 ≤ t)
    (hE : ∑ p ∈ bigPrimes y, (2 / (p : ℝ)) * Real.log (p : ℝ)
      ≤ 4 * Real.log (y : ℝ))
    (hV : ∑ p ∈ bigPrimes y, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ)))
        * (Real.log (p : ℝ)) ^ 2 ≤ 4 * (Real.log (y : ℝ)) ^ 2)
    (hy : 1000 ≤ y)
    (hwin : (Real.log (y : ℝ)) ^ ((2 - eta : ℝ))
      ≤ ∏ p ∈ bigPrimes y, (1 + 2 / ((p : ℝ) - 2)))
    (z : ℕ) (hz : y ^ t ≤ z) :
    (7 / 8) * (Real.log (y : ℝ)) ^ ((2 - eta : ℝ)) ≤ Gsf z := by
  have hhw := tail_chebyshev y t ht hE hV hy
  have hshort := Gsf_ge_divisor_partial z y
  have hsplit : (∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors.filter (fun d => d ≤ z), gval d)
      + (∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors.filter (fun d => z < d), gval d)
      = ∏ p ∈ bigPrimes y, (1 + 2 / ((p : ℝ) - 2)) := by
    rw [Finset.sum_filter, Finset.sum_filter,
      ← euler_sum_prod (bigPrimes y) (bigPrimes_prime y),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hle : d ≤ z
    · rw [if_pos hle, if_neg (not_lt.mpr hle)]
      ring
    · rw [if_neg hle, if_pos (lt_of_not_ge hle)]
      ring
  have hmono : (∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors.filter (fun d => z < d), gval d)
      ≤ ∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors.filter (fun d => y ^ t < d), gval d := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨hdS, hdgt⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨hdS, lt_of_le_of_lt hz hdgt⟩
    · intro d _ _
      exact gval_nonneg d
  have hGsf : ∏ p ∈ bigPrimes y, (1 + 2 / ((p : ℝ) - 2))
      - ∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors.filter (fun d => y ^ t < d), gval d
      ≤ Gsf z := by
    linarith
  have h78 : (7 / 8) * ∏ p ∈ bigPrimes y, (1 + 2 / ((p : ℝ) - 2)) ≤ Gsf z := by
    linarith [hhw]
  have hfin : (7 / 8) * (Real.log (y : ℝ)) ^ ((2 - eta : ℝ))
      ≤ (7 / 8) * ∏ p ∈ bigPrimes y, (1 + 2 / ((p : ℝ) - 2)) :=
    mul_le_mul_of_nonneg_left hwin (by norm_num)
  exact hfin.trans h78

/-- The main construction for exponents in the interval up to two. -/
theorem Gsf_power_lower_aux (eta : ℝ) (heta : 0 < eta) (h2 : 0 ≤ 2 - eta) :
    ∃ c : ℝ, 0 < c ∧ ∃ Z : ℕ, ∀ z ≥ Z,
      c * (Real.log (z : ℝ)) ^ ((2 - eta : ℝ)) ≤ Gsf z := by
  obtain ⟨Y1, hE⟩ := E_le_eventually
  obtain ⟨Y2, hV⟩ := V_le_eventually
  obtain ⟨Y3, hW⟩ := oddProduct_upper_eps eta heta
  set M : ℕ := max (max (max Y1 Y2) Y3) 1000 with hM
  refine ⟨(7 / 8) / (32 : ℝ) ^ ((2 - eta : ℝ)), by positivity,
    ⌈Real.exp 100⌉₊ + (M + 1) ^ 16, ?_⟩
  intro z hz
  have hzexp : Real.exp 100 ≤ (z : ℝ) := by
    have h1 : Real.exp 100 ≤ ((⌈Real.exp 100⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp 100⌉₊ : ℕ) : ℝ) ≤ (z : ℝ) := by
      have hle : ⌈Real.exp 100⌉₊ ≤ ⌈Real.exp 100⌉₊ + (M + 1) ^ 16 :=
        Nat.le_add_right _ _
      exact_mod_cast le_trans hle hz
    exact le_trans h1 h2
  have hlogz100 : (100 : ℝ) ≤ Real.log (z : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 100) hzexp
    rwa [Real.log_exp] at this
  have hzpos : (0 : ℝ) < (z : ℝ) := by
    have h100 : (0 : ℝ) < Real.exp 100 := Real.exp_pos 100
    linarith
  have hMz : (M + 1) ^ 16 ≤ z := le_trans (Nat.le_add_left _ _) hz
  set s1 : ℝ := Real.sqrt (z : ℝ) with hs1
  set s2 : ℝ := Real.sqrt s1 with hs2
  set s3 : ℝ := Real.sqrt s2 with hs3
  set s4 : ℝ := Real.sqrt s3 with hs4
  set y : ℕ := ⌊s4⌋₊ with hydef
  have hy_s4 : (y : ℝ) ≤ s4 := by
    rw [hydef]
    exact Nat.floor_le (by positivity)
  have h16 : (y : ℝ) ^ 16 ≤ (z : ℝ) := by
    have e1 : (y : ℝ) ^ 2 ≤ s3 := by
      calc (y : ℝ) ^ 2 ≤ s4 ^ 2 := pow_le_pow_left₀ (by positivity) hy_s4 2
        _ = s3 := by rw [hs4]; exact Real.sq_sqrt (by positivity)
    have e2 : (y : ℝ) ^ 4 ≤ s2 := by
      calc (y : ℝ) ^ 4 = ((y : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ s3 ^ 2 := pow_le_pow_left₀ (by positivity) e1 2
        _ = s2 := by rw [hs3]; exact Real.sq_sqrt (by positivity)
    have e3 : (y : ℝ) ^ 8 ≤ s1 := by
      calc (y : ℝ) ^ 8 = ((y : ℝ) ^ 4) ^ 2 := by ring
        _ ≤ s2 ^ 2 := pow_le_pow_left₀ (by positivity) e2 2
        _ = s1 := by rw [hs2]; exact Real.sq_sqrt (by positivity)
    calc (y : ℝ) ^ 16 = ((y : ℝ) ^ 8) ^ 2 := by ring
      _ ≤ s1 ^ 2 := pow_le_pow_left₀ (by positivity) e3 2
      _ = (z : ℝ) := by rw [hs1]; exact Real.sq_sqrt (le_of_lt hzpos)
  have hz16 : y ^ 16 ≤ z := by exact_mod_cast h16
  have hM1s4 : ((M + 1 : ℕ) : ℝ) ≤ s4 := by
    have h0 : (((M + 1 : ℕ) : ℝ)) ^ 16 ≤ (z : ℝ) := by
      have hcast : (((M + 1 : ℕ) : ℝ)) ^ 16 = (((M + 1) ^ 16 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hcast]
      exact_mod_cast hMz
    have i1 : (((M + 1 : ℕ) : ℝ)) ^ 8 ≤ s1 := by
      rw [hs1]
      calc (((M + 1 : ℕ) : ℝ)) ^ 8 = Real.sqrt ((((M + 1 : ℕ) : ℝ)) ^ 16) := by
            rw [show ((((M + 1 : ℕ) : ℝ))) ^ 16 = ((((M + 1 : ℕ) : ℝ)) ^ 8) ^ 2 from by ring,
              Real.sqrt_sq (by positivity)]
        _ ≤ Real.sqrt (z : ℝ) := Real.sqrt_le_sqrt h0
    have i2 : (((M + 1 : ℕ) : ℝ)) ^ 4 ≤ s2 := by
      rw [hs2]
      calc (((M + 1 : ℕ) : ℝ)) ^ 4 = Real.sqrt ((((M + 1 : ℕ) : ℝ)) ^ 8) := by
            rw [show ((((M + 1 : ℕ) : ℝ))) ^ 8 = ((((M + 1 : ℕ) : ℝ)) ^ 4) ^ 2 from by ring,
              Real.sqrt_sq (by positivity)]
        _ ≤ Real.sqrt s1 := Real.sqrt_le_sqrt i1
    have i3 : (((M + 1 : ℕ) : ℝ)) ^ 2 ≤ s3 := by
      rw [hs3]
      calc (((M + 1 : ℕ) : ℝ)) ^ 2 = Real.sqrt ((((M + 1 : ℕ) : ℝ)) ^ 4) := by
            rw [show ((((M + 1 : ℕ) : ℝ))) ^ 4 = ((((M + 1 : ℕ) : ℝ)) ^ 2) ^ 2 from by ring,
              Real.sqrt_sq (by positivity)]
        _ ≤ Real.sqrt s2 := Real.sqrt_le_sqrt i2
    rw [hs4]
    calc (((M + 1 : ℕ) : ℝ)) = Real.sqrt ((((M + 1 : ℕ) : ℝ)) ^ 2) := by
          rw [Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt s3 := Real.sqrt_le_sqrt i3
  have hyM : M ≤ y := by
    rw [hydef]
    apply Nat.le_floor
    have h1 : ((M : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
      have hMnn : (0 : ℝ) ≤ ((M : ℕ) : ℝ) := Nat.cast_nonneg M
      push_cast
      linarith
    exact le_trans h1 hM1s4
  have hy1 : Y1 ≤ y :=
    le_trans (le_trans (le_trans (le_max_left Y1 Y2)
      (le_max_left (max Y1 Y2) Y3)) (le_max_left (max (max Y1 Y2) Y3) 1000)) hyM
  have hy2 : Y2 ≤ y :=
    le_trans (le_trans (le_max_right Y1 Y2)
      (le_max_left (max Y1 Y2) Y3)) (le_trans (le_max_left (max (max Y1 Y2) Y3) 1000) hyM)
  have hy3 : Y3 ≤ y :=
    le_trans (le_trans (le_max_right (max Y1 Y2) Y3)
      (le_max_left (max (max Y1 Y2) Y3) 1000)) hyM
  have hy1000 : 1000 ≤ y :=
    le_trans (le_max_right (max (max Y1 Y2) Y3) 1000) hyM
  have hs4ge2 : (2 : ℝ) ≤ s4 := by
    have h1 : (2 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
      have hM1000 : 1000 ≤ M := le_max_right _ _
      have : (1000 : ℝ) ≤ ((M : ℕ) : ℝ) := by exact_mod_cast hM1000
      push_cast
      linarith
    linarith
  have hlog_s4 : Real.log s4 = Real.log (z : ℝ) / 16 := by
    rw [hs4, hs3, hs2, hs1,
      Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
      Real.log_sqrt (by positivity), Real.log_sqrt (le_of_lt hzpos)]
    ring
  have hy_ge : s4 / 2 ≤ (y : ℝ) := by
    have hfloor : s4 - 1 ≤ (y : ℝ) := by
      have := Nat.lt_floor_add_one s4
      linarith
    linarith
  have hly : Real.log (z : ℝ) / 32 ≤ Real.log (y : ℝ) := by
    have h1 : Real.log (s4 / 2) ≤ Real.log (y : ℝ) :=
      Real.log_le_log (by linarith) hy_ge
    have h2 : Real.log (s4 / 2) = Real.log (z : ℝ) / 16 - Real.log 2 := by
      rw [Real.log_div (ne_of_gt (by positivity : (0 : ℝ) < s4))
        (by norm_num : (2 : ℝ) ≠ 0), hlog_s4]
    have hlog2le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h32 : 32 * Real.log 2 ≤ Real.log (z : ℝ) := by linarith
    linarith
  have hlogy_pos : 0 < Real.log (y : ℝ) := by linarith
  have hhi := hW y hy3
  have hoppos : 0 < oddProduct y := by
    rw [oddProduct_eq_prod]
    apply Finset.prod_pos
    intro p hp
    have h2p : (2 : ℝ) < (p : ℝ) := by
      have h : (2 : ℕ) < p := by
        have h5 := bigPrimes_five y p hp
        omega
      exact_mod_cast h
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have : 2 / (p : ℝ) < 1 := by
      rw [div_lt_one hp0]
      linarith
    linarith
  have hwin : (Real.log (y : ℝ)) ^ ((2 - eta : ℝ))
      ≤ ∏ p ∈ bigPrimes y, (1 + 2 / ((p : ℝ) - 2)) := by
    rw [prod_one_add_gval_eq_inv_oddProduct]
    have hh := hhi
    rw [show (-(2 - eta) : ℝ) = -((2 - eta : ℝ)) by ring] at hh
    rw [Real.rpow_neg (le_of_lt hlogy_pos)] at hh
    have hpos : (0 : ℝ) < (Real.log (y : ℝ)) ^ ((2 - eta : ℝ)) :=
      Real.rpow_pos_of_pos hlogy_pos _
    rw [le_inv_comm₀ hpos hoppos]
    exact hh
  have hsharp := Gsf_sharp_lower_bound_eps eta y 16 (by norm_num)
    (hE y hy1) (hV y hy2) hy1000 hwin z hz16
  have hlogz_pos : (0 : ℝ) < Real.log (z : ℝ) := by linarith
  have hconv : ((Real.log (z : ℝ)) / 32) ^ ((2 - eta : ℝ))
      ≤ (Real.log (y : ℝ)) ^ ((2 - eta : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hly h2
  calc (7 / 8) / (32 : ℝ) ^ ((2 - eta : ℝ)) * (Real.log (z : ℝ)) ^ ((2 - eta : ℝ))
      = (7 / 8) * (((Real.log (z : ℝ)) / 32) ^ ((2 - eta : ℝ))) := by
        rw [Real.div_rpow (le_of_lt hlogz_pos) (by norm_num : (0 : ℝ) ≤ 32)]
        ring
    _ ≤ (7 / 8) * (Real.log (y : ℝ)) ^ ((2 - eta : ℝ)) :=
        mul_le_mul_of_nonneg_left hconv (by norm_num)
    _ ≤ Gsf z := hsharp

/-- The parametric blueprint goal: for every positive `eta`, `Gsf z` dominates
a positive constant times `(log z)^(2 - eta)` eventually, unconditionally. -/
theorem Gsf_log_power_lower_eps (eta : ℝ) (heta : 0 < eta) :
    ∃ c : ℝ, 0 < c ∧ ∃ Z : ℕ, ∀ z ≥ Z,
      c * (Real.log (z : ℝ)) ^ ((2 - eta : ℝ)) ≤ Gsf z := by
  rcases le_total eta 2 with hle2 | hgt2
  · exact Gsf_power_lower_aux eta heta (by linarith)
  · refine ⟨1, one_pos, max (⌈Real.exp 1⌉₊ + 1) 1, ?_⟩
    intro z hz
    have hz1 : 1 ≤ z := le_trans (le_max_right _ _) hz
    have hGsf1 : 1 ≤ Gsf z := Gsf_ge_one z hz1
    have hz' : ⌈Real.exp 1⌉₊ + 1 ≤ z := le_trans (le_max_left _ _) hz
    have hlog1 : (1 : ℝ) ≤ Real.log (z : ℝ) := by
      have h2 : Real.exp 1 ≤ ((⌈Real.exp 1⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
      have h3 : ((⌈Real.exp 1⌉₊ : ℕ) : ℝ) ≤ ((⌈Real.exp 1⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      have h4 : ((⌈Real.exp 1⌉₊ + 1 : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz'
      have h5 : Real.exp 1 ≤ (z : ℝ) := by linarith
      rw [Real.le_log_iff_exp_le (by positivity)]
      exact h5
    have hlogz_pos : (0 : ℝ) < Real.log (z : ℝ) := by linarith
    have hr : (Real.log (z : ℝ)) ^ ((2 - eta : ℝ)) ≤ 1 := by
      rw [show (2 - eta : ℝ) = -((eta - 2 : ℝ)) by ring,
        Real.rpow_neg (le_of_lt hlogz_pos)]
      have hbase : (1 : ℝ) ≤ (Real.log (z : ℝ)) ^ ((eta - 2 : ℝ)) :=
        Real.one_le_rpow hlog1 (by linarith)
      exact inv_le_one_of_one_le₀ hbase
    have hone : 1 * (Real.log (z : ℝ)) ^ ((2 - eta : ℝ))
        = (Real.log (z : ℝ)) ^ ((2 - eta : ℝ)) := one_mul _
    rw [hone]
    exact le_trans hr hGsf1

end SieveG

end Conjectures.Goldbach.GsfLogPowerLower_aux

namespace Conjectures.Goldbach

open GsfLogPowerLower_aux

/-- Root theorem of the module: the fixed-exponent instance
`c * (log z)^(1.7) <= Gsf z` together with the parametric form
`0 < eta -> c * (log z)^(2 - eta) <= Gsf z` eventually. -/
theorem GsfLogPowerLower :
    (∃ c : ℝ, 0 < c ∧ ∃ Z : ℕ, ∀ z ≥ Z,
        c * (Real.log (z : ℝ)) ^ ((1.7 : ℝ)) ≤ SieveG.Gsf z)
      ∧ (∀ (eta : ℝ), 0 < eta → ∃ c : ℝ, 0 < c ∧ ∃ Z : ℕ, ∀ z ≥ Z,
          c * (Real.log (z : ℝ)) ^ ((2 - eta : ℝ)) ≤ SieveG.Gsf z) :=
  ⟨SieveG.Gsf_log_power_lower, SieveG.Gsf_log_power_lower_eps⟩

end Conjectures.Goldbach
