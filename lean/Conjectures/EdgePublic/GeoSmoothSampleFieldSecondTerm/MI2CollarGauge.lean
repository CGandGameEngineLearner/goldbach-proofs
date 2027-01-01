import Mathlib
import Conjectures.EdgePublic.GeoSmoothSampleFieldSecondTerm.MI2PeriodicVortex

open MeasureTheory Filter Topology

namespace GeoSampleMI1

open GeoFreeBdy GeoFreeBdy.IntReg GeoMovingDisc

/-!
# Collar Gauge & Periodic Angular Potential for `(MI2)`

This module builds the exact zero-flux-mismatch collar gauge needed to glue a minimizer
`U_s` in radial gauge on `B(0, ρ)` to the periodic vortex lattice `pLat` at constant average
magnetic field `b_avg = (1 / (π ρ²)) ∫_{B(0, ρ)} B_s`:
1. `powUnit k w`: globally `C^∞` smooth unit-circle power equal to `(w / ‖w‖)^k` for `‖w‖ ≥ 3/8`.
2. `aLatSym1/aLatSym2/pLatSym`: symmetric-gauge conversion of `(pLat, aLat1, aLat2)` with exact
   covariant energy preservation.
3. `gammaAngle` & `PhiAngle`: exact `2π`-periodic smooth angular potential solving
   `∂_θ γ(θ) = ∫_0^ρ s (B_s(s e^{iθ}) - b_avg) ds`, globally `C^∞` on `ℂ` via radial cutoff.
4. `A_int = aLatSym(b_avg) + ∇PhiAngle`, `A_test = (1 - s₁) A_int + s₁ A_rad` with:
   - `curl A_int = b_avg` everywhere (so Jensen cancels the interior magnetic energy),
   - `‖A_rad - A_int‖ ≤ 4 / Q` and `|curl A_test - 1| ≤ 4 C_r + 4` on the outer `1/Q` collar,
   - `eCol = exp(i PhiAngle) * powUnit k` reducing the collar connection to `A_col` with `‖A_col‖ ≤ 5`.
-/

/-- Smooth unit vector `u(w) = w / smNorm' w`, equal to `w / ‖w‖` for `‖w‖ ≥ 3/8`. -/
noncomputable def smUnit (w : ℂ) : ℂ := w / (smNorm' w : ℂ)

lemma contDiff_smUnit : ContDiff ℝ smTop smUnit := by
  have heq : smUnit = fun w => w * (Complex.ofRealCLM ((smNorm' w)⁻¹)) :=
    funext fun w => by dsimp [smUnit]; rw [Complex.ofReal_inv, div_eq_mul_inv]
  rw [heq]
  exact contDiff_id.mul (Complex.ofRealCLM.contDiff.comp (contDiff_smNorm'.inv fun w => (smNorm'_pos w).ne'))

lemma smUnit_eq_div_norm {w : ℂ} (hw : 3 / 8 ≤ ‖w‖) : smUnit w = w / (‖w‖ : ℂ) := by
  dsimp [smUnit]; rw [smNorm'_eq_norm hw]

lemma smUnit_norm_eq_one {w : ℂ} (hw : 3 / 8 ≤ ‖w‖) : ‖smUnit w‖ = 1 := by
  rw [smUnit_eq_div_norm hw, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
      div_self (by linarith only [hw] : ‖w‖ ≠ 0)]

/-- Smooth globally-defined integer power equal to `(w / ‖w‖)^k` for `‖w‖ ≥ 3/8`. -/
noncomputable def powUnit (k : ℤ) (w : ℂ) : ℂ :=
  if 0 ≤ k then (smUnit w) ^ k.toNat else (starRingEnd ℂ (smUnit w)) ^ (-k).toNat

private lemma hasDerivAt_cdx_g {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z + (t : ℂ))) (cdx f z) 0 := by
  have hlin : DifferentiableAt ℝ (fun t : ℝ => z + (t : ℂ)) 0 :=
    (differentiableAt_const z).add Complex.ofRealCLM.differentiableAt
  exact ((by simpa using hf : DifferentiableAt ℝ f (z + ((0 : ℝ) : ℂ))).comp (0 : ℝ) hlin).hasDerivAt

private lemma hasDerivAt_cdy_g {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z + Complex.I * (t : ℂ))) (cdy f z) 0 := by
  have hlin : DifferentiableAt ℝ (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
    (differentiableAt_const z).add
      ((differentiableAt_const Complex.I).mul Complex.ofRealCLM.differentiableAt)
  exact ((by simpa using hf : DifferentiableAt ℝ f (z + Complex.I * ((0 : ℝ) : ℂ))).comp (0 : ℝ) hlin).hasDerivAt

private lemma hasDerivAt_dx_g {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z + (t : ℂ))) (dx f z) 0 := by
  have hlin : DifferentiableAt ℝ (fun t : ℝ => z + (t : ℂ)) 0 :=
    (differentiableAt_const z).add Complex.ofRealCLM.differentiableAt
  exact ((by simpa using hf : DifferentiableAt ℝ f (z + ((0 : ℝ) : ℂ))).comp (0 : ℝ) hlin).hasDerivAt

private lemma hasDerivAt_dy_g {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z + Complex.I * (t : ℂ))) (dy f z) 0 := by
  have hlin : DifferentiableAt ℝ (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
    (differentiableAt_const z).add
      ((differentiableAt_const Complex.I).mul Complex.ofRealCLM.differentiableAt)
  exact ((by simpa using hf : DifferentiableAt ℝ f (z + Complex.I * ((0 : ℝ) : ℂ))).comp (0 : ℝ) hlin).hasDerivAt

private lemma dx_add_g {f g : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g) (w : ℂ) :
    dx (fun z => f z + g z) w = dx f w + dx g w :=
  ((hasDerivAt_dx_g (hf.differentiable smTop_ne_zero w)).add
    (hasDerivAt_dx_g (hg.differentiable smTop_ne_zero w))).deriv

private lemma dy_add_g {f g : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g) (w : ℂ) :
    dy (fun z => f z + g z) w = dy f w + dy g w :=
  ((hasDerivAt_dy_g (hf.differentiable smTop_ne_zero w)).add
    (hasDerivAt_dy_g (hg.differentiable smTop_ne_zero w))).deriv

private lemma dx_sub_g {f g : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g) (w : ℂ) :
    dx (fun z => f z - g z) w = dx f w - dx g w :=
  ((hasDerivAt_dx_g (hf.differentiable smTop_ne_zero w)).sub
    (hasDerivAt_dx_g (hg.differentiable smTop_ne_zero w))).deriv

private lemma dy_sub_g {f g : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g) (w : ℂ) :
    dy (fun z => f z - g z) w = dy f w - dy g w :=
  ((hasDerivAt_dy_g (hf.differentiable smTop_ne_zero w)).sub
    (hasDerivAt_dy_g (hg.differentiable smTop_ne_zero w))).deriv

private lemma dx_mul_g {f g : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g) (w : ℂ) :
    dx (fun z => f z * g z) w = dx f w * g w + f w * dx g w := by
  have h := ((hasDerivAt_dx_g (hf.differentiable smTop_ne_zero w)).mul
    (hasDerivAt_dx_g (hg.differentiable smTop_ne_zero w))).deriv
  change dx (fun z => f z * g z) w = _ at h
  simpa only [Complex.ofReal_zero, add_zero] using h

private lemma dy_mul_g {f g : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g) (w : ℂ) :
    dy (fun z => f z * g z) w = dy f w * g w + f w * dy g w := by
  have h := ((hasDerivAt_dy_g (hf.differentiable smTop_ne_zero w)).mul
    (hasDerivAt_dy_g (hg.differentiable smTop_ne_zero w))).deriv
  change dy (fun z => f z * g z) w = _ at h
  simpa only [Complex.ofReal_zero, mul_zero, add_zero] using h

lemma contDiff_powUnit (k : ℤ) : ContDiff ℝ smTop (powUnit k) := by
  by_cases hk : 0 ≤ k
  · have h : powUnit k = fun w => (smUnit w) ^ k.toNat := funext fun w => by simp [powUnit, hk]
    rw [h]; exact contDiff_smUnit.pow _
  · have h : powUnit k = fun w => (starRingEnd ℂ (smUnit w)) ^ (-k).toNat := funext fun w => by simp [powUnit, hk]
    rw [h]; exact (Complex.conjCLE.contDiff.comp contDiff_smUnit).pow _

lemma powUnit_norm_eq_one (k : ℤ) {w : ℂ} (hw : 3 / 8 ≤ ‖w‖) : ‖powUnit k w‖ = 1 := by
  dsimp [powUnit]
  split_ifs
  · rw [norm_pow, smUnit_norm_eq_one hw, one_pow]
  · rw [norm_pow, Complex.norm_conj, smUnit_norm_eq_one hw, one_pow]

lemma powUnit_mul_neg (k : ℤ) {w : ℂ} (hw : 3 / 8 ≤ ‖w‖) :
    powUnit k w * powUnit (-k) w = 1 := by
  have hu : smUnit w * starRingEnd ℂ (smUnit w) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, smUnit_norm_eq_one hw]; norm_num
  have hu' : starRingEnd ℂ (smUnit w) * smUnit w = 1 := by rw [mul_comm, hu]
  dsimp [powUnit]
  split_ifs with h1 h2 h2
  · have hk : k = 0 := le_antisymm (by omega) h1
    subst hk; simp
  · have hnat : (- -k).toNat = k.toNat := by congr 1; ring
    rw [hnat, ← mul_pow, hu, one_pow]
  · have hnat : (-k).toNat = (-k).toNat := rfl
    rw [← mul_pow, hu', one_pow]
  · omega

lemma powUnit_zpow_eq (k : ℤ) {w : ℂ} (hw : 3 / 8 ≤ ‖w‖) :
    powUnit k w = (w / (‖w‖ : ℂ)) ^ k := by
  have hne : w / (‖w‖ : ℂ) ≠ 0 := by
    rw [ne_eq, div_eq_zero_iff]; push Not
    have hpos : 0 < ‖w‖ := by linarith only [hw]
    exact ⟨norm_ne_zero_iff.mp hpos.ne', Complex.ofReal_ne_zero.mpr hpos.ne'⟩
  have hconj : starRingEnd ℂ (w / (‖w‖ : ℂ)) = (w / (‖w‖ : ℂ))⁻¹ := by
    have hu : (w / (‖w‖ : ℂ)) * starRingEnd ℂ (w / (‖w‖ : ℂ)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg w), div_self (by linarith only [hw] : ‖w‖ ≠ 0)]; norm_num
    exact mul_left_cancel₀ hne (hu.trans (mul_inv_cancel₀ hne).symm)
  dsimp [powUnit]
  rw [smUnit_eq_div_norm hw]
  split_ifs with hk
  · conv_rhs => rw [← Int.toNat_of_nonneg hk, zpow_natCast]
  · rw [hconj, inv_pow, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega : 0 ≤ -k), neg_neg]

/-- Exact `cdx` and `cdy` of `powUnit k` on `‖w‖ > 3/8`:
    `cdx (powUnit k) w = i * k * (-w.im / ‖w‖²) * powUnit k w`,
    `cdy (powUnit k) w = i * k * (w.re / ‖w‖²) * powUnit k w`. -/
lemma powUnit_derivs (k : ℤ) {w : ℂ} (hw : 3 / 8 < ‖w‖) :
    cdx (powUnit k) w = Complex.I * (k : ℂ) * ((-w.im / ‖w‖ ^ 2 : ℝ) : ℂ) * powUnit k w ∧
    cdy (powUnit k) w = Complex.I * (k : ℂ) * ((w.re / ‖w‖ ^ 2 : ℝ) : ℂ) * powUnit k w := by
  have hwn : 0 < ‖w‖ := by linarith only [hw]
  have hns : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hopen : ∀ᶠ z in 𝓝 w, 3 / 8 < ‖z‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds hw
  have hpow_hd : ∀ (n : ℕ) (f : ℝ → ℂ) (df : ℂ), HasDerivAt f df 0 →
      HasDerivAt (fun t => f t ^ n) ((n : ℂ) * f 0 ^ (n - 1) * df) 0 := by
    intro n f df hf
    induction n with
    | zero => simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ)
    | succ m ih =>
      have hmul : HasDerivAt (fun t => f t ^ m * f t)
          (((m : ℂ) * f 0 ^ (m - 1) * df) * f 0 + f 0 ^ m * df) 0 := ih.mul hf
      have heq : (fun t => f t ^ (m + 1)) = fun t => f t ^ m * f t := funext fun t => pow_succ _ _
      rw [heq]
      refine hmul.congr_deriv ?_
      cases m with
      | zero => simp
      | succ j =>
        simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]
        rw [pow_succ]; ring
  have hdz_u : ∀ (v : ℂ) (du : ℂ),
      HasDerivAt (fun t : ℝ => smUnit (w + (t : ℂ) * v)) du 0 →
      deriv (fun t : ℝ => powUnit k (w + (t : ℂ) * v)) 0 = (k : ℂ) * (du * starRingEnd ℂ (smUnit w)) * powUnit k w := by
    intro v du hdu
    have hu_n : smUnit w * starRingEnd ℂ (smUnit w) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, smUnit_norm_eq_one hw.le]; norm_num
    dsimp [powUnit]
    split_ifs with hk
    · have hd := (hpow_hd k.toNat (fun t => smUnit (w + (t : ℂ) * v)) du hdu).deriv
      rw [hd]; simp only [Complex.ofReal_zero, zero_mul, add_zero]
      cases hm : k.toNat with
      | zero =>
        have hk0 : k = 0 := by omega
        subst hk0; simp
      | succ m =>
        have hkm : ((m + 1 : ℕ) : ℂ) = (k : ℂ) := by exact_mod_cast (by omega : (m + 1 : ℤ) = k)
        rw [Nat.succ_sub_one, hkm]
        calc (k : ℂ) * smUnit w ^ m * du
            = (k : ℂ) * smUnit w ^ m * du * (smUnit w * starRingEnd ℂ (smUnit w)) := by rw [hu_n, mul_one]
          _ = (k : ℂ) * (du * starRingEnd ℂ (smUnit w)) * smUnit w ^ (m + 1) := by rw [pow_succ]; ring
    · have hconj_du : HasDerivAt (fun t : ℝ => starRingEnd ℂ (smUnit (w + (t : ℂ) * v))) (starRingEnd ℂ du) 0 :=
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hdu
      have hd := (hpow_hd (-k).toNat (fun t => starRingEnd ℂ (smUnit (w + (t : ℂ) * v))) (starRingEnd ℂ du) hconj_du).deriv
      rw [hd]; simp only [Complex.ofReal_zero, zero_mul, add_zero]
      have hconst1 : (fun t : ℝ => smUnit (w + (t : ℂ) * v) * starRingEnd ℂ (smUnit (w + (t : ℂ) * v))) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℂ) := by
        have ht : Tendsto (fun t : ℝ => w + (t : ℂ) * v) (𝓝 0) (𝓝 w) := by
          have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ) * v) 0 :=
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
          simpa only [Complex.ofReal_zero, zero_mul, add_zero] using hc.tendsto
        exact (ht.eventually hopen).mono fun t ht' => by
          dsimp only; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, smUnit_norm_eq_one ht'.le]; norm_num
      have hzero : du * starRingEnd ℂ (smUnit w) + smUnit w * starRingEnd ℂ du = 0 := by
        have h1 := (hdu.mul hconj_du).deriv
        change deriv (fun t : ℝ => smUnit (w + (t : ℂ) * v) * starRingEnd ℂ (smUnit (w + (t : ℂ) * v))) 0 = _ at h1
        have h2 : deriv (fun t : ℝ => smUnit (w + (t : ℂ) * v) * starRingEnd ℂ (smUnit (w + (t : ℂ) * v))) 0 = 0 :=
          hconst1.deriv_eq.trans (deriv_const 0 1)
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at h1
        rw [h2] at h1; exact h1.symm
      have hneg_prod : starRingEnd ℂ du * smUnit w = -(du * starRingEnd ℂ (smUnit w)) := by
        linear_combination hzero
      cases hm : (-k).toNat with
      | zero => omega
      | succ m =>
        have hkm : ((m + 1 : ℕ) : ℂ) = -(k : ℂ) := by exact_mod_cast (by omega : (m + 1 : ℤ) = -k)
        rw [Nat.succ_sub_one, hkm]
        calc -(k : ℂ) * starRingEnd ℂ (smUnit w) ^ m * starRingEnd ℂ du
            = -(k : ℂ) * starRingEnd ℂ (smUnit w) ^ m * starRingEnd ℂ du * (smUnit w * starRingEnd ℂ (smUnit w)) := by
                rw [hu_n, mul_one]
          _ = -(k : ℂ) * (starRingEnd ℂ du * smUnit w) * starRingEnd ℂ (smUnit w) ^ (m + 1) := by
                rw [pow_succ]; ring
          _ = (k : ℂ) * (du * starRingEnd ℂ (smUnit w)) * starRingEnd ℂ (smUnit w) ^ (m + 1) := by
                rw [hneg_prod]; ring
  -- Compute `du * conj(smUnit w)` for `v = 1` and `v = I`!
  have hsm_ev : smUnit =ᶠ[𝓝 w] fun z => z / (Real.sqrt (z.re ^ 2 + z.im ^ 2) : ℂ) :=
    hopen.mono fun z hz => by
      dsimp only
      rw [smUnit_eq_div_norm hz.le, ← Real.sqrt_sq (norm_nonneg z), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
  constructor
  · have htx : Tendsto (fun t : ℝ => w + (t : ℂ) * (1 : ℂ)) (𝓝 0) (𝓝 w) := by
      have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ) * (1 : ℂ)) 0 :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      simpa only [Complex.ofReal_zero, zero_mul, add_zero] using hc.tendsto
    have hnum : HasDerivAt (fun t : ℝ => w + (t : ℂ)) (1 : ℂ) 0 :=
      ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add w).congr_deriv (by simp)
    have hden_r : HasDerivAt (fun t : ℝ => Real.sqrt ((w.re + t) ^ 2 + w.im ^ 2)) (w.re / ‖w‖) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (w.re + t) ^ 2 + w.im ^ 2) (2 * w.re) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).const_add w.re).pow 2).add_const (w.im ^ 2)).congr_deriv (by dsimp; ring)
      exact (h1.sqrt (by simpa [hns] using (pow_pos hwn 2).ne')).congr_deriv
        (by simp [hns, Real.sqrt_sq hwn.le]; field_simp [hwn.ne'])
    have hdiv := hnum.div hden_r.ofReal_comp (Complex.ofReal_ne_zero.mpr (by simp [hns, Real.sqrt_sq hwn.le, hwn.ne']))
    have hdu : HasDerivAt (fun t : ℝ => smUnit (w + (t : ℂ) * (1 : ℂ)))
        ((1 * (‖w‖ : ℂ) - w * ((w.re / ‖w‖ : ℝ) : ℂ)) / (‖w‖ : ℂ) ^ 2) 0 := by
      have hfev : (fun t : ℝ => smUnit (w + (t : ℂ) * (1 : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
          fun t => (w + (t : ℂ)) / (Real.sqrt ((w.re + t) ^ 2 + w.im ^ 2) : ℂ) :=
        (htx.eventually hsm_ev).mono fun t ht => by
          dsimp only; rw [ht]; simp
      refine (hdiv.congr_of_eventuallyEq hfev).congr_deriv ?_
      simp [hns, Real.sqrt_sq hwn.le]
    have hres := hdz_u 1 _ hdu
    have hrew_cdx : cdx (powUnit k) w = deriv (fun t : ℝ => powUnit k (w + (t : ℂ) * (1 : ℂ))) 0 := by
      dsimp [cdx]; congr 1; ext t; simp
    rw [hrew_cdx, hres]
    congr 1
    have hprod : ((1 * (‖w‖ : ℂ) - w * ((w.re / ‖w‖ : ℝ) : ℂ)) / (‖w‖ : ℂ) ^ 2) * starRingEnd ℂ (smUnit w) =
        Complex.I * ((-w.im / ‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [smUnit_eq_div_norm hw.le, map_div₀, Complex.conj_ofReal]
      have hwc : w * starRingEnd ℂ w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hsub : (‖w‖ : ℂ) * starRingEnd ℂ w - w * ((w.re / ‖w‖ : ℝ) : ℂ) * starRingEnd ℂ w =
          (‖w‖ : ℂ) * (starRingEnd ℂ w - (w.re : ℂ)) := by
        have h1 : w * ((w.re / ‖w‖ : ℝ) : ℂ) * starRingEnd ℂ w = (w * starRingEnd ℂ w) * ((w.re / ‖w‖ : ℝ) : ℂ) := by ring
        rw [h1, hwc]
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hwn.ne']
      have hre_sub : starRingEnd ℂ w - (w.re : ℂ) = Complex.I * ((-w.im : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      have hneC : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwn.ne'
      calc ((1 * (‖w‖ : ℂ) - w * ((w.re / ‖w‖ : ℝ) : ℂ)) / (‖w‖ : ℂ) ^ 2) * (starRingEnd ℂ w / (‖w‖ : ℂ))
          = ((‖w‖ : ℂ) * starRingEnd ℂ w - w * ((w.re / ‖w‖ : ℝ) : ℂ) * starRingEnd ℂ w) / (‖w‖ : ℂ) ^ 3 := by
              field_simp [hneC]
        _ = ((‖w‖ : ℂ) * (Complex.I * ((-w.im : ℝ) : ℂ))) / (‖w‖ : ℂ) ^ 3 := by rw [hsub, hre_sub]
        _ = Complex.I * ((-w.im / ‖w‖ ^ 2 : ℝ) : ℂ) := by push_cast; field_simp [hneC]
    rw [hprod]; ring
  · have hty : Tendsto (fun t : ℝ => w + (t : ℂ) * Complex.I) (𝓝 0) (𝓝 w) := by
      have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ) * Complex.I) 0 :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      simpa only [Complex.ofReal_zero, zero_mul, add_zero] using hc.tendsto
    have hnum : HasDerivAt (fun t : ℝ => w + Complex.I * (t : ℂ)) Complex.I 0 :=
      (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add w).congr_deriv (by simp)
    have hden_r : HasDerivAt (fun t : ℝ => Real.sqrt (w.re ^ 2 + (w.im + t) ^ 2)) (w.im / ‖w‖) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => w.re ^ 2 + (w.im + t) ^ 2) (2 * w.im) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).const_add w.im).pow 2).const_add (w.re ^ 2)).congr_deriv (by dsimp; ring)
      exact (h1.sqrt (by simpa [hns] using (pow_pos hwn 2).ne')).congr_deriv
        (by simp [hns, Real.sqrt_sq hwn.le]; field_simp [hwn.ne'])
    have hdiv := hnum.div hden_r.ofReal_comp (Complex.ofReal_ne_zero.mpr (by simp [hns, Real.sqrt_sq hwn.le, hwn.ne']))
    have hdu : HasDerivAt (fun t : ℝ => smUnit (w + (t : ℂ) * Complex.I))
        ((Complex.I * (‖w‖ : ℂ) - w * ((w.im / ‖w‖ : ℝ) : ℂ)) / (‖w‖ : ℂ) ^ 2) 0 := by
      have hfev : (fun t : ℝ => smUnit (w + (t : ℂ) * Complex.I)) =ᶠ[𝓝 (0 : ℝ)]
          fun t => (w + Complex.I * (t : ℂ)) / (Real.sqrt (w.re ^ 2 + (w.im + t) ^ 2) : ℂ) :=
        (hty.eventually hsm_ev).mono fun t ht => by
          dsimp only; rw [ht]; simp [mul_comm]
      refine (hdiv.congr_of_eventuallyEq hfev).congr_deriv ?_
      simp [hns, Real.sqrt_sq hwn.le]
    have hres := hdz_u Complex.I _ hdu
    have hrew_cdy : cdy (powUnit k) w = deriv (fun t : ℝ => powUnit k (w + (t : ℂ) * Complex.I)) 0 := by
      dsimp [cdy]; congr 1; ext t; simp [mul_comm]
    rw [hrew_cdy, hres]
    congr 1
    have hprod : ((Complex.I * (‖w‖ : ℂ) - w * ((w.im / ‖w‖ : ℝ) : ℂ)) / (‖w‖ : ℂ) ^ 2) * starRingEnd ℂ (smUnit w) =
        Complex.I * ((w.re / ‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [smUnit_eq_div_norm hw.le, map_div₀, Complex.conj_ofReal]
      have hwc : w * starRingEnd ℂ w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hsub : Complex.I * (‖w‖ : ℂ) * starRingEnd ℂ w - w * ((w.im / ‖w‖ : ℝ) : ℂ) * starRingEnd ℂ w =
          (‖w‖ : ℂ) * (Complex.I * starRingEnd ℂ w - (w.im : ℂ)) := by
        have h1 : w * ((w.im / ‖w‖ : ℝ) : ℂ) * starRingEnd ℂ w = (w * starRingEnd ℂ w) * ((w.im / ‖w‖ : ℝ) : ℂ) := by ring
        rw [h1, hwc]
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hwn.ne']
      have him_sub : Complex.I * starRingEnd ℂ w - (w.im : ℂ) = Complex.I * (w.re : ℂ) := by
        apply Complex.ext <;> simp
      have hneC : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwn.ne'
      calc ((Complex.I * (‖w‖ : ℂ) - w * ((w.im / ‖w‖ : ℝ) : ℂ)) / (‖w‖ : ℂ) ^ 2) * (starRingEnd ℂ w / (‖w‖ : ℂ))
          = (Complex.I * (‖w‖ : ℂ) * starRingEnd ℂ w - w * ((w.im / ‖w‖ : ℝ) : ℂ) * starRingEnd ℂ w) / (‖w‖ : ℂ) ^ 3 := by
              field_simp [hneC]
        _ = ((‖w‖ : ℂ) * (Complex.I * (w.re : ℂ))) / (‖w‖ : ℂ) ^ 3 := by rw [hsub, him_sub]
        _ = Complex.I * ((w.re / ‖w‖ ^ 2 : ℝ) : ℂ) := by push_cast; field_simp [hneC]
    rw [hprod]; ring

/-- Symmetric gauge potential `aLatSym(b) = (-b y / 2, b x / 2)` with `curl = b` everywhere. -/
noncomputable def aLatSym1 (b : ℝ) (w : ℂ) : ℝ := -(b * w.im) / 2
noncomputable def aLatSym2 (b : ℝ) (w : ℂ) : ℝ := b * w.re / 2

lemma contDiff_aLatSym1 (b : ℝ) : ContDiff ℝ smTop (aLatSym1 b) :=
  ((contDiff_const.mul Complex.imCLM.contDiff).neg).div_const 2

lemma contDiff_aLatSym2 (b : ℝ) : ContDiff ℝ smTop (aLatSym2 b) :=
  (contDiff_const.mul Complex.reCLM.contDiff).div_const 2

lemma curl_aLatSym (b : ℝ) (w : ℂ) : dx (aLatSym2 b) w - dy (aLatSym1 b) w = b := by
  have h1 : dx (aLatSym2 b) w = b / 2 := by
    have h : HasDerivAt (fun t : ℝ => b * (w.re + t) / 2) (b / 2) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add w.re).const_mul b).div_const 2).congr_deriv (by ring)
    dsimp [dx, aLatSym2]; exact h.deriv
  have h2 : dy (aLatSym1 b) w = -(b / 2) := by
    have h : HasDerivAt (fun t : ℝ => -(b * (w.im + t)) / 2) (-(b / 2)) 0 :=
      (((((hasDerivAt_id (0 : ℝ)).const_add w.im).const_mul b).neg).div_const 2).congr_deriv (by ring)
    dsimp [dy, aLatSym1]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, one_mul, zero_add]
    exact h.deriv
  linarith only [h1, h2]

/-- Symmetric-gauge periodic vortex lattice: `pLatSym Q b v w = pLat Q b v w * exp(-i b x y / 2)`. -/
noncomputable def pLatSym (Q b : ℝ) (v w : ℂ) : ℂ :=
  pLat Q b v w * Complex.exp (-Complex.I * ((b * w.re * w.im / 2 : ℝ) : ℂ))

lemma contDiff_pLatSym {Q b : ℝ} (hQ : 0 < Q) (v : ℂ) : ContDiff ℝ smTop (pLatSym Q b v) :=
  (contDiff_pLat hQ v).mul
    (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (((contDiff_const.mul Complex.reCLM.contDiff).mul Complex.imCLM.contDiff).div_const 2))))

lemma pLatSym_norm (Q b : ℝ) (v w : ℂ) : ‖pLatSym Q b v w‖ = ‖pLat Q b v w‖ := by
  dsimp [pLatSym]
  rw [norm_mul,
      show -Complex.I * ((b * w.re * w.im / 2 : ℝ) : ℂ) = ((-(b * w.re * w.im / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Exact covariant derivative gauge transformation identity for any smooth phase `φ`. -/
lemma cov_phase_mul {P : ℂ → ℂ} {A1 A2 φ : ℂ → ℝ}
    (hP : ContDiff ℝ smTop P) (hφ : ContDiff ℝ smTop φ) (w : ℂ) :
    let P' : ℂ → ℂ := fun z => P z * Complex.exp (Complex.I * (φ z : ℂ))
    let A1' : ℂ → ℝ := fun z => A1 z + dx φ z
    let A2' : ℂ → ℝ := fun z => A2 z + dy φ z
    covX (P', A1', A2') w = covX (P, A1, A2) w * Complex.exp (Complex.I * (φ w : ℂ)) ∧
    covY (P', A1', A2') w = covY (P, A1, A2) w * Complex.exp (Complex.I * (φ w : ℂ)) := by
  intro P' A1' A2'
  have hP_d : DifferentiableAt ℝ P w := hP.differentiable smTop_ne_zero w
  have hφ_d : DifferentiableAt ℝ φ w := hφ.differentiable smTop_ne_zero w
  have hpx := hasDerivAt_cdx_g hP_d
  have hpy := hasDerivAt_cdy_g hP_d
  have hφx : HasDerivAt (fun t : ℝ => Complex.I * (φ (w + (t : ℂ)) : ℂ)) (Complex.I * (dx φ w : ℂ)) 0 :=
    (hasDerivAt_dx_g hφ_d).ofReal_comp.const_mul Complex.I
  have hφy : HasDerivAt (fun t : ℝ => Complex.I * (φ (w + Complex.I * (t : ℂ)) : ℂ)) (Complex.I * (dy φ w : ℂ)) 0 :=
    (hasDerivAt_dy_g hφ_d).ofReal_comp.const_mul Complex.I
  constructor
  · have hd : deriv (fun t : ℝ => P (w + (t : ℂ)) * Complex.exp (Complex.I * (φ (w + (t : ℂ)) : ℂ))) 0 = _ :=
      (hpx.mul hφx.cexp).deriv
    change deriv (fun t : ℝ => P (w + (t : ℂ)) * Complex.exp (Complex.I * (φ (w + (t : ℂ)) : ℂ))) 0 -
        Complex.I * ((A1 w + dx φ w : ℝ) : ℂ) * (P w * Complex.exp (Complex.I * (φ w : ℂ))) = _
    rw [hd]; dsimp [covX, cdx]; simp only [add_zero]; push_cast; ring
  · have hd : deriv (fun t : ℝ => P (w + Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (φ (w + Complex.I * (t : ℂ)) : ℂ))) 0 = _ :=
      (hpy.mul hφy.cexp).deriv
    change deriv (fun t : ℝ => P (w + Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (φ (w + Complex.I * (t : ℂ)) : ℂ))) 0 -
        Complex.I * ((A2 w + dy φ w : ℝ) : ℂ) * (P w * Complex.exp (Complex.I * (φ w : ℂ))) = _
    rw [hd]; dsimp [covY, cdy]; simp only [mul_zero, add_zero]; push_cast; ring

lemma pLatSym_cov_energy {Q b : ℝ} (hQ : 0 < Q) (v w : ℂ) :
    ‖covX (pLatSym Q b v, aLatSym1 b, aLatSym2 b) w‖ ^ 2 +
    ‖covY (pLatSym Q b v, aLatSym1 b, aLatSym2 b) w‖ ^ 2 +
    Q ^ 2 * (1 - ‖pLatSym Q b v w‖ ^ 2) ^ 2 = latDens Q b (w - v) := by
  let φ : ℂ → ℝ := fun z => -(b * z.re * z.im / 2)
  have hφ : ContDiff ℝ smTop φ :=
    (((contDiff_const.mul Complex.reCLM.contDiff).mul Complex.imCLM.contDiff).div_const 2).neg
  have hdxφ : ∀ z, aLat1 b z + dx φ z = aLatSym1 b z := fun z => by
    have h : HasDerivAt (fun t : ℝ => -(b * (z.re + t) * z.im / 2)) (-(b * z.im) / 2) 0 :=
      (((((hasDerivAt_id (0 : ℝ)).const_add z.re).const_mul b).mul_const z.im).div_const 2).neg.congr_deriv (by ring)
    dsimp [aLat1, aLatSym1, dx, φ]
    simp only [zero_add, add_zero]
    exact h.deriv
  have hdyφ : ∀ z, aLat2 b z + dy φ z = aLatSym2 b z := fun z => by
    have h : HasDerivAt (fun t : ℝ => -(b * z.re * (z.im + t) / 2)) (-(b * z.re) / 2) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add z.im).const_mul (b * z.re)).div_const 2).neg.congr_deriv (by ring)
    have hd : dy φ z = -(b * z.re) / 2 := by
      dsimp [dy, φ]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_mul, one_mul, sub_zero, add_zero, zero_add]
      exact h.deriv
    dsimp [aLat2, aLatSym2]; rw [hd]; ring
  have hP_eq : pLatSym Q b v = fun z => pLat Q b v z * Complex.exp (Complex.I * (φ z : ℂ)) :=
    funext fun z => by dsimp [pLatSym, φ]; congr 2; push_cast; ring
  have hA1_eq : aLatSym1 b = fun z => aLat1 b z + dx φ z := funext fun z => (hdxφ z).symm
  have hA2_eq : aLatSym2 b = fun z => aLat2 b z + dy φ z := funext fun z => (hdyφ z).symm
  obtain ⟨hcx, hcy⟩ := cov_phase_mul (A1 := aLat1 b) (A2 := aLat2 b) (contDiff_pLat hQ v) hφ w
  have hexp_n : ‖Complex.exp (Complex.I * (φ w : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [hP_eq, hA1_eq, hA2_eq, hcx, hcy, norm_mul, norm_mul, hexp_n, mul_one, mul_one]
  rw [show ‖pLat Q b v w * Complex.exp (Complex.I * (φ w : ℂ))‖ = ‖pLat Q b v w‖ by
    rw [norm_mul, hexp_n, mul_one]]
  exact pLat_cov_energy_shift hQ v w

/-- Angular flux excess `gAngle Bfn b ρ θ = ∫_0^ρ s * (Bfn (s e^{iθ}) - b) ds`. -/
noncomputable def gAngle (Bfn : ℂ → ℝ) (b ρ θ : ℝ) : ℝ :=
  ∫ s in Set.Ioc (0 : ℝ) ρ, s * (Bfn ((s : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) - b)

/-- Integrated angular potential `gammaAngle Bfn b ρ θ = ∫_0^θ gAngle Bfn b ρ φ dφ`. -/
noncomputable def gammaAngle (Bfn : ℂ → ℝ) (b ρ θ : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..θ, gAngle Bfn b ρ φ

lemma contDiff_gAngle {Bfn : ℂ → ℝ} (hB : ContDiff ℝ smTop Bfn) (b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ smTop (gAngle Bfn b ρ) := by
  let F : ℂ × ℝ → ℝ := fun p =>
    ρ ^ 2 * p.2 * (Bfn (((ρ * p.2 : ℝ) : ℂ) * ((Real.cos p.1.re : ℂ) + (Real.sin p.1.re : ℂ) * Complex.I)) - b)
  have hF : ContDiff ℝ smTop F := by
    have hcos : ContDiff ℝ smTop (fun p : ℂ × ℝ => Real.cos p.1.re) :=
      (Real.contDiff_cos.of_le (WithTop.coe_le_coe.mpr le_top)).comp (Complex.reCLM.contDiff.comp contDiff_fst)
    have hsin : ContDiff ℝ smTop (fun p : ℂ × ℝ => Real.sin p.1.re) :=
      (Real.contDiff_sin.of_le (WithTop.coe_le_coe.mpr le_top)).comp (Complex.reCLM.contDiff.comp contDiff_fst)
    have harg : ContDiff ℝ smTop (fun p : ℂ × ℝ =>
        ((ρ * p.2 : ℝ) : ℂ) * ((Real.cos p.1.re : ℂ) + (Real.sin p.1.re : ℂ) * Complex.I)) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul
        ((Complex.ofRealCLM.contDiff.comp hcos).add ((Complex.ofRealCLM.contDiff.comp hsin).mul contDiff_const))
    exact (contDiff_const.mul contDiff_snd).mul ((hB.comp harg).sub contDiff_const)
  have hC : ContDiff ℝ smTop (fun θ : ℝ => ∫ t in Set.Ioc (0 : ℝ) 1, F ((θ : ℂ), t)) :=
    (contDiff_smTop_param_Ioc hF).comp Complex.ofRealCLM.contDiff
  have hrew : gAngle Bfn b ρ = fun θ : ℝ => ∫ t in Set.Ioc (0 : ℝ) 1, F ((θ : ℂ), t) := by
    ext θ; dsimp [gAngle, F]
    rw [← intervalIntegral.integral_of_le hρ.le, ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun s : ℝ => s * (Bfn ((s : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) - b))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := ρ) hρ.ne'
    simp only [mul_zero, mul_one] at hcomp
    have h2 : ∫ x in (0 : ℝ)..ρ, x * (Bfn ((x : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) - b) =
        ρ * ∫ t in (0 : ℝ)..1, (ρ * t) * (Bfn (((ρ * t : ℝ) : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) - b) := by
      have := congrArg (fun x => ρ * x) hcomp
      rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul] at this
      exact this.symm
    rw [h2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hrew]; exact hC

lemma gAngle_periodic (Bfn : ℂ → ℝ) (b ρ θ : ℝ) :
    gAngle Bfn b ρ (θ + 2 * Real.pi) = gAngle Bfn b ρ θ := by
  dsimp [gAngle]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma hasDerivAt_gammaAngle {Bfn : ℂ → ℝ} (hB : ContDiff ℝ smTop Bfn) (b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    HasDerivAt (gammaAngle Bfn b ρ) (gAngle Bfn b ρ θ) θ :=
  intervalIntegral.integral_hasDerivAt_right
    ((contDiff_gAngle hB b hρ).continuous.intervalIntegrable 0 θ)
    ((contDiff_gAngle hB b hρ).continuous.stronglyMeasurableAtFilter volume (𝓝 θ))
    (contDiff_gAngle hB b hρ).continuous.continuousAt

lemma contDiff_gammaAngle {Bfn : ℂ → ℝ} (hB : ContDiff ℝ smTop Bfn) (b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ smTop (gammaAngle Bfn b ρ) := by
  refine contDiff_infty.mpr fun n => ?_
  induction n with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_gammaAngle hB b hρ θ).continuousAt)
  | succ m _ =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun θ => (hasDerivAt_gammaAngle hB b hρ θ).differentiableAt, ?_, ?_⟩
    · simp
    · have hdeq : deriv (gammaAngle Bfn b ρ) = gAngle Bfn b ρ :=
        funext fun θ => (hasDerivAt_gammaAngle hB b hρ θ).deriv
      rw [hdeq]
      exact (contDiff_gAngle hB b hρ).of_le (WithTop.coe_le_coe.mpr le_top)

/-- When `b = (1 / (π ρ²)) ∫_{B(0, ρ)} Bfn`, `∫_{-π}^π gAngle = 0` and `gammaAngle` is `2π`-periodic! -/
lemma gammaAngle_periodic_of_avg {Bfn : ℂ → ℝ} (hB : ContDiff ℝ smTop Bfn) {ρ : ℝ} (hρ : 0 < ρ)
    {b : ℝ} (hb : b = (∫ w in Metric.closedBall (0 : ℂ) ρ, Bfn w) / (Real.pi * ρ ^ 2)) (θ : ℝ) :
    gammaAngle Bfn b ρ (θ + 2 * Real.pi) = gammaAngle Bfn b ρ θ := by
  have hzero : ∫ φ in (-Real.pi)..Real.pi, gAngle Bfn b ρ φ = 0 := by
    have hpol_c : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
      have heq : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
          fun p => (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) :=
        funext fun p => Complex.polarCoord_symm_apply p
      rw [heq]; fun_prop
    have hprod_i : Integrable (fun p : ℝ × ℝ => p.2 * (Bfn (Complex.polarCoord.symm (p.2, p.1)) - b))
        ((volume.restrict (Set.Ioc (-Real.pi) Real.pi)).prod (volume.restrict (Set.Ioc 0 ρ))) := by
      rw [Measure.prod_restrict]
      exact ((continuous_snd.mul ((hB.continuous.comp (hpol_c.comp (continuous_snd.prodMk continuous_fst))).sub continuous_const)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hrew : ∫ φ in (-Real.pi)..Real.pi, gAngle Bfn b ρ φ =
        ∫ φ in Set.Ioc (-Real.pi) Real.pi, ∫ s in Set.Ioc (0 : ℝ) ρ,
          s * (Bfn (Complex.polarCoord.symm (s, φ)) - b) := by
      rw [intervalIntegral.integral_of_le (by linarith only [Real.pi_pos])]
      refine setIntegral_congr_fun measurableSet_Ioc fun φ _ => ?_
      dsimp [gAngle]; refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
      rw [Complex.polarCoord_symm_apply]
    rw [hrew, integral_integral_swap hprod_i]
    have hsw : ∫ s in Set.Ioc (0 : ℝ) ρ, ∫ φ in Set.Ioc (-Real.pi) Real.pi,
        s * (Bfn (Complex.polarCoord.symm (s, φ)) - b) =
        ∫ w in Metric.closedBall (0 : ℂ) ρ, (Bfn w - b) := by
      rw [mq3_polar_ball (f := fun w => Bfn w - b) hρ.le (hB.continuous.sub continuous_const),
          intervalIntegral.integral_of_le hρ.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
      rw [intervalIntegral.integral_of_le (by linarith only [Real.pi_pos]), integral_const_mul]
    rw [hsw, integral_sub (hB.continuous.continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ))
          (integrableOn_const measure_closedBall_lt_top.ne),
        setIntegral_const, smul_eq_mul, Measure.real, Complex.volume_closedBall,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ.le, ENNReal.coe_toReal, hb]
    change (∫ w in Metric.closedBall (0 : ℂ) ρ, Bfn w) -
      ρ ^ 2 * Real.pi * ((∫ w in Metric.closedBall (0 : ℂ) ρ, Bfn w) / (Real.pi * ρ ^ 2)) = 0
    field_simp [Real.pi_pos.ne', hρ.ne']; ring
  dsimp [gammaAngle]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (0 : ℝ)) (b := θ) (c := θ + 2 * Real.pi)
    ((contDiff_gAngle hB b hρ).continuous.intervalIntegrable _ _)
    ((contDiff_gAngle hB b hρ).continuous.intervalIntegrable _ _)
  rw [← hsplit]
  have hp : Function.Periodic (gAngle Bfn b ρ) (2 * Real.pi) := fun x => gAngle_periodic Bfn b ρ x
  have hper := hp.intervalIntegral_add_eq θ (-Real.pi)
  rw [show (-Real.pi : ℝ) + 2 * Real.pi = Real.pi by ring] at hper
  rw [hper, hzero, add_zero]

/-- Smooth global angular potential `PhiAngle Bfn b ρ w = (1 - radCut (1/8) (1/4) w) * gammaAngle Bfn b ρ (Complex.arg w)`.
    Vanishes for `‖w‖ ≤ 1/8` and equals `gammaAngle Bfn b ρ (Complex.arg w)` for `‖w‖ ≥ 1/4`. -/
noncomputable def PhiAngle (Bfn : ℂ → ℝ) (b ρ : ℝ) (w : ℂ) : ℝ :=
  (1 - radCut (1 / 8) (1 / 4) w) * gammaAngle Bfn b ρ (Complex.arg w)

private lemma arg_smooth_and_derivs_slitPlane {z₀ : ℂ} (hz₀ : z₀ ∈ Complex.slitPlane) :
    ContDiffAt ℝ smTop Complex.arg z₀ ∧
    HasDerivAt (fun t : ℝ => Complex.arg (z₀ + (t : ℂ))) (-z₀.im / ‖z₀‖ ^ 2) 0 ∧
    HasDerivAt (fun t : ℝ => Complex.arg (z₀ + Complex.I * (t : ℂ))) (z₀.re / ‖z₀‖ ^ 2) 0 := by
  have hcd_log : ContDiffAt ℝ smTop Complex.log z₀ := (Complex.contDiffAt_log hz₀).restrict_scalars ℝ
  have harg_eq : Complex.arg = fun z => (Complex.log z).im := funext fun z => (Complex.log_im z).symm
  have hcd_arg : ContDiffAt ℝ smTop Complex.arg z₀ := by
    rw [harg_eq]; exact Complex.imCLM.contDiff.contDiffAt.comp z₀ hcd_log
  have hfd_log := (Complex.hasDerivAt_log hz₀).hasFDerivAt.restrictScalars ℝ
  have hdx_a : HasDerivAt (fun t : ℝ => Complex.arg (z₀ + (t : ℂ))) (-z₀.im / ‖z₀‖ ^ 2) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => z₀ + (t : ℂ)) (1 : ℂ) 0 :=
      ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z₀).congr_deriv (by simp)
    have hfd_at : HasFDerivAt Complex.log
        ((ContinuousLinearMap.toSpanSingleton ℂ z₀⁻¹).restrictScalars ℝ) (z₀ + ((0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero, add_zero]; exact hfd_log
    have hlog_x := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd_at hlin
    have h1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) Complex.imCLM.hasFDerivAt hlog_x
    change HasDerivAt (fun t : ℝ => (Complex.log (z₀ + (t : ℂ))).im) _ 0 at h1
    simp only [Complex.log_im] at h1
    refine h1.congr_deriv ?_
    simp [Complex.inv_im, Complex.normSq_eq_norm_sq]
  have hdy_a : HasDerivAt (fun t : ℝ => Complex.arg (z₀ + Complex.I * (t : ℂ))) (z₀.re / ‖z₀‖ ^ 2) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => z₀ + Complex.I * (t : ℂ)) Complex.I 0 :=
      (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add z₀).congr_deriv (by simp)
    have hfd_at : HasFDerivAt Complex.log
        ((ContinuousLinearMap.toSpanSingleton ℂ z₀⁻¹).restrictScalars ℝ) (z₀ + Complex.I * ((0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hfd_log
    have hlog_y := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd_at hlin
    have h1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) Complex.imCLM.hasFDerivAt hlog_y
    change HasDerivAt (fun t : ℝ => (Complex.log (z₀ + Complex.I * (t : ℂ))).im) _ 0 at h1
    simp only [Complex.log_im] at h1
    refine h1.congr_deriv ?_
    simp [Complex.inv_re, Complex.normSq_eq_norm_sq]
  exact ⟨hcd_arg, hdx_a, hdy_a⟩

private lemma deriv_comp_real {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' (f x)) :
    deriv (fun t => g (f t)) x = g' * f' :=
  (hg.comp x hf).deriv

/-- Helper: `ContDiffAt ℝ smTop` and exact `x, y` derivatives of `γ ∘ Complex.arg` at any `w ≠ 0`
    for any `C^∞` `2π`-periodic `γ : ℝ → ℝ`. -/
lemma periodic_arg_smooth_and_derivs {γ : ℝ → ℝ} (hγ : ContDiff ℝ smTop γ)
    (hper : ∀ θ, γ (θ + 2 * Real.pi) = γ θ) {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ smTop (fun z : ℂ => γ (Complex.arg z)) w ∧
    dx (fun z : ℂ => γ (Complex.arg z)) w = deriv γ (Complex.arg w) * (-w.im / ‖w‖ ^ 2) ∧
    dy (fun z : ℂ => γ (Complex.arg z)) w = deriv γ (Complex.arg w) * (w.re / ‖w‖ ^ 2) := by
  by_cases hs : w ∈ Complex.slitPlane
  · obtain ⟨hcd_a, hdx_a, hdy_a⟩ := arg_smooth_and_derivs_slitPlane hs
    have hdγ : HasDerivAt γ (deriv γ (Complex.arg w)) (Complex.arg w) :=
      (hγ.differentiable smTop_ne_zero (Complex.arg w)).hasDerivAt
    refine ⟨hγ.contDiffAt.comp w hcd_a, ?_, ?_⟩
    · exact deriv_comp_real hdx_a (by simpa only [Complex.ofReal_zero, add_zero] using hdγ)
    · exact deriv_comp_real hdy_a (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hdγ)
  · have hre_neg : w.re < 0 := by
      rw [Complex.mem_slitPlane_iff] at hs; push Not at hs
      rcases eq_or_lt_of_le hs.1 with h0 | hlt
      · exfalso; apply hw; apply Complex.ext <;> simp [h0, hs.2]
      · exact hlt
    have hneg_slit : -w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hre_neg]))
    have hev : (fun z : ℂ => γ (Complex.arg z)) =ᶠ[𝓝 w] fun z => γ (Complex.arg (-z) + Real.pi) :=
      Filter.eventually_of_mem ((isOpen_lt Complex.continuous_re (continuous_const (y := (0 : ℝ)))).mem_nhds hre_neg) fun z hz => by
        have hz_lt : z.re < 0 := hz
        dsimp only
        by_cases him : 0 ≤ z.im
        · have harg : Complex.arg (-z) = Complex.arg z - Real.pi := by
            by_cases him0 : z.im = 0
            · have ha1 : Complex.arg z = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hz_lt, him0⟩
              have ha2 : Complex.arg (-z) = 0 := Complex.arg_eq_zero_iff.mpr ⟨by simp [hz_lt.le], by simp [him0]⟩
              rw [ha1, ha2]; ring
            · exact Complex.arg_neg_eq_arg_sub_pi_of_im_pos (lt_of_le_of_ne him (Ne.symm him0))
          rw [harg, sub_add_cancel]
        · have harg : Complex.arg (-z) = Complex.arg z + Real.pi :=
            Complex.arg_neg_eq_arg_add_pi_of_im_neg (not_le.mp him)
          rw [harg, add_assoc, show Real.pi + Real.pi = 2 * Real.pi by ring, hper]
    obtain ⟨hcd_na, hdx_na, hdy_na⟩ := arg_smooth_and_derivs_slitPlane hneg_slit
    have hcd_rhs : ContDiffAt ℝ smTop (fun z : ℂ => γ (Complex.arg (-z) + Real.pi)) w :=
      hγ.contDiffAt.comp w ((hcd_na.comp w contDiff_neg.contDiffAt).add contDiffAt_const)
    have hdγ_neg : deriv γ (Complex.arg (-w) + Real.pi) = deriv γ (Complex.arg w) := by
      have harg_eq : Complex.arg (-w) + Real.pi = Complex.arg w := by
        have him0 : w.im = 0 := by rw [Complex.mem_slitPlane_iff] at hs; push Not at hs; exact hs.2
        rw [Complex.arg_eq_pi_iff.mpr ⟨hre_neg, him0⟩,
            Complex.arg_eq_zero_iff.mpr ⟨by simp [hre_neg.le], by simp [him0]⟩, zero_add]
      rw [harg_eq]
    refine ⟨hcd_rhs.congr_of_eventuallyEq hev, ?_, ?_⟩
    · have htx : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
        have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
        simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
      have hev_x : (fun t : ℝ => γ (Complex.arg (w + (t : ℂ)))) =ᶠ[𝓝 (0 : ℝ)]
          fun t => γ (Complex.arg (-w + ((-t : ℝ) : ℂ)) + Real.pi) :=
        (htx.eventually hev).mono fun t ht => by
          dsimp only at ht ⊢; rw [ht]; congr 3; push_cast; ring
      have hd_in : HasDerivAt (fun t : ℝ => Complex.arg (-w + ((-t : ℝ) : ℂ)) + Real.pi)
          (-w.im / ‖w‖ ^ 2) 0 := by
        have hneg_t : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
        have hc := HasDerivAt.comp (0 : ℝ) (by simpa only [neg_zero] using hdx_na) hneg_t
        change HasDerivAt (fun t : ℝ => Complex.arg (-w + ((-t : ℝ) : ℂ))) _ 0 at hc
        refine (hc.add_const Real.pi).congr_deriv ?_
        simp [norm_neg]; ring
      have hd_out : HasDerivAt γ (deriv γ (Complex.arg w)) (Complex.arg (-w + ((-(0 : ℝ) : ℝ) : ℂ)) + Real.pi) := by
        simp only [neg_zero, Complex.ofReal_zero, add_zero, ← hdγ_neg]
        exact (hγ.differentiable smTop_ne_zero _).hasDerivAt
      dsimp [dx]; rw [hev_x.deriv_eq]; exact deriv_comp_real hd_in hd_out
    · have hty : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
        have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
      have hev_y : (fun t : ℝ => γ (Complex.arg (w + Complex.I * (t : ℂ)))) =ᶠ[𝓝 (0 : ℝ)]
          fun t => γ (Complex.arg (-w + Complex.I * ((-t : ℝ) : ℂ)) + Real.pi) :=
        (hty.eventually hev).mono fun t ht => by
          dsimp only at ht ⊢; rw [ht]; congr 3; push_cast; ring
      have hd_in : HasDerivAt (fun t : ℝ => Complex.arg (-w + Complex.I * ((-t : ℝ) : ℂ)) + Real.pi)
          (w.re / ‖w‖ ^ 2) 0 := by
        have hneg_t : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
        have hc := HasDerivAt.comp (0 : ℝ) (by simpa only [neg_zero] using hdy_na) hneg_t
        change HasDerivAt (fun t : ℝ => Complex.arg (-w + Complex.I * ((-t : ℝ) : ℂ))) _ 0 at hc
        refine (hc.add_const Real.pi).congr_deriv ?_
        simp [norm_neg]; ring
      have hd_out : HasDerivAt γ (deriv γ (Complex.arg w)) (Complex.arg (-w + Complex.I * ((-(0 : ℝ) : ℝ) : ℂ)) + Real.pi) := by
        simp only [neg_zero, Complex.ofReal_zero, mul_zero, add_zero, ← hdγ_neg]
        exact (hγ.differentiable smTop_ne_zero _).hasDerivAt
      dsimp [dy]; rw [hev_y.deriv_eq]; exact deriv_comp_real hd_in hd_out

lemma contDiff_PhiAngle {Bfn : ℂ → ℝ} (hB : ContDiff ℝ smTop Bfn) {ρ : ℝ} (hρ : 0 < ρ)
    {b : ℝ} (hb : b = (∫ w in Metric.closedBall (0 : ℂ) ρ, Bfn w) / (Real.pi * ρ ^ 2)) :
    ContDiff ℝ smTop (PhiAngle Bfn b ρ) :=
  contDiff_iff_contDiffAt.mpr fun w => by
    by_cases h0 : ‖w‖ < 1 / 8
    · have hev : PhiAngle Bfn b ρ =ᶠ[𝓝 w] fun _ => 0 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_norm (continuous_const (y := (1 / 8 : ℝ)))).mem_nhds h0) fun z hz => by
          have hzle : ‖z‖ ≤ 1 / 8 := le_of_lt hz
          dsimp [PhiAngle]
          rw [radCut_one_of_le (r₁ := 1 / 8) (r₂ := 1 / 4) (by norm_num) (by norm_num) hzle, sub_self, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hwne : w ≠ 0 := fun h => by rw [h, norm_zero] at h0; exact h0 (by norm_num)
      have hpa := (periodic_arg_smooth_and_derivs (contDiff_gammaAngle hB b hρ)
        (gammaAngle_periodic_of_avg hB hρ hb) hwne).1
      exact (contDiff_const.sub (contDiff_radCut (1 / 8) (1 / 4))).contDiffAt.mul hpa

lemma PhiAngle_derivs_of_ge {Bfn : ℂ → ℝ} (hB : ContDiff ℝ smTop Bfn) {ρ : ℝ} (hρ : 0 < ρ)
    {b : ℝ} (hb : b = (∫ w in Metric.closedBall (0 : ℂ) ρ, Bfn w) / (Real.pi * ρ ^ 2))
    {w : ℂ} (hw : 1 / 4 < ‖w‖) :
    dx (PhiAngle Bfn b ρ) w = gAngle Bfn b ρ (Complex.arg w) * (-w.im / ‖w‖ ^ 2) ∧
    dy (PhiAngle Bfn b ρ) w = gAngle Bfn b ρ (Complex.arg w) * (w.re / ‖w‖ ^ 2) := by
  have hwne : w ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hw])
  have hev : PhiAngle Bfn b ρ =ᶠ[𝓝 w] fun z => gammaAngle Bfn b ρ (Complex.arg z) :=
    Filter.eventually_of_mem ((isOpen_lt (continuous_const (y := (1 / 4 : ℝ))) continuous_norm).mem_nhds hw) fun z hz => by
      have hzge : 1 / 4 ≤ ‖z‖ := le_of_lt hz
      dsimp [PhiAngle]
      rw [radCut_zero_of_ge (r₁ := 1 / 8) (r₂ := 1 / 4) (by norm_num) (by norm_num) hzge, sub_zero, one_mul]
  obtain ⟨_, hdx, hdy⟩ := periodic_arg_smooth_and_derivs (contDiff_gammaAngle hB b hρ)
    (gammaAngle_periodic_of_avg hB hρ hb) hwne
  have hdg : deriv (gammaAngle Bfn b ρ) (Complex.arg w) = gAngle Bfn b ρ (Complex.arg w) :=
    (hasDerivAt_gammaAngle hB b hρ (Complex.arg w)).deriv
  rw [hdg] at hdx hdy
  have htx : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
    have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
    simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
  have hty : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
    have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
    simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
  have hevx : (fun t : ℝ => PhiAngle Bfn b ρ (w + (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
      fun t => gammaAngle Bfn b ρ (Complex.arg (w + (t : ℂ))) := htx.eventually hev
  have hevy : (fun t : ℝ => PhiAngle Bfn b ρ (w + Complex.I * (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
      fun t => gammaAngle Bfn b ρ (Complex.arg (w + Complex.I * (t : ℂ))) := hty.eventually hev
  exact ⟨hevx.deriv_eq.trans hdx, hevy.deriv_eq.trans hdy⟩

/-- Interior gauge potential `A_int = aLatSym b + ∇(PhiAngle Bfn b ρ)`. -/
noncomputable def aInt1 (Bfn : ℂ → ℝ) (b ρ : ℝ) (w : ℂ) : ℝ :=
  aLatSym1 b w + dx (PhiAngle Bfn b ρ) w

noncomputable def aInt2 (Bfn : ℂ → ℝ) (b ρ : ℝ) (w : ℂ) : ℝ :=
  aLatSym2 b w + dy (PhiAngle Bfn b ρ) w

lemma contDiff_aInt {Bfn : ℂ → ℝ} (hB : ContDiff ℝ smTop Bfn) {ρ : ℝ} (hρ : 0 < ρ)
    {b : ℝ} (hb : b = (∫ w in Metric.closedBall (0 : ℂ) ρ, Bfn w) / (Real.pi * ρ ^ 2)) :
    ContDiff ℝ smTop (aInt1 Bfn b ρ) ∧ ContDiff ℝ smTop (aInt2 Bfn b ρ) :=
  ⟨(contDiff_aLatSym1 b).add (contDiff_dx (contDiff_PhiAngle hB hρ hb)),
   (contDiff_aLatSym2 b).add (contDiff_dy (contDiff_PhiAngle hB hρ hb))⟩

lemma curl_aInt {Bfn : ℂ → ℝ} (hB : ContDiff ℝ smTop Bfn) {ρ : ℝ} (hρ : 0 < ρ)
    {b : ℝ} (hb : b = (∫ w in Metric.closedBall (0 : ℂ) ρ, Bfn w) / (Real.pi * ρ ^ 2)) (w : ℂ) :
    dx (aInt2 Bfn b ρ) w - dy (aInt1 Bfn b ρ) w = b := by
  have hΦ := contDiff_PhiAngle hB hρ hb
  have h1 : dx (aInt2 Bfn b ρ) w = dx (aLatSym2 b) w + dx (dy (PhiAngle Bfn b ρ)) w :=
    dx_add_g (contDiff_aLatSym2 b) (contDiff_dy hΦ) w
  have h2 : dy (aInt1 Bfn b ρ) w = dy (aLatSym1 b) w + dy (dx (PhiAngle Bfn b ρ)) w :=
    dy_add_g (contDiff_aLatSym1 b) (contDiff_dx hΦ) w
  have hcomm := dx_dy_comm hΦ w
  have hcurl := curl_aLatSym b w
  linarith only [h1, h2, hcomm, hcurl]

/-- Exact radial-polar difference `A_rad - A_int` on `‖w‖ > 1/4`:
    `radA1 Bfn w - aInt1 Bfn b ρ w = (-w.im / ‖w‖²) * (-∫_r^ρ s (Bfn(s e^{iθ}) - b) ds)` and
    `radA2 Bfn w - aInt2 Bfn b ρ w = ( w.re / ‖w‖²) * (-∫_r^ρ s (Bfn(s e^{iθ}) - b) ds)`. -/
lemma radA_sub_aInt_eq {Bfn : ℂ → ℝ} (hB : ContDiff ℝ smTop Bfn) {ρ : ℝ} (hρ : 0 < ρ)
    {b : ℝ} (hb : b = (∫ w in Metric.closedBall (0 : ℂ) ρ, Bfn w) / (Real.pi * ρ ^ 2))
    {w : ℂ} (hw_lo : 1 / 4 < ‖w‖) (hw_hi : ‖w‖ ≤ ρ) :
    let rem : ℝ := ∫ s in Set.Ioc ‖w‖ ρ,
      s * (Bfn ((s : ℂ) * ((Real.cos (Complex.arg w) : ℂ) + (Real.sin (Complex.arg w) : ℂ) * Complex.I)) - b)
    radA1 Bfn w - aInt1 Bfn b ρ w = (w.im / ‖w‖ ^ 2) * rem ∧
    radA2 Bfn w - aInt2 Bfn b ρ w = -(w.re / ‖w‖ ^ 2) * rem := by
  intro rem
  have hwn : 0 < ‖w‖ := by linarith only [hw_lo]
  have hw_pol : ∀ t : ℝ, (t : ℂ) * w = ((t * ‖w‖ : ℝ) : ℂ) *
      ((Real.cos (Complex.arg w) : ℂ) + (Real.sin (Complex.arg w) : ℂ) * Complex.I) := fun t => by
    have h := Complex.norm_mul_cos_add_sin_mul_I w
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
    conv_lhs => rw [← h]
    push_cast; ring
  have hrad_rew : ‖w‖ ^ 2 * radPhi Bfn w - b * ‖w‖ ^ 2 / 2 =
      ∫ s in Set.Ioc (0 : ℝ) ‖w‖,
        s * (Bfn ((s : ℂ) * ((Real.cos (Complex.arg w) : ℂ) + (Real.sin (Complex.arg w) : ℂ) * Complex.I)) - b) := by
    dsimp [radPhi]
    have h1 : ‖w‖ ^ 2 * ∫ t in Set.Ioc (0 : ℝ) 1, t * Bfn ((t : ℂ) * w) =
        ∫ s in Set.Ioc (0 : ℝ) ‖w‖, s * Bfn ((s : ℂ) * ((Real.cos (Complex.arg w) : ℂ) + (Real.sin (Complex.arg w) : ℂ) * Complex.I)) := by
      rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le hwn.le]
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun s : ℝ => s * Bfn ((s : ℂ) * ((Real.cos (Complex.arg w) : ℂ) + (Real.sin (Complex.arg w) : ℂ) * Complex.I)))
        (a := (0 : ℝ)) (b := (1 : ℝ)) (c := ‖w‖) hwn.ne'
      simp only [mul_zero, mul_one] at hcomp
      have h2 : ∫ s in (0 : ℝ)..‖w‖, s * Bfn ((s : ℂ) * ((Real.cos (Complex.arg w) : ℂ) + (Real.sin (Complex.arg w) : ℂ) * Complex.I)) =
          ‖w‖ * ∫ t in (0 : ℝ)..1, (‖w‖ * t) * Bfn (((‖w‖ * t : ℝ) : ℂ) * ((Real.cos (Complex.arg w) : ℂ) + (Real.sin (Complex.arg w) : ℂ) * Complex.I)) := by
        have := congrArg (fun x => ‖w‖ * x) hcomp
        rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hwn.ne', one_mul] at this
        exact this.symm
      rw [h2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hw_pol t, show t * ‖w‖ = ‖w‖ * t by ring]; ring
    have h2 : b * ‖w‖ ^ 2 / 2 = ∫ s in Set.Ioc (0 : ℝ) ‖w‖, s * b := by
      rw [← intervalIntegral.integral_of_le hwn.le, intervalIntegral.integral_mul_const, integral_id]; ring
    rw [h1, h2]
    have hI1 : IntegrableOn (fun s : ℝ => s * Bfn ((s : ℂ) * ((Real.cos (Complex.arg w) : ℂ) + (Real.sin (Complex.arg w) : ℂ) * Complex.I))) (Set.Ioc 0 ‖w‖) :=
      ((continuous_id.mul (hB.continuous.comp (Complex.continuous_ofReal.mul continuous_const))).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hI2 : IntegrableOn (fun s : ℝ => s * b) (Set.Ioc 0 ‖w‖) :=
      ((continuous_id.mul continuous_const).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [← integral_sub hI1 hI2]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ => by ring
  have hsplit : gAngle Bfn b ρ (Complex.arg w) =
      (∫ s in Set.Ioc (0 : ℝ) ‖w‖, s * (Bfn ((s : ℂ) * ((Real.cos (Complex.arg w) : ℂ) + (Real.sin (Complex.arg w) : ℂ) * Complex.I)) - b)) + rem := by
    dsimp [gAngle, rem]
    have hunion : Set.Ioc (0 : ℝ) ρ = Set.Ioc (0 : ℝ) ‖w‖ ∪ Set.Ioc ‖w‖ ρ := (Set.Ioc_union_Ioc_eq_Ioc hwn.le hw_hi).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) ‖w‖) (Set.Ioc ‖w‖ ρ) := Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hIc : Continuous (fun s : ℝ => s * (Bfn ((s : ℂ) * ((Real.cos (Complex.arg w) : ℂ) + (Real.sin (Complex.arg w) : ℂ) * Complex.I)) - b)) :=
      continuous_id.mul ((hB.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
      (hIc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (hIc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]
  obtain ⟨hdxΦ, hdyΦ⟩ := PhiAngle_derivs_of_ge hB hρ hb hw_lo
  have hrem_eq : ‖w‖ ^ 2 * radPhi Bfn w - b * ‖w‖ ^ 2 / 2 - gAngle Bfn b ρ (Complex.arg w) = -rem := by
    linarith only [hrad_rew, hsplit]
  constructor
  · dsimp [radA1, aInt1, aLatSym1]; rw [hdxΦ]
    have hne : ‖w‖ ^ 2 ≠ 0 := (pow_pos hwn 2).ne'
    calc -w.im * radPhi Bfn w - (-(b * w.im) / 2 + gAngle Bfn b ρ (Complex.arg w) * (-w.im / ‖w‖ ^ 2))
        = -(w.im / ‖w‖ ^ 2) * (‖w‖ ^ 2 * radPhi Bfn w - b * ‖w‖ ^ 2 / 2 - gAngle Bfn b ρ (Complex.arg w)) := by
            field_simp [hne]; ring
      _ = (w.im / ‖w‖ ^ 2) * rem := by rw [hrem_eq]; ring
  · dsimp [radA2, aInt2, aLatSym2]; rw [hdyΦ]
    have hne : ‖w‖ ^ 2 ≠ 0 := (pow_pos hwn 2).ne'
    calc w.re * radPhi Bfn w - (b * w.re / 2 + gAngle Bfn b ρ (Complex.arg w) * (w.re / ‖w‖ ^ 2))
        = (w.re / ‖w‖ ^ 2) * (‖w‖ ^ 2 * radPhi Bfn w - b * ‖w‖ ^ 2 / 2 - gAngle Bfn b ρ (Complex.arg w)) := by
            field_simp [hne]; ring
      _ = -(w.re / ‖w‖ ^ 2) * rem := by rw [hrem_eq]; ring

/-- The average magnetic field `b_avg = (1 / (π ρ²)) ∫_{B(0, ρ)} Bfn` lies in `[1/2, 2]`
    whenever `1/2 ≤ Bfn ≤ 2` on `B(0, ρ)`. -/
lemma b_avg_mem_Icc {Bfn : ℂ → ℝ} (hB : Continuous Bfn) {ρ : ℝ} (hρ : 0 < ρ)
    (hB_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ, 1 / 2 ≤ Bfn w ∧ Bfn w ≤ 2) :
    let b := (∫ w in Metric.closedBall (0 : ℂ) ρ, Bfn w) / (Real.pi * ρ ^ 2)
    1 / 2 ≤ b ∧ b ≤ 2 := by
  intro b
  have hvol : (volume (Metric.closedBall (0 : ℂ) ρ)).toReal = Real.pi * ρ ^ 2 := by
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hρ.le, ENNReal.coe_toReal]
    change ρ ^ 2 * Real.pi = Real.pi * ρ ^ 2; ring
  have hI : IntegrableOn Bfn (Metric.closedBall (0 : ℂ) ρ) :=
    hB.continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)
  have hlo : (1 / 2) * (Real.pi * ρ ^ 2) ≤ ∫ w in Metric.closedBall (0 : ℂ) ρ, Bfn w := by
    have h := setIntegral_mono_on (integrableOn_const (C := (1 / 2 : ℝ)) measure_closedBall_lt_top.ne) hI
      measurableSet_closedBall fun w hw => (hB_bd w hw).1
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol] at h; linarith only [h]
  have hhi : ∫ w in Metric.closedBall (0 : ℂ) ρ, Bfn w ≤ 2 * (Real.pi * ρ ^ 2) := by
    have h := setIntegral_mono_on hI (integrableOn_const (C := (2 : ℝ)) measure_closedBall_lt_top.ne)
      measurableSet_closedBall fun w hw => (hB_bd w hw).2
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol] at h; linarith only [h]
  have hden : 0 < Real.pi * ρ ^ 2 := by positivity
  exact ⟨(le_div_iff₀ hden).mpr hlo, (div_le_iff₀ hden).mpr hhi⟩

/-- Jensen's inequality for magnetic energy: `∫_{B(0, r₁)} (b_avg - 1)² ≤ ∫_{B(0, ρ)} (Bfn - 1)²`
    for `0 ≤ r₁ ≤ ρ`. -/
lemma jensen_mag_le {Bfn : ℂ → ℝ} (hB : Continuous Bfn) {r₁ ρ : ℝ} (_hr₁ : 0 ≤ r₁) (hle : r₁ ≤ ρ) (hρ : 0 < ρ) :
    let b := (∫ w in Metric.closedBall (0 : ℂ) ρ, Bfn w) / (Real.pi * ρ ^ 2)
    ∫ _w in Metric.closedBall (0 : ℂ) r₁, (b - 1) ^ 2 ≤ ∫ w in Metric.closedBall (0 : ℂ) ρ, (Bfn w - 1) ^ 2 := by
  intro b
  have hvol : (volume (Metric.closedBall (0 : ℂ) ρ)).toReal = Real.pi * ρ ^ 2 := by
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hρ.le, ENNReal.coe_toReal]
    change ρ ^ 2 * Real.pi = Real.pi * ρ ^ 2; ring
  have hI1 : IntegrableOn Bfn (Metric.closedBall (0 : ℂ) ρ) :=
    hB.continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)
  have hI3 : IntegrableOn (fun w : ℂ => (Bfn w - b) ^ 2) (Metric.closedBall (0 : ℂ) ρ) :=
    ((hB.sub continuous_const).pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)
  have hnn : 0 ≤ ∫ w in Metric.closedBall (0 : ℂ) ρ, (Bfn w - b) ^ 2 :=
    setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _
  have hid : ∫ w in Metric.closedBall (0 : ℂ) ρ, (Bfn w - 1) ^ 2 =
      (∫ w in Metric.closedBall (0 : ℂ) ρ, (Bfn w - b) ^ 2) +
      (∫ w in Metric.closedBall (0 : ℂ) ρ, (b - 1) ^ 2) := by
    have hpt : (fun w : ℂ => (Bfn w - 1) ^ 2) =
        fun w => ((Bfn w - b) ^ 2 + (b - 1) ^ 2) + 2 * (b - 1) * (Bfn w - b) := funext fun w => by ring
    have hIc : IntegrableOn (fun _ : ℂ => (b - 1) ^ 2) (Metric.closedBall (0 : ℂ) ρ) :=
      integrableOn_const measure_closedBall_lt_top.ne
    have hI3c : IntegrableOn (fun w : ℂ => (Bfn w - b) ^ 2 + (b - 1) ^ 2) (Metric.closedBall (0 : ℂ) ρ) :=
      hI3.add hIc
    have hIlin : IntegrableOn (fun w : ℂ => 2 * (b - 1) * (Bfn w - b)) (Metric.closedBall (0 : ℂ) ρ) :=
      (hI1.sub (integrableOn_const measure_closedBall_lt_top.ne)).const_mul (2 * (b - 1))
    have hzero : ∫ w in Metric.closedBall (0 : ℂ) ρ, 2 * (b - 1) * (Bfn w - b) = 0 := by
      rw [integral_const_mul, integral_sub hI1 (integrableOn_const measure_closedBall_lt_top.ne),
          setIntegral_const, smul_eq_mul, Measure.real, hvol]
      dsimp [b]; field_simp [Real.pi_pos.ne', hρ.ne']; ring
    rw [hpt, integral_add hI3c hIlin, integral_add hI3 hIc, hzero, add_zero]
  have hmono : ∫ w in Metric.closedBall (0 : ℂ) r₁, (b - 1) ^ 2 ≤
      ∫ w in Metric.closedBall (0 : ℂ) ρ, (b - 1) ^ 2 :=
    setIntegral_mono_set (integrableOn_const measure_closedBall_lt_top.ne)
      (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (Metric.closedBall_subset_closedBall hle))
  linarith only [hid, hnn, hmono]

/-- Bounds on `A_rad - A_int` on the outer `1/Q` collar `[ρ - 1/Q, ρ]` when `1/2 ≤ Bfn ≤ 2` on `B(0, ρ)` and `1 ≤ ρ`. -/
lemma radA_sub_aInt_bound {Bfn : ℂ → ℝ} (hB : ContDiff ℝ smTop Bfn) {ρ Q : ℝ}
    (hQ : 4 ≤ Q) (hρ : 1 ≤ ρ)
    (hB_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ, 1 / 2 ≤ Bfn w ∧ Bfn w ≤ 2)
    {b : ℝ} (hb : b = (∫ w in Metric.closedBall (0 : ℂ) ρ, Bfn w) / (Real.pi * ρ ^ 2))
    {w : ℂ} (hw_lo : ρ - 1 / Q ≤ ‖w‖) (hw_hi : ‖w‖ ≤ ρ) :
    |radA1 Bfn w - aInt1 Bfn b ρ w| ≤ 4 / Q ∧ |radA2 Bfn w - aInt2 Bfn b ρ w| ≤ 4 / Q := by
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hρ_pos : 0 < ρ := by linarith only [hρ]
  have h1Q : 1 / Q ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hQ
  have hwn_ge : ρ / 2 ≤ ‖w‖ := by linarith only [hw_lo, h1Q, hρ]
  have hw_lo' : 1 / 4 < ‖w‖ := by linarith only [hwn_ge, hρ]
  have hwn_pos : 0 < ‖w‖ := by linarith only [hw_lo']
  obtain ⟨hb1, hb2⟩ := b_avg_mem_Icc hB.continuous hρ_pos hB_bd
  rw [← hb] at hb1 hb2
  obtain ⟨heq1, heq2⟩ := radA_sub_aInt_eq hB hρ_pos hb hw_lo' hw_hi
  set rem : ℝ := ∫ s in Set.Ioc ‖w‖ ρ,
    s * (Bfn ((s : ℂ) * ((Real.cos (Complex.arg w) : ℂ) + (Real.sin (Complex.arg w) : ℂ) * Complex.I)) - b)
  have hrem_bd : |rem| ≤ 2 * ρ * (1 / Q) := by
    have hIc : Continuous (fun s : ℝ => s * (Bfn ((s : ℂ) * ((Real.cos (Complex.arg w) : ℂ) + (Real.sin (Complex.arg w) : ℂ) * Complex.I)) - b)) :=
      continuous_id.mul ((hB.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
    have hI : IntegrableOn (fun s : ℝ => s * (Bfn ((s : ℂ) * ((Real.cos (Complex.arg w) : ℂ) + (Real.sin (Complex.arg w) : ℂ) * Complex.I)) - b)) (Set.Ioc ‖w‖ ρ) :=
      hIc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hIcon : IntegrableOn (fun _ : ℝ => 2 * ρ) (Set.Ioc ‖w‖ ρ) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    calc |rem| ≤ ∫ s in Set.Ioc ‖w‖ ρ, |s * (Bfn ((s : ℂ) * ((Real.cos (Complex.arg w) : ℂ) + (Real.sin (Complex.arg w) : ℂ) * Complex.I)) - b)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _s in Set.Ioc ‖w‖ ρ, 2 * ρ :=
          setIntegral_mono_on hI.abs hIcon measurableSet_Ioc fun s hs => by
            have hs_pos : 0 < s := hwn_pos.trans hs.1
            have hmem : (s : ℂ) * ((Real.cos (Complex.arg w) : ℂ) + (Real.sin (Complex.arg w) : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) ρ := by
              rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg hs_pos.le, Complex.ofReal_cos, Complex.ofReal_sin,
                  ← Complex.exp_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hs.2
            obtain ⟨hB1, hB2⟩ := hB_bd _ hmem
            have hdiff : |Bfn _ - b| ≤ 2 := abs_le.mpr ⟨by linarith only [hB1, hb2], by linarith only [hB2, hb1]⟩
            rw [abs_mul, abs_of_pos hs_pos]
            calc s * |Bfn _ - b| ≤ ρ * 2 := mul_le_mul hs.2 hdiff (abs_nonneg _) hρ_pos.le
              _ = 2 * ρ := mul_comm _ _
      _ = (ρ - ‖w‖) * (2 * ρ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hw_hi)]
      _ ≤ (1 / Q) * (2 * ρ) := mul_le_mul_of_nonneg_right (by linarith only [hw_lo]) (by positivity)
      _ = 2 * ρ * (1 / Q) := mul_comm _ _
  have hinv_le : |rem| / ‖w‖ ≤ 4 / Q := by
    calc |rem| / ‖w‖ ≤ (2 * ρ * (1 / Q)) / (ρ / 2) :=
          div_le_div₀ (by positivity) hrem_bd (by positivity) hwn_ge
      _ = 4 / Q := by field_simp [hρ_pos.ne', hQ_pos.ne']; ring
  constructor
  · rw [heq1, abs_mul, abs_div, abs_of_pos (pow_pos hwn_pos 2)]
    have him : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    calc |w.im| / ‖w‖ ^ 2 * |rem|
        ≤ ‖w‖ / ‖w‖ ^ 2 * |rem| := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right him (sq_nonneg _)) (abs_nonneg _)
      _ = |rem| / ‖w‖ := by field_simp [hwn_pos.ne']
      _ ≤ 4 / Q := hinv_le
  · rw [heq2, abs_mul, abs_neg, abs_div, abs_of_pos (pow_pos hwn_pos 2)]
    have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    calc |w.re| / ‖w‖ ^ 2 * |rem|
        ≤ ‖w‖ / ‖w‖ ^ 2 * |rem| := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hre (sq_nonneg _)) (abs_nonneg _)
      _ = |rem| / ‖w‖ := by field_simp [hwn_pos.ne']
      _ ≤ 4 / Q := hinv_le

/-- Interpolated test gauge potential `A_test = (1 - s₁) A_int + s₁ A_rad` with `s₁ = mq3S1 ρ Q`. -/
noncomputable def aTest1 (Bfn : ℂ → ℝ) (b ρ Q : ℝ) (w : ℂ) : ℝ :=
  (1 - mq3S1 ρ Q w) * aInt1 Bfn b ρ w + mq3S1 ρ Q w * radA1 Bfn w

noncomputable def aTest2 (Bfn : ℂ → ℝ) (b ρ Q : ℝ) (w : ℂ) : ℝ :=
  (1 - mq3S1 ρ Q w) * aInt2 Bfn b ρ w + mq3S1 ρ Q w * radA2 Bfn w

lemma contDiff_aTest {Bfn : ℂ → ℝ} (hB : ContDiff ℝ smTop Bfn) {ρ Q : ℝ} (hρ : 0 < ρ)
    {b : ℝ} (hb : b = (∫ w in Metric.closedBall (0 : ℂ) ρ, Bfn w) / (Real.pi * ρ ^ 2)) :
    ContDiff ℝ smTop (aTest1 Bfn b ρ Q) ∧ ContDiff ℝ smTop (aTest2 Bfn b ρ Q) := by
  have hs1 : ContDiff ℝ smTop (mq3S1 ρ Q) :=
    contDiff_ramp.comp (contDiff_const.mul (contDiff_smNorm'.sub contDiff_const))
  obtain ⟨ha1, ha2⟩ := contDiff_aInt hB hρ hb
  exact ⟨((contDiff_const.sub hs1).mul ha1).add (hs1.mul (contDiff_radA1 hB)),
         ((contDiff_const.sub hs1).mul ha2).add (hs1.mul (contDiff_radA2 hB))⟩

lemma aTest_eq_radA_of_ge {Bfn : ℂ → ℝ} {b ρ Q : ℝ} (hQ : 0 < Q) (hρ : 3 / 8 ≤ ρ)
    {w : ℂ} (hw : ρ ≤ ‖w‖) :
    aTest1 Bfn b ρ Q w = radA1 Bfn w ∧ aTest2 Bfn b ρ Q w = radA2 Bfn w := by
  have h1 : mq3S1 ρ Q w = 1 := by
    apply ramp_one_of_ge_one
    rw [smNorm'_eq_norm (hρ.trans hw)]
    have hmul : Q * (1 / Q) = 1 := by field_simp [hQ.ne']
    nlinarith only [hw, hQ, hmul]
  dsimp [aTest1, aTest2]; rw [h1]; simp

lemma aTest_eq_aInt_of_le {Bfn : ℂ → ℝ} {b ρ Q : ℝ} (hQ : 4 ≤ Q) (hρ : 1 ≤ ρ)
    {w : ℂ} (hw : ‖w‖ ≤ ρ - 1 / Q) :
    aTest1 Bfn b ρ Q w = aInt1 Bfn b ρ w ∧ aTest2 Bfn b ρ Q w = aInt2 Bfn b ρ w := by
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have h1Q : 1 / Q ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hQ
  have hsn_le : smNorm' w ≤ ρ - 1 / Q := by
    by_cases h38 : ‖w‖ ≤ 3 / 8
    · exact (smNorm'_le_half h38).trans (by linarith only [hρ, h1Q])
    · rw [smNorm'_eq_norm (not_le.mp h38).le]; exact hw
  have h0 : mq3S1 ρ Q w = 0 :=
    ramp_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hQ_pos.le (sub_nonpos.mpr hsn_le))
  dsimp [aTest1, aTest2]; rw [h0]; simp

/-- Pointwise bound on `curl A_test - 1` on the outer `1/Q` collar `[ρ - 1/Q, ρ]`. -/
lemma curl_aTest_collar_bound {Bfn : ℂ → ℝ} (hB : ContDiff ℝ smTop Bfn) {ρ Q C_r : ℝ}
    (hQ : 4 ≤ Q) (hρ : 1 ≤ ρ) (hCr : ∀ u, |deriv ramp u| ≤ C_r)
    (hB_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ, 1 / 2 ≤ Bfn w ∧ Bfn w ≤ 2)
    {b : ℝ} (hb : b = (∫ w in Metric.closedBall (0 : ℂ) ρ, Bfn w) / (Real.pi * ρ ^ 2))
    {w : ℂ} (hw_lo : ρ - 1 / Q ≤ ‖w‖) (hw_hi : ‖w‖ ≤ ρ) :
    |dx (aTest2 Bfn b ρ Q) w - dy (aTest1 Bfn b ρ Q) w - 1| ≤ 8 * C_r + 3 := by
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hρ_pos : 0 < ρ := by linarith only [hρ]
  have hCr_nn : 0 ≤ C_r := (abs_nonneg _).trans (hCr 0)
  have h1Q : 1 / Q ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hQ
  have h38 : 3 / 8 < ‖w‖ := by linarith only [hw_lo, h1Q, hρ]
  have hs1_cd : ContDiff ℝ smTop (mq3S1 ρ Q) :=
    contDiff_ramp.comp (contDiff_const.mul (contDiff_smNorm'.sub contDiff_const))
  obtain ⟨ha1_cd, ha2_cd⟩ := contDiff_aInt hB hρ_pos hb
  have hrew1 : aTest1 Bfn b ρ Q = fun z => aInt1 Bfn b ρ z + mq3S1 ρ Q z * (radA1 Bfn z - aInt1 Bfn b ρ z) :=
    funext fun z => by dsimp [aTest1]; ring
  have hrew2 : aTest2 Bfn b ρ Q = fun z => aInt2 Bfn b ρ z + mq3S1 ρ Q z * (radA2 Bfn z - aInt2 Bfn b ρ z) :=
    funext fun z => by dsimp [aTest2]; ring
  have hdx2 : dx (aTest2 Bfn b ρ Q) w =
      dx (aInt2 Bfn b ρ) w + dx (mq3S1 ρ Q) w * (radA2 Bfn w - aInt2 Bfn b ρ w) +
      mq3S1 ρ Q w * (dx (radA2 Bfn) w - dx (aInt2 Bfn b ρ) w) := by
    rw [hrew2, dx_add_g ha2_cd (hs1_cd.mul ((contDiff_radA2 hB).sub ha2_cd)) w,
        dx_mul_g hs1_cd ((contDiff_radA2 hB).sub ha2_cd) w,
        dx_sub_g (contDiff_radA2 hB) ha2_cd w]; ring
  have hdy1 : dy (aTest1 Bfn b ρ Q) w =
      dy (aInt1 Bfn b ρ) w + dy (mq3S1 ρ Q) w * (radA1 Bfn w - aInt1 Bfn b ρ w) +
      mq3S1 ρ Q w * (dy (radA1 Bfn) w - dy (aInt1 Bfn b ρ) w) := by
    rw [hrew1, dy_add_g ha1_cd (hs1_cd.mul ((contDiff_radA1 hB).sub ha1_cd)) w,
        dy_mul_g hs1_cd ((contDiff_radA1 hB).sub ha1_cd) w,
        dy_sub_g (contDiff_radA1 hB) ha1_cd w]; ring
  have hcurl_eq : dx (aTest2 Bfn b ρ Q) w - dy (aTest1 Bfn b ρ Q) w =
      (1 - mq3S1 ρ Q w) * b + mq3S1 ρ Q w * Bfn w +
      dx (mq3S1 ρ Q) w * (radA2 Bfn w - aInt2 Bfn b ρ w) -
      dy (mq3S1 ρ Q) w * (radA1 Bfn w - aInt1 Bfn b ρ w) := by
    have hc_int := curl_aInt hB hρ_pos hb w
    have hc_rad := radA_curl_eq hB w
    linear_combination hdx2 - hdy1 + (1 - mq3S1 ρ Q w) * hc_int + mq3S1 ρ Q w * hc_rad
  have hs1_grad : |dx (mq3S1 ρ Q) w| ≤ C_r * Q ∧ |dy (mq3S1 ρ Q) w| ≤ C_r * Q := by
    have hopen : ∀ᶠ z in 𝓝 w, 3 / 8 < ‖z‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds h38
    have hwn : 0 < ‖w‖ := by linarith only [h38]
    have hns : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hev_sn : smNorm' =ᶠ[𝓝 w] fun z => Real.sqrt (z.re ^ 2 + z.im ^ 2) :=
      hopen.mono fun z hz => by
        dsimp only
        rw [smNorm'_eq_norm hz.le, ← Real.sqrt_sq (norm_nonneg z), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
    have hdx_sn : dx smNorm' w = w.re / ‖w‖ := by
      have h1 : HasDerivAt (fun t : ℝ => (w.re + t) ^ 2 + w.im ^ 2) (2 * w.re) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).const_add w.re).pow 2).add_const (w.im ^ 2)).congr_deriv (by dsimp; ring)
      have h2 : HasDerivAt (fun t : ℝ => Real.sqrt ((w.re + t) ^ 2 + w.im ^ 2)) (w.re / ‖w‖) 0 :=
        (h1.sqrt (by simpa [hns] using (pow_pos hwn 2).ne')).congr_deriv (by simp [hns, Real.sqrt_sq hwn.le]; field_simp [hwn.ne'])
      have htx : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
        have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
        simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
      have hevx : (fun t : ℝ => smNorm' (w + (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
          fun t => Real.sqrt ((w.re + t) ^ 2 + w.im ^ 2) :=
        (htx.eventually hev_sn).mono fun t ht => by simpa using ht
      exact hevx.deriv_eq.trans h2.deriv
    have hdy_sn : dy smNorm' w = w.im / ‖w‖ := by
      have h1 : HasDerivAt (fun t : ℝ => w.re ^ 2 + (w.im + t) ^ 2) (2 * w.im) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).const_add w.im).pow 2).const_add (w.re ^ 2)).congr_deriv (by dsimp; ring)
      have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (w.re ^ 2 + (w.im + t) ^ 2)) (w.im / ‖w‖) 0 :=
        (h1.sqrt (by simpa [hns] using (pow_pos hwn 2).ne')).congr_deriv (by simp [hns, Real.sqrt_sq hwn.le]; field_simp [hwn.ne'])
      have hty : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
        have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
      have hevy : (fun t : ℝ => smNorm' (w + Complex.I * (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
          fun t => Real.sqrt (w.re ^ 2 + (w.im + t) ^ 2) :=
        (hty.eventually hev_sn).mono fun t ht => by simpa using ht
      exact hevy.deriv_eq.trans h2.deriv
    have hdx_s1 : dx (mq3S1 ρ Q) w = deriv ramp (Q * (smNorm' w - (ρ - 1 / Q))) * (Q * (w.re / ‖w‖)) := by
      have hd1 := hasDerivAt_dx_g (contDiff_smNorm'.differentiable smTop_ne_zero w)
      have hlin := (hd1.sub_const (ρ - 1 / Q)).const_mul Q
      have hd_r : HasDerivAt ramp (deriv ramp (Q * (smNorm' w - (ρ - 1 / Q)))) (Q * (smNorm' (w + ((0 : ℝ) : ℂ)) - (ρ - 1 / Q))) := by
        simp only [Complex.ofReal_zero, add_zero]; exact (contDiff_ramp.differentiable smTop_ne_zero _).hasDerivAt
      rw [← hdx_sn]; exact (hd_r.comp (0 : ℝ) hlin).deriv
    have hdy_s1 : dy (mq3S1 ρ Q) w = deriv ramp (Q * (smNorm' w - (ρ - 1 / Q))) * (Q * (w.im / ‖w‖)) := by
      have hd1 := hasDerivAt_dy_g (contDiff_smNorm'.differentiable smTop_ne_zero w)
      have hlin := (hd1.sub_const (ρ - 1 / Q)).const_mul Q
      have hd_r : HasDerivAt ramp (deriv ramp (Q * (smNorm' w - (ρ - 1 / Q)))) (Q * (smNorm' (w + Complex.I * ((0 : ℝ) : ℂ)) - (ρ - 1 / Q))) := by
        simp only [Complex.ofReal_zero, mul_zero, add_zero]; exact (contDiff_ramp.differentiable smTop_ne_zero _).hasDerivAt
      rw [← hdy_sn]; exact (hd_r.comp (0 : ℝ) hlin).deriv
    constructor
    · rw [hdx_s1, abs_mul, abs_mul, abs_of_pos hQ_pos, abs_div, abs_of_pos hwn]
      have hr : |w.re| / ‖w‖ ≤ 1 := (div_le_one hwn).mpr (Complex.abs_re_le_norm w)
      calc |deriv ramp _| * (Q * (|w.re| / ‖w‖)) ≤ C_r * (Q * 1) :=
            mul_le_mul (hCr _) (mul_le_mul_of_nonneg_left hr hQ_pos.le) (by positivity) hCr_nn
        _ = C_r * Q := by ring
    · rw [hdy_s1, abs_mul, abs_mul, abs_of_pos hQ_pos, abs_div, abs_of_pos hwn]
      have hi : |w.im| / ‖w‖ ≤ 1 := (div_le_one hwn).mpr (Complex.abs_im_le_norm w)
      calc |deriv ramp _| * (Q * (|w.im| / ‖w‖)) ≤ C_r * (Q * 1) :=
            mul_le_mul (hCr _) (mul_le_mul_of_nonneg_left hi hQ_pos.le) (by positivity) hCr_nn
        _ = C_r * Q := by ring
  obtain ⟨hd1, hd2⟩ := radA_sub_aInt_bound hB hQ hρ hB_bd hb hw_lo hw_hi
  obtain ⟨hb1, hb2⟩ := b_avg_mem_Icc hB.continuous hρ_pos hB_bd
  rw [← hb] at hb1 hb2
  obtain ⟨hB1, hB2⟩ := hB_bd w (by simpa [Metric.mem_closedBall] using hw_hi)
  have hs1_m : 0 ≤ mq3S1 ρ Q w ∧ mq3S1 ρ Q w ≤ 1 := ramp_mem_Icc (Q * (smNorm' w - (ρ - 1 / Q)))
  have hmix : |(1 - mq3S1 ρ Q w) * b + mq3S1 ρ Q w * Bfn w - 1| ≤ 3 := by
    have hlo : 1 / 2 ≤ (1 - mq3S1 ρ Q w) * b + mq3S1 ρ Q w * Bfn w := by
      nlinarith only [hs1_m.1, hs1_m.2, hb1, hB1]
    have hhi : (1 - mq3S1 ρ Q w) * b + mq3S1 ρ Q w * Bfn w ≤ 2 := by
      nlinarith only [hs1_m.1, hs1_m.2, hb2, hB2]
    exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
  have ht1 : |dx (mq3S1 ρ Q) w * (radA2 Bfn w - aInt2 Bfn b ρ w)| ≤ 4 * C_r := by
    rw [abs_mul]
    calc |dx (mq3S1 ρ Q) w| * |radA2 Bfn w - aInt2 Bfn b ρ w|
        ≤ (C_r * Q) * (4 / Q) := mul_le_mul hs1_grad.1 hd2 (abs_nonneg _) (by positivity)
      _ = 4 * C_r := by field_simp [hQ_pos.ne']
  have ht2 : |dy (mq3S1 ρ Q) w * (radA1 Bfn w - aInt1 Bfn b ρ w)| ≤ 4 * C_r := by
    rw [abs_mul]
    calc |dy (mq3S1 ρ Q) w| * |radA1 Bfn w - aInt1 Bfn b ρ w|
        ≤ (C_r * Q) * (4 / Q) := mul_le_mul hs1_grad.2 hd1 (abs_nonneg _) (by positivity)
      _ = 4 * C_r := by field_simp [hQ_pos.ne']
  rw [hcurl_eq]
  have hrew : (1 - mq3S1 ρ Q w) * b + mq3S1 ρ Q w * Bfn w +
      dx (mq3S1 ρ Q) w * (radA2 Bfn w - aInt2 Bfn b ρ w) -
      dy (mq3S1 ρ Q) w * (radA1 Bfn w - aInt1 Bfn b ρ w) - 1 =
      ((1 - mq3S1 ρ Q w) * b + mq3S1 ρ Q w * Bfn w - 1) +
      dx (mq3S1 ρ Q) w * (radA2 Bfn w - aInt2 Bfn b ρ w) -
      dy (mq3S1 ρ Q) w * (radA1 Bfn w - aInt1 Bfn b ρ w) := by ring
  rw [hrew]
  calc _ ≤ |((1 - mq3S1 ρ Q w) * b + mq3S1 ρ Q w * Bfn w - 1) +
            dx (mq3S1 ρ Q) w * (radA2 Bfn w - aInt2 Bfn b ρ w)| +
          |dy (mq3S1 ρ Q) w * (radA1 Bfn w - aInt1 Bfn b ρ w)| := abs_sub _ _
    _ ≤ |(1 - mq3S1 ρ Q w) * b + mq3S1 ρ Q w * Bfn w - 1| +
          |dx (mq3S1 ρ Q) w * (radA2 Bfn w - aInt2 Bfn b ρ w)| +
          |dy (mq3S1 ρ Q) w * (radA1 Bfn w - aInt1 Bfn b ρ w)| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 3 + 4 * C_r + 4 * C_r := by linarith only [hmix, ht1, ht2]
    _ = 8 * C_r + 3 := by ring

/-- Collar phase factor `eCol Bfn b ρ k w = exp(i * PhiAngle Bfn b ρ w) * powUnit k w`. -/
noncomputable def eCol (Bfn : ℂ → ℝ) (b ρ : ℝ) (k : ℤ) (w : ℂ) : ℂ :=
  Complex.exp (Complex.I * (PhiAngle Bfn b ρ w : ℂ)) * powUnit k w

noncomputable def eColInv (Bfn : ℂ → ℝ) (b ρ : ℝ) (k : ℤ) (w : ℂ) : ℂ :=
  Complex.exp (-Complex.I * (PhiAngle Bfn b ρ w : ℂ)) * powUnit (-k) w

lemma contDiff_eCol {Bfn : ℂ → ℝ} (hB : ContDiff ℝ smTop Bfn) {ρ : ℝ} (hρ : 0 < ρ)
    {b : ℝ} (hb : b = (∫ w in Metric.closedBall (0 : ℂ) ρ, Bfn w) / (Real.pi * ρ ^ 2)) (k : ℤ) :
    ContDiff ℝ smTop (eCol Bfn b ρ k) ∧ ContDiff ℝ smTop (eColInv Bfn b ρ k) := by
  have hΦ := contDiff_PhiAngle hB hρ hb
  exact ⟨(Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hΦ))).mul (contDiff_powUnit k),
         (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hΦ))).mul (contDiff_powUnit (-k))⟩

lemma eCol_norm_eq_one (Bfn : ℂ → ℝ) (b ρ : ℝ) (k : ℤ) {w : ℂ} (hw : 3 / 8 ≤ ‖w‖) :
    ‖eCol Bfn b ρ k w‖ = 1 ∧ ‖eColInv Bfn b ρ k w‖ = 1 := by
  constructor
  · dsimp [eCol]; rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, powUnit_norm_eq_one k hw]
  · dsimp [eColInv]
    rw [norm_mul, show -Complex.I * (PhiAngle Bfn b ρ w : ℂ) = ((-PhiAngle Bfn b ρ w : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, powUnit_norm_eq_one (-k) hw]

lemma eCol_mul_inv (Bfn : ℂ → ℝ) (b ρ : ℝ) (k : ℤ) {w : ℂ} (hw : 3 / 8 ≤ ‖w‖) :
    eCol Bfn b ρ k w * eColInv Bfn b ρ k w = 1 := by
  dsimp [eCol, eColInv]
  calc Complex.exp (Complex.I * (PhiAngle Bfn b ρ w : ℂ)) * powUnit k w *
        (Complex.exp (-Complex.I * (PhiAngle Bfn b ρ w : ℂ)) * powUnit (-k) w)
      = (Complex.exp (Complex.I * (PhiAngle Bfn b ρ w : ℂ)) * Complex.exp (-Complex.I * (PhiAngle Bfn b ρ w : ℂ))) *
        (powUnit k w * powUnit (-k) w) := by ring
    _ = 1 := by rw [← Complex.exp_add, show Complex.I * (PhiAngle Bfn b ρ w : ℂ) + -Complex.I * (PhiAngle Bfn b ρ w : ℂ) = 0 by ring,
                    Complex.exp_zero, powUnit_mul_neg k hw, mul_one]

/-- Residual collar gauge potential `aCol(b, k) = aLatSym(b) - k ∇θ = (b/2 - k/‖w‖²) (-w.im, w.re)`. -/
noncomputable def aCol1 (b : ℝ) (k : ℤ) (w : ℂ) : ℝ := -(b * w.im) / 2 - (k : ℝ) * (-w.im / ‖w‖ ^ 2)
noncomputable def aCol2 (b : ℝ) (k : ℤ) (w : ℂ) : ℝ := b * w.re / 2 - (k : ℝ) * (w.re / ‖w‖ ^ 2)

/-- Exact covariant derivative identity under multiplication by `eCol`:
    on `‖w‖ > 3/8`, `cov(P * eCol, aInt) = cov(P, aCol) * eCol`! -/
lemma cov_mul_eCol {Bfn : ℂ → ℝ} (hB : ContDiff ℝ smTop Bfn) {ρ : ℝ} (hρ : 0 < ρ)
    {b : ℝ} (hb : b = (∫ w in Metric.closedBall (0 : ℂ) ρ, Bfn w) / (Real.pi * ρ ^ 2))
    (k : ℤ) {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P) {w : ℂ} (hw : 3 / 8 < ‖w‖) :
    covX (fun z => P z * eCol Bfn b ρ k z, aInt1 Bfn b ρ, aInt2 Bfn b ρ) w =
      covX (P, aCol1 b k, aCol2 b k) w * eCol Bfn b ρ k w ∧
    covY (fun z => P z * eCol Bfn b ρ k z, aInt1 Bfn b ρ, aInt2 Bfn b ρ) w =
      covY (P, aCol1 b k, aCol2 b k) w * eCol Bfn b ρ k w := by
  have hΦ := contDiff_PhiAngle hB hρ hb
  have hPk_cd : ContDiff ℝ smTop (fun z => P z * powUnit k z) := hP.mul (contDiff_powUnit k)
  have hP_d : DifferentiableAt ℝ P w := hP.differentiable smTop_ne_zero w
  have hu_d : DifferentiableAt ℝ (powUnit k) w := (contDiff_powUnit k).differentiable smTop_ne_zero w
  obtain ⟨hux, huy⟩ := powUnit_derivs k hw
  have hpx := hasDerivAt_cdx_g hP_d
  have hpy := hasDerivAt_cdy_g hP_d
  have hkx := hasDerivAt_cdx_g hu_d
  have hky := hasDerivAt_cdy_g hu_d
  have hpe_eq : (fun z => P z * eCol Bfn b ρ k z) =
      fun z => (P z * powUnit k z) * Complex.exp (Complex.I * (PhiAngle Bfn b ρ z : ℂ)) :=
    funext fun z => by dsimp [eCol]; ring
  obtain ⟨hcx_ph, hcy_ph⟩ := cov_phase_mul (A1 := aLatSym1 b) (A2 := aLatSym2 b) hPk_cd hΦ w
  have ha1_eq : aInt1 Bfn b ρ = fun z => aLatSym1 b z + dx (PhiAngle Bfn b ρ) z := rfl
  have ha2_eq : aInt2 Bfn b ρ = fun z => aLatSym2 b z + dy (PhiAngle Bfn b ρ) z := rfl
  rw [hpe_eq, ha1_eq, ha2_eq, hcx_ph, hcy_ph]
  constructor
  · have hdx_pk : cdx (fun z => P z * powUnit k z) w =
        cdx P w * powUnit k w + P w * cdx (powUnit k) w := by
      have hd : deriv (fun t : ℝ => P (w + (t : ℂ)) * powUnit k (w + (t : ℂ))) 0 = _ := (hpx.mul hkx).deriv
      change deriv (fun t : ℝ => P (w + (t : ℂ)) * powUnit k (w + (t : ℂ))) 0 = _
      rw [hd]; simp only [Complex.ofReal_zero, add_zero]
    change (cdx (fun z => P z * powUnit k z) w - Complex.I * (aLatSym1 b w : ℂ) * (P w * powUnit k w)) *
        Complex.exp (Complex.I * (PhiAngle Bfn b ρ w : ℂ)) = _
    rw [hdx_pk, hux]; dsimp [covX, cdx, aCol1, aLatSym1, eCol]; push_cast; ring
  · have hdy_pk : cdy (fun z => P z * powUnit k z) w =
        cdy P w * powUnit k w + P w * cdy (powUnit k) w := by
      have hd : deriv (fun t : ℝ => P (w + Complex.I * (t : ℂ)) * powUnit k (w + Complex.I * (t : ℂ))) 0 = _ := (hpy.mul hky).deriv
      change deriv (fun t : ℝ => P (w + Complex.I * (t : ℂ)) * powUnit k (w + Complex.I * (t : ℂ))) 0 = _
      rw [hd]; simp only [Complex.ofReal_zero, mul_zero, add_zero]
    change (cdy (fun z => P z * powUnit k z) w - Complex.I * (aLatSym2 b w : ℂ) * (P w * powUnit k w)) *
        Complex.exp (Complex.I * (PhiAngle Bfn b ρ w : ℂ)) = _
    rw [hdy_pk, huy]; dsimp [covY, cdy, aCol2, aLatSym2, eCol]; push_cast; ring

/-- Uniform bound `|aCol1|, |aCol2| ≤ 5` on any collar `|‖w‖ - r₃| ≤ 1/2` (`r₃ ≥ 1/2`, `1/2 ≤ b ≤ 2`)
    when `k = ⌊b * r₃² / 2⌋`! -/
lemma aCol_bound {b r₃ : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 2) (hr₃ : 1 / 2 ≤ r₃)
    {w : ℂ} (hw_lo : 3 / 8 ≤ ‖w‖) (hw_dist : |‖w‖ - r₃| ≤ 1 / 2) :
    let k : ℤ := ⌊b * r₃ ^ 2 / 2⌋
    |aCol1 b k w| ≤ 5 ∧ |aCol2 b k w| ≤ 5 := by
  intro k
  have hwn : 0 < ‖w‖ := by linarith only [hw_lo]
  have hk_le : (k : ℝ) ≤ b * r₃ ^ 2 / 2 := Int.floor_le _
  have hk_gt : b * r₃ ^ 2 / 2 - 1 < (k : ℝ) := by linarith only [Int.lt_floor_add_one (b * r₃ ^ 2 / 2)]
  have hdiff_k : |b * r₃ ^ 2 / 2 - (k : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith only [hk_le], by linarith only [hk_gt]⟩
  have hrad : |b * ‖w‖ / 2 - (k : ℝ) / ‖w‖| ≤ 5 := by
    have hsplit : b * ‖w‖ / 2 - (k : ℝ) / ‖w‖ =
        (b * (‖w‖ ^ 2 - r₃ ^ 2) / 2 + (b * r₃ ^ 2 / 2 - (k : ℝ))) / ‖w‖ := by
      field_simp [hwn.ne']; ring
    rw [hsplit, abs_div, abs_of_pos hwn]
    have hsum_le : ‖w‖ + r₃ ≤ 2 * ‖w‖ + 1 / 2 := by linarith only [(abs_le.mp hw_dist).1]
    have hsq_diff : |‖w‖ ^ 2 - r₃ ^ 2| ≤ (2 * ‖w‖ + 1 / 2) * (1 / 2) := by
      rw [show ‖w‖ ^ 2 - r₃ ^ 2 = (‖w‖ + r₃) * (‖w‖ - r₃) by ring, abs_mul, abs_of_pos (by positivity : 0 < ‖w‖ + r₃)]
      exact mul_le_mul hsum_le hw_dist (abs_nonneg _) (by positivity)
    have hterm1 : |b * (‖w‖ ^ 2 - r₃ ^ 2) / 2| ≤ ‖w‖ + 1 / 4 := by
      rw [abs_div, abs_mul, abs_of_pos (by linarith only [hb1] : 0 < b), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : b * |‖w‖ ^ 2 - r₃ ^ 2| ≤ 2 * ((2 * ‖w‖ + 1 / 2) * (1 / 2)) :=
        mul_le_mul hb2 hsq_diff (abs_nonneg _) (by norm_num)
      linarith only [h1]
    have hnum : |b * (‖w‖ ^ 2 - r₃ ^ 2) / 2 + (b * r₃ ^ 2 / 2 - (k : ℝ))| ≤ ‖w‖ + 5 / 4 :=
      (abs_add_le _ _).trans (by linarith only [hterm1, hdiff_k])
    rw [div_le_iff₀ hwn]
    linarith only [hnum, hw_lo]
  constructor
  · have hrew : aCol1 b k w = (-w.im / ‖w‖) * (b * ‖w‖ / 2 - (k : ℝ) / ‖w‖) := by
      dsimp [aCol1]; field_simp [hwn.ne']; ring
    rw [hrew, abs_mul, abs_div, abs_neg, abs_of_pos hwn]
    have h1 : |w.im| / ‖w‖ ≤ 1 := (div_le_one hwn).mpr (Complex.abs_im_le_norm w)
    calc |w.im| / ‖w‖ * |b * ‖w‖ / 2 - (k : ℝ) / ‖w‖| ≤ 1 * 5 := mul_le_mul h1 hrad (abs_nonneg _) zero_le_one
      _ = 5 := one_mul _
  · have hrew : aCol2 b k w = (w.re / ‖w‖) * (b * ‖w‖ / 2 - (k : ℝ) / ‖w‖) := by
      dsimp [aCol2]; field_simp [hwn.ne']
    rw [hrew, abs_mul, abs_div, abs_of_pos hwn]
    have h1 : |w.re| / ‖w‖ ≤ 1 := (div_le_one hwn).mpr (Complex.abs_re_le_norm w)
    calc |w.re| / ‖w‖ * |b * ‖w‖ / 2 - (k : ℝ) / ‖w‖| ≤ 1 * 5 := mul_le_mul h1 hrad (abs_nonneg _) zero_le_one
      _ = 5 := one_mul _

end GeoSampleMI1
