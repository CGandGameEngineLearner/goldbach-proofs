import Conjectures.TriangleLogSaving.Gi03.HTransform

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Goldbach Proofs, Goldbach.SingleNGallagherMajorArcGrh,
   at 133b0fd6fb. Modularized for GI03 and changed the input on zeros
   to unit interval estimates and compact finiteness. -/

namespace GIB.Harmonic
open MeasureTheory

/-! ### Group F: non-stationary phase -/

/-- Region of pairs (kappa, v) where the normalised phase derivative 1 + kappa exp v is
positive. -/
def F_U : Set (ℝ × ℝ) := {p | 0 < 1 + p.1 * Real.exp p.2}

theorem F_isOpen_U : IsOpen F_U := by
  unfold F_U
  exact isOpen_lt continuous_const (by fun_prop)

/-- Region where the amplitude vanishes identically. -/
def F_O : Set (ℝ × ℝ) := {p | Real.exp p.2 < 1 / 5} ∪ {p | 4 / 5 < Real.exp p.2}

theorem F_isOpen_O : IsOpen F_O := by
  unfold F_O
  exact (isOpen_lt (by fun_prop) continuous_const).union (isOpen_lt continuous_const (by fun_prop))

/-- Inverse of the normalised phase derivative. -/
noncomputable def F_G (p : ℝ × ℝ) : ℝ := (1 + p.1 * Real.exp p.2)⁻¹

theorem F_contDiffOn_G : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F_G F_U := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => 1 + p.1 * Real.exp p.2) := by
    fun_prop
  exact h.contDiffOn.inv (fun p hp => ne_of_gt hp)

/-- The iterated amplitudes: start with W (exp v) exp (v / 2), then repeatedly divide by the
normalised phase derivative and differentiate in v. -/
noncomputable def F_iter (W : ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => fun p => W (Real.exp p.2) * Real.exp (p.2 / 2)
  | (k + 1) => fun p => fderiv ℝ (fun x => F_iter W k x * F_G x) p ((0 : ℝ), (1 : ℝ))

theorem F_contDiffOn_iter (W : ℝ → ℝ) (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W) (k : ℕ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F_iter W k) F_U := by
  induction k with
  | zero =>
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => Real.exp p.2) := by
      fun_prop
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => Real.exp (p.2 / 2)) := by
      fun_prop
    exact ((hW.comp h1).mul h2).contDiffOn
  | succ k ih =>
    have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => F_iter W k x * F_G x) F_U :=
      ih.mul F_contDiffOn_G
    have h2 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fderiv ℝ (fun x => F_iter W k x * F_G x)) F_U :=
      h1.fderiv_of_isOpen F_isOpen_U (by simp)
    exact h2.clm_apply contDiffOn_const

theorem F_hasDerivAt_iter (W : ℝ → ℝ) (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W) (k : ℕ)
    (κ v : ℝ) (hp : (κ, v) ∈ F_U) :
    HasDerivAt (fun t : ℝ => F_iter W k (κ, t) * F_G (κ, t)) (F_iter W (k + 1) (κ, v)) v := by
  have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => F_iter W k x * F_G x) F_U :=
    (F_contDiffOn_iter W hW k).mul F_contDiffOn_G
  have h2 : DifferentiableAt ℝ (fun x => F_iter W k x * F_G x) (κ, v) :=
    (h1.contDiffAt (F_isOpen_U.mem_nhds hp)).differentiableAt (by simp)
  have h3 : HasDerivAt (fun t : ℝ => ((κ, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) v :=
    (hasDerivAt_const v κ).prodMk (hasDerivAt_id v)
  exact h2.hasFDerivAt.comp_hasDerivAt v h3

theorem F_iter_eq_zero (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (k : ℕ) :
    ∀ p ∈ F_O, F_iter W k p = 0 := by
  induction k with
  | zero =>
    intro p hp
    have hW0 : W (Real.exp p.2) = 0 := by
      by_contra h
      have hmem := hsupp (Function.mem_support.mpr h)
      rcases hp with hp | hp
      · exact absurd hmem.1 (not_le.mpr hp)
      · exact absurd hmem.2 (not_le.mpr hp)
    simp [F_iter, hW0]
  | succ k ih =>
    intro p hp
    have hev : (fun x => F_iter W k x * F_G x) =ᶠ[nhds p] (fun _ => (0 : ℝ)) := by
      filter_upwards [F_isOpen_O.mem_nhds hp] with x hx
      rw [ih x hx, zero_mul]
    show fderiv ℝ (fun x => F_iter W k x * F_G x) p ((0 : ℝ), (1 : ℝ)) = 0
    rw [hev.fderiv_eq]
    simp

theorem F_mem_U (κ v : ℝ) (hκ : |κ| ≤ 1 / 2) (hv : v ≤ 0) : (κ, v) ∈ F_U := by
  have he : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr hv
  have hpos : 0 < Real.exp v := Real.exp_pos v
  have h1 := abs_le.mp hκ
  show 0 < 1 + κ * Real.exp v
  nlinarith [h1.1, h1.2]

theorem F_mem_O_left (κ v : ℝ) (hv : v ≤ -5) : (κ, v) ∈ F_O := by
  left
  show Real.exp v < 1 / 5
  have h1 : Real.exp v ≤ Real.exp (-5) := Real.exp_le_exp.mpr hv
  have h2 : (5 : ℝ) + 1 ≤ Real.exp 5 := Real.add_one_le_exp 5
  have h3 : Real.exp (-5) = (Real.exp 5)⁻¹ := Real.exp_neg 5
  have h4 : (Real.exp 5)⁻¹ < 1 / 5 := by
    rw [inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  linarith

theorem F_mem_O_right (κ v : ℝ) (hv : 0 ≤ v) : (κ, v) ∈ F_O := by
  right
  show 4 / 5 < Real.exp v
  have h1 : (1 : ℝ) ≤ Real.exp v := Real.one_le_exp hv
  linarith

/-- One integration by parts against the oscillating factor on the interval from -5 to 0. -/
theorem F_ibp (B B' : ℝ → ℝ) (γ lam : ℝ)
    (hB : ∀ v ∈ Set.Icc (-5 : ℝ) 0, HasDerivAt B (B' v) v)
    (hB' : ContinuousOn B' (Set.Icc (-5 : ℝ) 0))
    (ha : B (-5) = 0) (hb : B 0 = 0) :
    ∫ v in (-5 : ℝ)..0, ((B v * (γ + 2 * Real.pi * lam * Real.exp v) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I) =
      Complex.I * ∫ v in (-5 : ℝ)..0, ((B' v : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I) := by
  have hE : ∀ x : ℝ, HasDerivAt
      (fun v : ℝ => Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((γ * x + 2 * Real.pi * lam * Real.exp x : ℝ) : ℂ) * Complex.I) *
        (((γ + 2 * Real.pi * lam * Real.exp x : ℝ) : ℂ) * Complex.I)) x := by
    intro x
    have h1 : HasDerivAt (fun v : ℝ => γ * v + 2 * Real.pi * lam * Real.exp v)
        (γ + 2 * Real.pi * lam * Real.exp x) x := by
      have h0 := ((hasDerivAt_id' x).const_mul γ).add
        ((Real.hasDerivAt_exp x).const_mul (2 * Real.pi * lam))
      rw [mul_one] at h0
      exact h0
    exact ((h1.ofReal_comp).mul_const Complex.I).cexp
  have hEc : Continuous
      (fun v : ℝ => Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) *
        Complex.I)) := by
    fun_prop
  have hu : ∀ x ∈ Set.uIcc (-5 : ℝ) 0,
      HasDerivAt (fun v : ℝ => ((B v : ℝ) : ℂ)) ((B' x : ℝ) : ℂ) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact (hB x hx).ofReal_comp
  have hu' : IntervalIntegrable (fun x : ℝ => ((B' x : ℝ) : ℂ)) volume (-5) 0 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num)]
    exact Complex.continuous_ofReal.comp_continuousOn hB'
  have hv' : IntervalIntegrable
      (fun x : ℝ => Complex.exp (((γ * x + 2 * Real.pi * lam * Real.exp x : ℝ) : ℂ) *
        Complex.I) * (((γ + 2 * Real.pi * lam * Real.exp x : ℝ) : ℂ) * Complex.I))
      volume (-5) 0 := by
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu (fun x _ => hE x) hu' hv'
  have hL : ∫ v in (-5 : ℝ)..0, ((B v * (γ + 2 * Real.pi * lam * Real.exp v) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I) =
      -Complex.I * ∫ x in (-5 : ℝ)..0, ((B x : ℝ) : ℂ) *
        (Complex.exp (((γ * x + 2 * Real.pi * lam * Real.exp x : ℝ) : ℂ) * Complex.I) *
          (((γ + 2 * Real.pi * lam * Real.exp x : ℝ) : ℂ) * Complex.I)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    rw [Complex.ofReal_mul (B x)]
    linear_combination ((B x : ℂ) * ((γ + 2 * Real.pi * lam * Real.exp x : ℝ) : ℂ) *
      Complex.exp (((γ * x + 2 * Real.pi * lam * Real.exp x : ℝ) : ℂ) * Complex.I)) *
        Complex.I_sq
  rw [hL, key, ha, hb]
  simp

/-- One step of the iteration: the amplitude of index k is traded for the amplitude of index
k + 1 at the cost of a factor I / gamma. -/
theorem F_step (W : ℝ → ℝ) (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (k : ℕ) (κ γ lam : ℝ)
    (hκ : |κ| ≤ 1 / 2) (hγ : γ ≠ 0) (hlam : 2 * Real.pi * lam = κ * γ) :
    ∫ v in (-5 : ℝ)..0, ((F_iter W k (κ, v) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I) =
      Complex.I / (γ : ℂ) * ∫ v in (-5 : ℝ)..0, ((F_iter W (k + 1) (κ, v) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I) := by
  have hmemU : ∀ v ∈ Set.Icc (-5 : ℝ) 0, (κ, v) ∈ F_U := fun v hv => F_mem_U κ v hκ hv.2
  have hB : ∀ v ∈ Set.Icc (-5 : ℝ) 0,
      HasDerivAt (fun t : ℝ => F_iter W k (κ, t) * F_G (κ, t)) (F_iter W (k + 1) (κ, v)) v :=
    fun v hv => F_hasDerivAt_iter W hW k κ v (hmemU v hv)
  have hB' : ContinuousOn (fun v : ℝ => F_iter W (k + 1) (κ, v)) (Set.Icc (-5 : ℝ) 0) := by
    have hc : ContinuousOn (F_iter W (k + 1)) F_U :=
      (F_contDiffOn_iter W hW (k + 1)).continuousOn
    have hpair : ContinuousOn (fun v : ℝ => ((κ, v) : ℝ × ℝ)) (Set.Icc (-5 : ℝ) 0) := by
      fun_prop
    exact hc.comp hpair hmemU
  have ha : F_iter W k (κ, -5) * F_G (κ, -5) = 0 := by
    rw [F_iter_eq_zero W hsupp k _ (F_mem_O_left κ (-5) le_rfl), zero_mul]
  have hb : F_iter W k (κ, 0) * F_G (κ, 0) = 0 := by
    rw [F_iter_eq_zero W hsupp k _ (F_mem_O_right κ 0 le_rfl), zero_mul]
  have key := F_ibp (fun t : ℝ => F_iter W k (κ, t) * F_G (κ, t))
    (fun v : ℝ => F_iter W (k + 1) (κ, v)) γ lam hB hB' ha hb
  have hL : ∫ v in (-5 : ℝ)..0,
        ((F_iter W k (κ, v) * F_G (κ, v) * (γ + 2 * Real.pi * lam * Real.exp v) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I) =
      (γ : ℂ) * ∫ v in (-5 : ℝ)..0, ((F_iter W k (κ, v) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun v hv => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at hv
    have hpos : 0 < 1 + κ * Real.exp v := hmemU v hv
    have hne : 1 + κ * Real.exp v ≠ 0 := hpos.ne'
    have hreal : F_iter W k (κ, v) * F_G (κ, v) * (γ + 2 * Real.pi * lam * Real.exp v) =
        γ * F_iter W k (κ, v) := by
      rw [hlam]
      simp only [F_G]
      field_simp
    show ((F_iter W k (κ, v) * F_G (κ, v) * (γ + 2 * Real.pi * lam * Real.exp v) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I) =
      (γ : ℂ) * (((F_iter W k (κ, v) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I))
    rw [hreal, Complex.ofReal_mul]
    ring
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have key2 := hL.symm.trans key
  rw [div_mul_eq_mul_div, ← key2, mul_div_cancel_left₀ _ hγc]

/-- Three integrations by parts in the logarithmic variable: the phase
gamma * v + 2 pi lam exp v has derivative of size at least 3 |gamma| / 5 on the support of
v -> W (exp v) as soon as 4 pi |lam| <= |gamma|. -/
theorem nonstationary_phase_cubic (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lam γ : ℝ), 1 ≤ |γ| → 4 * Real.pi * |lam| ≤ |γ| →
      ‖∫ v : ℝ, ((W (Real.exp v) * Real.exp (v / 2) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I)‖ ≤
        C / |γ| ^ 3 := by
  have hWs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W := contDiff_infty.mpr hW
  have hK : IsCompact (Set.Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Set.Icc (-5 : ℝ) 0) :=
    isCompact_Icc.prod isCompact_Icc
  have hKU : Set.Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Set.Icc (-5 : ℝ) 0 ⊆ F_U := by
    rintro ⟨κ, v⟩ ⟨h1, h2⟩
    exact F_mem_U κ v (abs_le.mpr h1) h2.2
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((F_contDiffOn_iter W hWs 3).continuousOn.mono hKU)
  have hM0 : 0 ≤ M :=
    le_trans (norm_nonneg _) (hM ((0 : ℝ), (0 : ℝ)) ⟨by norm_num, by norm_num⟩)
  refine ⟨5 * M, by positivity, ?_⟩
  intro lam γ hγ hlam
  have hγpos : 0 < |γ| := by linarith
  have hγne : γ ≠ 0 := abs_pos.mp hγpos
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = 2 * Real.pi * lam / γ := ⟨_, rfl⟩
  have hκ : |κ| ≤ 1 / 2 := by
    rw [hκdef, abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ hγpos]
    linarith
  have hlam' : 2 * Real.pi * lam = κ * γ := by
    rw [hκdef]
    field_simp
  have hF0 : ∀ v : ℝ, F_iter W 0 (κ, v) = W (Real.exp v) * Real.exp (v / 2) := fun v => rfl
  have h0 : ∫ v : ℝ, ((W (Real.exp v) * Real.exp (v / 2) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I) =
      ∫ v in (-5 : ℝ)..0, ((F_iter W 0 (κ, v) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    simp only [hF0]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv => ?_)
    have hO : (κ, v) ∈ F_O := by
      by_cases h : v ≤ -5
      · exact F_mem_O_left κ v h
      · refine F_mem_O_right κ v ?_
        by_contra h2
        exact hv ⟨not_le.mp h, (not_le.mp h2).le⟩
    have hz := F_iter_eq_zero W hsupp 0 _ hO
    rw [hF0] at hz
    rw [hz]
    simp
  have hJ : ‖∫ v in (-5 : ℝ)..0, ((F_iter W 3 (κ, v) : ℝ) : ℂ) *
        Complex.exp (((γ * v + 2 * Real.pi * lam * Real.exp v : ℝ) : ℂ) * Complex.I)‖ ≤
      M * |(0 : ℝ) - (-5)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv => ?_)
    rw [Set.uIoc_of_le (by norm_num)] at hv
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hb := hM (κ, v) ⟨abs_le.mp hκ, ⟨hv.1.le, hv.2⟩⟩
    rw [Complex.norm_real]
    exact hb
  have h5 : |(0 : ℝ) - (-5)| = 5 := by norm_num
  rw [h5] at hJ
  rw [h0, F_step W hWs hsupp 0 κ γ lam hκ hγne hlam',
    F_step W hWs hsupp 1 κ γ lam hκ hγne hlam', F_step W hWs hsupp 2 κ γ lam hκ hγne hlam']
  simp only [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  have hγ3 : 0 < |γ| ^ 3 := by positivity
  rw [le_div_iff₀ hγ3]
  have hid : ∀ x : ℝ, 1 / |γ| * (1 / |γ| * (1 / |γ| * x)) * |γ| ^ 3 = x := by
    intro x
    field_simp
  rw [hid]
  linarith

/-! ### Group G: high zeros -/

theorem LC_critical_line_bound (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (β γ : ℝ), 1 ≤ N → 1 ≤ |γ| →
      4 * Real.pi * (N : ℝ) * |β| ≤ |γ| →
      ‖LC W N β ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖ ≤ C * Real.sqrt (N : ℝ) / |γ| ^ 3 := by
  obtain ⟨C, hC, h⟩ := nonstationary_phase_cubic W hW hsupp
  refine ⟨C, hC, ?_⟩
  intro N β γ hN hγ hph
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hlam : 4 * Real.pi * |(N : ℝ) * β| ≤ |γ| := by
    rw [abs_mul, abs_of_pos hNpos]
    linarith
  have hb := h ((N : ℝ) * β) γ hγ hlam
  have hnorm : ‖((N : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖ = Real.sqrt (N : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hNpos, Real.sqrt_eq_rpow]
    congr 1
    simp
  rw [LC_critical_line_eq W (hW 0).continuous hsupp N hN β γ, norm_mul, hnorm]
  calc Real.sqrt (N : ℝ) * ‖∫ v : ℝ, ((W (Real.exp v) * Real.exp (v / 2) : ℝ) : ℂ) *
          Complex.exp (((γ * v + 2 * Real.pi * ((N : ℝ) * β) * Real.exp v : ℝ) : ℂ) *
            Complex.I)‖
      ≤ Real.sqrt (N : ℝ) * (C / |γ| ^ 3) :=
        mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
    _ = C * Real.sqrt (N : ℝ) / |γ| ^ 3 := by ring

/-- In the half plane re z < 1 the signed order of a Dirichlet L-function is its analytic
order. -/
theorem G_dirichletOrder_eq_natOrder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : z.re < 1) :
    GoldbachR581.dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
  have ha : AnalyticAt ℂ χ.LFunction z :=
    GoldbachR581.analyticAt_dirichletL_of_regular_parameter (.inl (by
      intro he
      norm_num [he] at hz))
  have hm := GoldbachR581.meromorphicOrderAt_dirichletL_ne_top χ z
  rw [ha.meromorphicOrderAt_eq] at hm
  have hn : analyticOrderAt χ.LFunction z ≠ ⊤ := by
    intro ht
    simp [ht] at hm
  apply WithTop.coe_injective
  rw [GoldbachR581.dirichletOrder_spec, ha.meromorphicOrderAt_eq,
    ← Nat.cast_analyticOrderNatAt hn]
  simp

theorem zeroHigh_bound (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N Q : ℕ) [NeZero Q] (ψ : DirichletCharacter ℂ Q) (T β : ℝ),
      ψ.IsPrimitive →
      (∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2) →
      1 ≤ N → 2 ≤ T → 4 * Real.pi * (N : ℝ) * |β| ≤ T →
      ‖zeroHigh ψ W N T β‖ ≤
        C * Real.sqrt (N : ℝ) * (Real.log ((Q : ℝ) * T) + 6) / T ^ 2 := by
  classical
  obtain ⟨C, hC, h⟩ := LC_critical_line_bound W hW hsupp
  refine ⟨8 * C, by positivity, ?_⟩
  intro N Q _ ψ T β hψ hRH hN hT hph
  have hA : 0 ≤ C * Real.sqrt (N : ℝ) := mul_nonneg hC (Real.sqrt_nonneg _)
  have hU : ∀ z : ℂ,
      ‖(if T < |z.im| then GoldbachR581.dirichletCriticalZeroTerm ψ (LC W N β) z else 0)‖ ≠ 0 →
      z.re = 1 / 2 ∧ T ≤ |z.im| ∧
      ‖(if T < |z.im| then GoldbachR581.dirichletCriticalZeroTerm ψ (LC W N β) z else 0)‖ ≤
        (C * Real.sqrt (N : ℝ)) *
          ((analyticOrderNatAt ψ.LFunction z : ℝ) / |z.im| ^ 3) := by
    intro z hz
    have hTz : T < |z.im| := by
      by_contra hcon
      exact hz (by rw [ite_eq_right hcon, norm_zero])
    have hstrip : z.re ∈ Set.Ioo (0 : ℝ) 1 := by
      by_contra hcon
      exact hz (by rw [ite_eq_left hTz, GoldbachR581.dirichletCriticalZeroTerm, ite_eq_right hcon, norm_zero])
    have hord : GoldbachR581.dirichletOrder ψ z ≠ 0 := by
      intro h0
      exact hz (by
        rw [ite_eq_left hTz, GoldbachR581.dirichletCriticalZeroTerm, ite_eq_left hstrip, h0, Int.cast_zero,
          zero_mul, norm_zero])
    have hnat := G_dirichletOrder_eq_natOrder ψ hstrip.2
    have hLzero : ψ.LFunction z = 0 := by
      by_contra hne
      have ha : AnalyticAt ℂ ψ.LFunction z :=
        GoldbachR581.analyticAt_dirichletL_of_regular_parameter (.inl (by
          intro he
          have h1 := hstrip.2
          norm_num [he] at h1))
      have horder := (ha.analyticOrderAt_eq_zero).2 hne
      apply hord
      rw [hnat]
      simp [analyticOrderNatAt, horder]
    have hRe := hRH z hstrip.1 hstrip.2 hLzero
    refine ⟨hRe, hTz.le, ?_⟩
    have hzeq : (1 / 2 : ℂ) + (z.im : ℂ) * Complex.I = z := by
      apply Complex.ext
      · simp [hRe]
      · simp
    have hγ1 : 1 ≤ |z.im| := by linarith
    have hb := h N β z.im hN hγ1 (by linarith)
    rw [hzeq] at hb
    rw [ite_eq_left hTz, GoldbachR581.dirichletCriticalZeroTerm, ite_eq_left hstrip, hnat, Int.cast_natCast,
      norm_mul, Complex.norm_natCast]
    calc (analyticOrderNatAt ψ.LFunction z : ℝ) * ‖LC W N β z‖
        ≤ (analyticOrderNatAt ψ.LFunction z : ℝ) * (C * Real.sqrt (N : ℝ) / |z.im| ^ 3) :=
          mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
      _ = (C * Real.sqrt (N : ℝ)) * ((analyticOrderNatAt ψ.LFunction z : ℝ) / |z.im| ^ 3) := by
          ring
  obtain ⟨hUsum, hUbound⟩ := GoldbachZeroCount.primitive_tsum_tail_norm_bound ψ hψ hT hA
    (fun z : ℂ =>
      ‖(if T < |z.im| then GoldbachR581.dirichletCriticalZeroTerm ψ (LC W N β) z else 0)‖)
    (fun _ => norm_nonneg _) hU
  have hnorm : ‖zeroHigh ψ W N T β‖ ≤ ∑' z : ℂ,
      ‖(if T < |z.im| then GoldbachR581.dirichletCriticalZeroTerm ψ (LC W N β) z else 0)‖ :=
    norm_tsum_le_tsum_norm hUsum
  calc ‖zeroHigh ψ W N T β‖
      ≤ (C * Real.sqrt (N : ℝ)) * (8 * (Real.log ((Q : ℝ) * T) + 6) / T ^ 2) :=
        hnorm.trans hUbound
    _ = 8 * C * Real.sqrt (N : ℝ) * (Real.log ((Q : ℝ) * T) + 6) / T ^ 2 := by ring

end GIB.Harmonic
