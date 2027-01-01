import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.LevelSetEnergy

/-!
  Helper lemmas split out from `LevelSetPushforward`:
  - `level_algebra_bound`: pointwise algebraic inequality for JT5 -> relDens
  - `sublevel_isoper_ineq`: sublevel isoperimetric inequality `4 * pi * vol(S_c) <= J(c) * I(c)`
  - `PolyDiskData`: bundle of coarea and pushforward data on a polynomial disc
  - `poly_disk_has_zero_and_crit`: existence of an interior zero and null critical values
  - `poly_disk_pushforward_map`: area-radius inverse homeomorphism `T` and pushforward identity
-/

noncomputable section
namespace GeoSmoothTypeOne

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical ENNReal

open scoped BigOperators Classical ENNReal

/-! ### 1. Pointwise level-set algebraic inequality (JT5 → relDens) -/

lemma level_algebra_bound {t₀ t s I J K q : ℝ}
    (ht₀ : 0 < t₀) (ht : 0 < t) (hs : 0 < s) (hI : 0 < I) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hq : 0 ≤ q) (hiso : 4 * Real.pi * s ≤ J * I)
    (hcirc : 2 * Real.pi * q ≤ Real.sqrt (J * K)) :
    let r := Real.sqrt (s / Real.pi)
    let f := Real.sqrt t / t₀
    let v := Real.pi * r / (t₀ * Real.sqrt t * I)
    Real.pi * t₀ ^ 2 * (r * (max 0 (v - q * f / r)) ^ 2 + 2 * q * f * v) * (I / (2 * Real.pi * r)) ≤
      (J / (4 * t) + t * K) / 2 := by
  intro r f v
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hs Real.pi_pos)
  have hr_sq : r ^ 2 = s / Real.pi := Real.sq_sqrt (div_pos hs Real.pi_pos).le
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  set x : ℝ := Real.sqrt (J / (4 * t))
  set y : ℝ := Real.sqrt (t * K)
  have hx_sq : x ^ 2 = J / (4 * t) := Real.sq_sqrt (div_nonneg hJ (by positivity))
  have hy_sq : y ^ 2 = t * K := Real.sq_sqrt (mul_nonneg ht.le hK)
  have hxy : Real.pi * q ≤ x * y := by
    have hmul : x * y = Real.sqrt (J * K) / 2 := by
      rw [show x = Real.sqrt (J / (4 * t)) from rfl, show y = Real.sqrt (t * K) from rfl,
        ← Real.sqrt_mul (div_nonneg hJ (by positivity))]
      have heq : J / (4 * t) * (t * K) = J * K / 4 := by field_simp [ht.ne']
      rw [heq, Real.sqrt_div (mul_nonneg hJ hK), show Real.sqrt 4 = 2 by norm_num]
    linarith
  set a : ℝ := Real.sqrt (Real.pi * s / (t * I))
  have ha_sq : a ^ 2 = Real.pi * s / (t * I) := Real.sq_sqrt (by positivity)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_le_x : a ≤ x := Real.sqrt_le_sqrt (by
    rw [div_le_div_iff₀ (mul_pos ht hI) (by positivity)]
    nlinarith [hiso, ht])
  set b : ℝ := Real.pi * q
  have hb_nn : 0 ≤ b := mul_nonneg Real.pi_pos.le hq
  have hLHS : 2 * (Real.pi * t₀ ^ 2 * (r * (max 0 (v - q * f / r)) ^ 2 + 2 * q * f * v) * (I / (2 * Real.pi * r))) =
      (max 0 (a - b / a)) ^ 2 + 2 * b := by
    have hterm2 : 2 * (Real.pi * t₀ ^ 2 * (2 * q * f * v) * (I / (2 * Real.pi * r))) = 2 * b := by
      dsimp only [f, v, b]
      field_simp [ht₀.ne', hst, hI.ne', hr_pos.ne', Real.pi_pos.ne']
    have hv_eq : t₀ * Real.sqrt I * v = a := by
      have hsq : (t₀ * Real.sqrt I * v) ^ 2 = a ^ 2 := by
        rw [ha_sq]; dsimp only [v]
        rw [mul_pow, mul_pow, Real.sq_sqrt hI.le, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ht.le, hr_sq]
        field_simp [ht₀.ne', ht.ne', hI.ne', Real.pi_pos.ne']
      have hnn : 0 ≤ t₀ * Real.sqrt I * v := by dsimp only [v]; positivity
      nlinarith [sq_nonneg (t₀ * Real.sqrt I * v - a)]
    have hqf_eq : t₀ * Real.sqrt I * (q * f / r) = b / a := by
      have hprod : (t₀ * Real.sqrt I * (q * f / r)) * a = b := by
        rw [← hv_eq]
        dsimp only [f, v, b]
        field_simp [ht₀.ne', hst, hI.ne', hr_pos.ne', Real.pi_pos.ne']
        rw [Real.sq_sqrt hI.le]; ring
      exact (eq_div_iff ha_pos.ne').mpr hprod
    have hterm1 : 2 * (Real.pi * t₀ ^ 2 * (r * (max 0 (v - q * f / r)) ^ 2) * (I / (2 * Real.pi * r))) =
        (max 0 (a - b / a)) ^ 2 := by
      have h1 : 2 * (Real.pi * t₀ ^ 2 * (r * (max 0 (v - q * f / r)) ^ 2) * (I / (2 * Real.pi * r))) =
          (t₀ * Real.sqrt I * max 0 (v - q * f / r)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hI.le]
        field_simp [hr_pos.ne', Real.pi_pos.ne']
      rw [h1, show t₀ * Real.sqrt I * max 0 (v - q * f / r) =
          max 0 (t₀ * Real.sqrt I * v - t₀ * Real.sqrt I * (q * f / r)) by
        rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, mul_sub]]
      rw [hv_eq, hqf_eq]
    have hsplit : 2 * (Real.pi * t₀ ^ 2 * (r * (max 0 (v - q * f / r)) ^ 2 + 2 * q * f * v) * (I / (2 * Real.pi * r))) =
        2 * (Real.pi * t₀ ^ 2 * (r * (max 0 (v - q * f / r)) ^ 2) * (I / (2 * Real.pi * r))) +
        2 * (Real.pi * t₀ ^ 2 * (2 * q * f * v) * (I / (2 * Real.pi * r))) := by ring
    rw [hsplit, hterm1, hterm2]
  have hRHS : (max 0 (a - b / a)) ^ 2 + 2 * b ≤ x ^ 2 + y ^ 2 := by
    by_cases hle : a - b / a ≤ 0
    · rw [max_eq_left hle, zero_pow (by decide : 2 ≠ 0), zero_add]
      have h2xy : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
      exact (mul_le_mul_of_nonneg_left hxy (by norm_num)).trans h2xy
    · push Not at hle
      rw [max_eq_right hle.le]
      have hx_pos : 0 < x := lt_of_lt_of_le ha_pos ha_le_x
      have hy_ge : b / x ≤ y := (div_le_iff₀ hx_pos).mpr (by linarith [hxy])
      have hb_le_a2 : b ≤ a ^ 2 := by
        have hlt : b / a < a := sub_pos.mp hle
        have hmul := (div_lt_iff₀ ha_pos).mp hlt
        exact (by rw [sq]; exact hmul.le)
      have hxa : a ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ ha_pos.le ha_le_x 2
      have hprod_ge : b ^ 2 ≤ x ^ 2 * a ^ 2 := calc
        b ^ 2 ≤ (a ^ 2) ^ 2 := pow_le_pow_left₀ hb_nn hb_le_a2 2
        _ = a ^ 2 * a ^ 2 := sq (a ^ 2)
        _ ≤ x ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_right hxa (sq_nonneg a)
      have hmono : a ^ 2 + b ^ 2 / a ^ 2 ≤ x ^ 2 + b ^ 2 / x ^ 2 := by
        have hdiff : (x ^ 2 + b ^ 2 / x ^ 2) - (a ^ 2 + b ^ 2 / a ^ 2) =
            (x ^ 2 - a ^ 2) * (x ^ 2 * a ^ 2 - b ^ 2) / (x ^ 2 * a ^ 2) := by
          field_simp [hx_pos.ne', ha_pos.ne']; ring
        have hnn : 0 ≤ (x ^ 2 - a ^ 2) * (x ^ 2 * a ^ 2 - b ^ 2) / (x ^ 2 * a ^ 2) :=
          div_nonneg (mul_nonneg (sub_nonneg.mpr hxa) (sub_nonneg.mpr hprod_ge)) (by positivity)
        linarith [hdiff, hnn]
      have hy_sq_ge : b ^ 2 / x ^ 2 ≤ y ^ 2 := by
        have h1 : 0 ≤ b / x := div_nonneg hb_nn hx_pos.le
        rw [← div_pow]; exact pow_le_pow_left₀ h1 hy_ge 2
      have hexp : (a - b / a) ^ 2 + 2 * b = a ^ 2 + b ^ 2 / a ^ 2 := by
        field_simp [ha_pos.ne']; ring
      linarith [hexp, hmono, hy_sq_ge]
  linarith [hLHS, hRHS, hx_sq, hy_sq]

/-! ### 2. Sublevel isoperimetric inequality `4π * vol(S_c) ≤ J(c) * I(c)` -/

lemma sublevel_isoper_ineq {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) {R c : ℝ}
    (hbd : ∀ p ∈ closedBall2 R, p.1 ^ 2 + p.2 ^ 2 = R ^ 2 → c < g p)
    (hreg : ∀ p ∈ levelSet2 g R c, fderiv ℝ g p ≠ 0)
    {m : ℕ} {L : Fin m → ℝ} {γ : Fin m → ℝ → ℝ × ℝ}
    (hL : ∀ k, 0 < L k) (hγ_cd : ∀ k, ContDiff ℝ 2 (γ k))
    (hγ_per : ∀ k s, γ k (s + L k) = γ k s)
    (hγ_mem : ∀ k s, γ k s ∈ levelSet2 g R c)
    (hγ_der : ∀ k s, HasDerivAt (γ k) (tangG g (γ k s)) s)
    (hγ_inj : ∀ k s₁ s₂, s₁ ∈ Ico 0 (L k) → s₂ ∈ Ico 0 (L k) → γ k s₁ = γ k s₂ → s₁ = s₂)
    (hγ_disj : ∀ k₁ k₂ s₁ s₂, γ k₁ s₁ = γ k₂ s₂ → k₁ = k₂)
    (hγ_cov : (⋃ k : Fin m, γ k '' Ico 0 (L k)) = levelSet2 g R c) :
    4 * Real.pi * (volume (sublevel2 g R c)).toReal ≤
      (∑ k : Fin m, ∫ s in Ico (0 : ℝ) (L k), normGradG g (γ k s)) *
      (∑ k : Fin m, ∫ s in Ico (0 : ℝ) (L k), (normGradG g (γ k s))⁻¹) := by
  -- Step 1: Green's theorem with `F(x, y) = (-y/2, x/2)` gives `vol(S_c) = ∑ (1/2) ∫ Im(conj γ * γ')`
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (-p.2 / 2, p.1 / 2)
  have hF_cd : ContDiff ℝ 1 F := ((contDiff_snd.neg).div_const 2).prodMk (contDiff_fst.div_const 2)
  have hgreen := green_sublevel hg hbd hreg hL hγ_cd hγ_per hγ_mem hγ_der hγ_inj hγ_disj hγ_cov hF_cd
  have hcurl : ∀ p : ℝ × ℝ, gradGx (fun q => (F q).2) p - gradGy (fun q => (F q).1) p = 1 := fun p => by
    have h1 : gradGx (fun q : ℝ × ℝ => q.1 / 2) p = 1 / 2 := by
      unfold gradGx
      have hd : HasFDerivAt (fun q : ℝ × ℝ => (2 : ℝ)⁻¹ * q.1) ((2 : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul (2 : ℝ)⁻¹
      rw [show (fun q : ℝ × ℝ => q.1 / 2) = fun q => (2 : ℝ)⁻¹ * q.1 from funext fun q => by ring, hd.fderiv]; simp
    have h2 : gradGy (fun q : ℝ × ℝ => -q.2 / 2) p = -(1 / 2) := by
      unfold gradGy
      have hd : HasFDerivAt (fun q : ℝ × ℝ => (-(2 : ℝ)⁻¹) * q.2) ((-(2 : ℝ)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul (-(2 : ℝ)⁻¹)
      rw [show (fun q : ℝ × ℝ => -q.2 / 2) = fun q => (-(2 : ℝ)⁻¹) * q.2 from funext fun q => by ring, hd.fderiv]; simp
    change gradGx (fun q : ℝ × ℝ => q.1 / 2) p - gradGy (fun q : ℝ × ℝ => -q.2 / 2) p = 1
    rw [h1, h2]; ring
  have harea_eq : (volume (sublevel2 g R c)).toReal =
      ∑ k : Fin m, (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..L k,
        (starRingEnd ℂ (⟨(γ k s).1, (γ k s).2⟩ : ℂ) * ⟨(tangG g (γ k s)).1, (tangG g (γ k s)).2⟩).im := by
    have hlhs : ∫ p in sublevel2 g R c, (gradGx (fun q => (F q).2) p - gradGy (fun q => (F q).1) p) =
        (volume (sublevel2 g R c)).toReal := by
      simp_rw [hcurl]; rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    rw [← hlhs, hgreen]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [F, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  -- Step 2: `4π * vol(S_c) ≤ ∑ L_k^2 ≤ (∑ L_k)^2` via `signed_area_le_sq_length`
  have harea_le : 4 * Real.pi * (volume (sublevel2 g R c)).toReal ≤ (∑ k : Fin m, L k) ^ 2 := by
    rw [harea_eq, Finset.mul_sum]
    have hsum_sq : ∑ k : Fin m, 4 * Real.pi * ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..L k,
        (starRingEnd ℂ (⟨(γ k s).1, (γ k s).2⟩ : ℂ) * ⟨(tangG g (γ k s)).1, (tangG g (γ k s)).2⟩).im) ≤
        ∑ k : Fin m, L k ^ 2 := Finset.sum_le_sum fun k _ => by
      let γc : ℝ → ℂ := fun s => ⟨(γ k s).1, (γ k s).2⟩
      have hγc_cd : ContDiff ℝ 1 γc :=
        (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.comp ((hγ_cd k).of_le (by norm_num))
      have hγc_per : ∀ s, γc (s + L k) = γc s := fun s => by dsimp only [γc]; rw [hγ_per k s]
      have hγc_der : ∀ s, deriv γc s = ⟨(tangG g (γ k s)).1, (tangG g (γ k s)).2⟩ := fun s => by
        have h1 : HasDerivAt γc (Complex.equivRealProdCLM.symm (tangG g (γ k s))) s :=
          (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt s (hγ_der k s)
        exact h1.deriv
      have hnorm1 : ∀ s, ‖deriv γc s‖ ^ 2 = 1 := fun s => by
        rw [hγc_der s, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hng := normGradG_pos_of_fderiv_ne_zero (hreg (γ k s) (hγ_mem k s))
        change (tangG g (γ k s)).1 * (tangG g (γ k s)).1 + (tangG g (γ k s)).2 * (tangG g (γ k s)).2 = 1
        rw [← sq, ← sq]; exact tangG_euclid_norm hng
      have hiso_k := signed_area_le_sq_length (hL k) hγc_cd hγc_per
      simp_rw [hnorm1] at hiso_k
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, ← sq] at hiso_k
      simp_rw [hγc_der] at hiso_k
      have hle_abs := mul_le_mul_of_nonneg_left (le_abs_self ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..L k,
        (starRingEnd ℂ (γc s) * ⟨(tangG g (γ k s)).1, (tangG g (γ k s)).2⟩).im))
        (by positivity : 0 ≤ 4 * Real.pi)
      exact hle_abs.trans hiso_k
    have hsq_sum : ∑ k : Fin m, L k ^ 2 ≤ (∑ k : Fin m, L k) ^ 2 := by
      have hnn : ∀ k ∈ (Finset.univ : Finset (Fin m)), 0 ≤ L k := fun k _ => (hL k).le
      exact Finset.sum_sq_le_sq_sum_of_nonneg hnn
    exact hsum_sq.trans hsq_sum
  -- Step 3: Cauchy-Schwarz `(∑ L_k)^2 ≤ J * I`
  have hL_cs : (∑ k : Fin m, L k) ^ 2 ≤
      (∑ k : Fin m, ∫ s in Ico (0 : ℝ) (L k), normGradG g (γ k s)) *
      (∑ k : Fin m, ∫ s in Ico (0 : ℝ) (L k), (normGradG g (γ k s))⁻¹) := by
    have hJ_nn : ∀ k : Fin m, 0 ≤ ∫ s in Ico (0 : ℝ) (L k), normGradG g (γ k s) := fun k =>
      setIntegral_nonneg measurableSet_Ico fun s _ => Real.sqrt_nonneg _
    have hI_nn : ∀ k : Fin m, 0 ≤ ∫ s in Ico (0 : ℝ) (L k), (normGradG g (γ k s))⁻¹ := fun k =>
      setIntegral_nonneg measurableSet_Ico fun s _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hL_k_cs : ∀ k : Fin m, L k ≤
        Real.sqrt (∫ s in Ico (0 : ℝ) (L k), normGradG g (γ k s)) *
        Real.sqrt (∫ s in Ico (0 : ℝ) (L k), (normGradG g (γ k s))⁻¹) := fun k => by
      have hcont : Continuous (fun s => normGradG g (γ k s)) :=
        (((contDiff_gradGx hg).continuous.comp (hγ_cd k).continuous).pow 2 |>.add
         (((contDiff_gradGy hg).continuous.comp (hγ_cd k).continuous).pow 2)).sqrt
      have hpos : ∀ s, 0 < normGradG g (γ k s) := fun s =>
        normGradG_pos_of_fderiv_ne_zero (hreg (γ k s) (hγ_mem k s))
      have hJ_int : IntegrableOn (fun s => normGradG g (γ k s)) (Ico 0 (L k)) :=
        hcont.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
      have hI_int : IntegrableOn (fun s => (normGradG g (γ k s))⁻¹) (Ico 0 (L k)) :=
        (hcont.inv₀ fun s => (hpos s).ne').continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
      have hsq : ∀ (α : ℝ), 0 < α →
          2 * L k ≤ α * (∫ s in Ico (0 : ℝ) (L k), normGradG g (γ k s)) +
            α⁻¹ * (∫ s in Ico (0 : ℝ) (L k), (normGradG g (γ k s))⁻¹) := fun α hα => by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hJ_int.const_mul α) (hI_int.const_mul α⁻¹)]
        have hl : 2 * L k = ∫ _ in Ico (0 : ℝ) (L k), (2 : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ico, sub_zero,
            ENNReal.toReal_ofReal (hL k).le]; ring
        rw [hl]
        refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
          ((hJ_int.const_mul α).add (hI_int.const_mul α⁻¹)) measurableSet_Ico fun s _ => ?_
        have hsp := hpos s
        have h1 : 0 ≤ α * normGradG g (γ k s) := by positivity
        have h2 : 0 ≤ α⁻¹ * (normGradG g (γ k s))⁻¹ := by positivity
        have hprod : (α * normGradG g (γ k s)) * (α⁻¹ * (normGradG g (γ k s))⁻¹) = 1 := by
          field_simp [hα.ne', hsp.ne']
        nlinarith [sq_nonneg (Real.sqrt (α * normGradG g (γ k s)) - Real.sqrt (α⁻¹ * (normGradG g (γ k s))⁻¹)),
          Real.sq_sqrt h1, Real.sq_sqrt h2,
          show Real.sqrt (α * normGradG g (γ k s)) * Real.sqrt (α⁻¹ * (normGradG g (γ k s))⁻¹) = 1 by
            rw [← Real.sqrt_mul h1, hprod, Real.sqrt_one]]
      have hJk_pos : 0 < ∫ s in Ico (0 : ℝ) (L k), normGradG g (γ k s) :=
        setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_Ico fun s _ => (hpos s).le) hJ_int |>.mpr
          (by rw [show Function.support (fun s => normGradG g (γ k s)) ∩ Ico 0 (L k) = Ico 0 (L k) by
                ext s; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]; intro _; exact (hpos s).ne',
              Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_pos.mpr (hL k))
      have hIk_pos : 0 < ∫ s in Ico (0 : ℝ) (L k), (normGradG g (γ k s))⁻¹ :=
        setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_Ico fun s _ => inv_nonneg.mpr (hpos s).le) hI_int |>.mpr
          (by rw [show Function.support (fun s => (normGradG g (γ k s))⁻¹) ∩ Ico 0 (L k) = Ico 0 (L k) by
                ext s; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]; intro _; exact inv_ne_zero (hpos s).ne',
              Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_pos.mpr (hL k))
      let α : ℝ := Real.sqrt (∫ s in Ico (0 : ℝ) (L k), (normGradG g (γ k s))⁻¹) /
        Real.sqrt (∫ s in Ico (0 : ℝ) (L k), normGradG g (γ k s))
      have hα_pos : 0 < α := div_pos (Real.sqrt_pos.mpr hIk_pos) (Real.sqrt_pos.mpr hJk_pos)
      have h := hsq α hα_pos
      have heq : α * (∫ s in Ico (0 : ℝ) (L k), normGradG g (γ k s)) +
          α⁻¹ * (∫ s in Ico (0 : ℝ) (L k), (normGradG g (γ k s))⁻¹) =
          2 * (Real.sqrt (∫ s in Ico (0 : ℝ) (L k), normGradG g (γ k s)) *
            Real.sqrt (∫ s in Ico (0 : ℝ) (L k), (normGradG g (γ k s))⁻¹)) := by
        dsimp only [α]
        have hsJ := (Real.sqrt_pos.mpr hJk_pos).ne'
        have hsI := (Real.sqrt_pos.mpr hIk_pos).ne'
        have hsqJ := Real.sq_sqrt hJk_pos.le
        have hsqI := Real.sq_sqrt hIk_pos.le
        field_simp [hsJ, hsI]
        simp_rw [← one_div] at hsqI hsqJ
        rw [hsqI, hsqJ]; ring
      linarith
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hL_k_cs k
    have hcs_fin := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun k => Real.sqrt (∫ s in Ico (0 : ℝ) (L k), normGradG g (γ k s)))
      (fun k => Real.sqrt (∫ s in Ico (0 : ℝ) (L k), (normGradG g (γ k s))⁻¹))
    simp_rw [Real.sq_sqrt (hJ_nn _), Real.sq_sqrt (hI_nn _)] at hcs_fin
    have hsum_nn : 0 ≤ ∑ k : Fin m, L k := Finset.sum_nonneg fun k _ => (hL k).le
    have hsq1 : (∑ k : Fin m, L k) ^ 2 ≤
        (∑ k : Fin m, Real.sqrt (∫ s in Ico (0 : ℝ) (L k), normGradG g (γ k s)) *
          Real.sqrt (∫ s in Ico (0 : ℝ) (L k), (normGradG g (γ k s))⁻¹)) ^ 2 :=
      pow_le_pow_left₀ hsum_nn hsum 2
    exact hsq1.trans hcs_fin
  exact harea_le.trans hL_cs

/-! ### 3. Core polynomial disk bound (JT6): `t₀^2 * radInf ell n ≤ en_local ell (P, A)` -/


structure PolyDiskData (ell : ℝ) (n : ℤ) (t₀ : ℝ) (enDisk : ℝ) where
  Ureg : Set ℝ
  hUreg_open : IsOpen Ureg
  hUreg_sub : Ureg ⊆ Ioo 0 (t₀ ^ 2)
  hUreg_null : volume (Ioo 0 (t₀ ^ 2) \ Ureg) = 0
  sArea : ℝ → ℝ
  flux : ℝ → ℝ
  R₀ : ℝ
  hR₀_pos : 0 < R₀
  T : ℝ → ℝ
  hT_cont : Continuous T
  hT_mem : ∀ x ∈ Icc 0 R₀, T x ∈ Icc 0 (t₀ ^ 2)
  hT_strict : StrictMonoOn T (Icc 0 R₀)
  hT_0 : T 0 = 0
  hT_top : T R₀ = t₀ ^ 2
  hS_T : ∀ x ∈ Icc 0 R₀, sArea (T x) = Real.pi * x ^ 2
  hs0 : sArea 0 = 0
  hS_strict : StrictMonoOn sArea (Icc 0 (t₀ ^ 2))
  I_fn : ℝ → ℝ
  J_fn : ℝ → ℝ
  Jdiv_fn : ℝ → ℝ
  tK_fn : ℝ → ℝ
  B2_fn : ℝ → ℝ
  Bp_fn : ℝ → ℝ
  Bn_fn : ℝ → ℝ
  MB' : ℝ
  hMB'_nn : 0 ≤ MB'
  hIm : Measurable I_fn
  hJm : Measurable J_fn
  hJdm : Measurable Jdiv_fn
  hKm : Measurable tK_fn
  hB2m : Measurable B2_fn
  hBpm : Measurable Bp_fn
  hBnm : Measurable Bn_fn
  hInn : ∀ t, 0 ≤ I_fn t
  hJnn : ∀ t, 0 ≤ J_fn t
  hJdnn : ∀ t, 0 ≤ Jdiv_fn t
  hKnn : ∀ t, 0 ≤ tK_fn t
  hB2nn : ∀ t, 0 ≤ B2_fn t
  hBpnn : ∀ t, 0 ≤ Bp_fn t
  hBnnn : ∀ t, 0 ≤ Bn_fn t
  hIout : ∀ t, t ∉ Ureg → I_fn t = 0
  hIint : Integrable I_fn
  hJdint : Integrable Jdiv_fn
  hKint : Integrable tK_fn
  hB2int : Integrable B2_fn
  hBpint : Integrable Bp_fn
  hBnint : Integrable Bn_fn
  hS_int_I : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ t₀ ^ 2 → sArea b - sArea a = ∫ t in Ioo a b ∩ Ureg, I_fn t
  hflux_0 : flux 0 = 0
  hflux_diff : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ t₀ ^ 2 →
    flux b - flux a = (1 / (2 * Real.pi)) * ∫ t in Ioo a b ∩ Ureg, (Bp_fn t - Bn_fn t)
  hflux_bd : ∀ t ∈ Icc 0 (t₀ ^ 2), |flux t| ≤ MB' / (2 * Real.pi) * sArea t
  hpush_lint : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ R₀ → ∀ {Φ : ℝ → ℝ≥0∞}, Measurable Φ →
    ∫⁻ x in Ioo a b, Φ (T x) * ENNReal.ofReal (2 * Real.pi * x) =
    ∫⁻ t in Ioo (T a) (T b), Φ t * ENNReal.ofReal (I_fn t)
  hlevel_ae : ∀ᵐ t ∂(volume.restrict Ureg),
    0 < I_fn t ∧
    4 * Real.pi * sArea t ≤ J_fn t * I_fn t ∧
    Jdiv_fn t = J_fn t / (4 * t) ∧
    (Bp_fn t - Bn_fn t) ^ 2 ≤ B2_fn t * I_fn t ∧
    (2 * Real.pi * |((n : ℝ) - flux t)|) ^ 2 ≤ J_fn t * tK_fn t / t
  hE_tot_bd : (∫ t in Ureg, Jdiv_fn t) + (∫ t in Ureg, tK_fn t) + (∫ t in Ureg, B2_fn t) +
    (∫ t in Ureg, ell * (1 - t) ^ 2 / 4 * I_fn t) ≤ 2 * enDisk


lemma poly_disk_has_zero_and_crit {n : ℤ} (hn : 0 < n) {pRe pIm : Polynomial (Polynomial ℝ)}
    {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbd : ∀ p ∈ closedBall2 R, p.1 ^ 2 + p.2 ^ 2 = R ^ 2 →
      t₀ ^ 2 < poly2Eval pRe p ^ 2 + poly2Eval pIm p ^ 2)
    (hwind :
      let P : ℂ → ℂ := fun z => ⟨poly2Eval pRe (z.re, z.im), poly2Eval pIm (z.re, z.im)⟩
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (starRingEnd ℂ (P ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) /
            (‖P ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ : ℂ)) *
          deriv (fun t : ℝ => P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
            (‖P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ : ℂ)) θ).im =
        2 * Real.pi * (n : ℝ)) :
    let u := poly2Eval pRe
    let v := poly2Eval pIm
    let g : ℝ × ℝ → ℝ := fun q => u q ^ 2 + v q ^ 2
    let CritVal : Set ℝ := g '' {p ∈ closedBall2 R | fderiv ℝ g p = 0}
    let Ureg : Set ℝ := Ioo 0 (t₀ ^ 2) \ CritVal
    (∃ pStar ∈ ball2 R, g pStar = 0) ∧
    volume {p : ℝ × ℝ | fderiv ℝ g p = 0} = 0 ∧
    IsClosed CritVal ∧
    volume CritVal = 0 ∧
    volume (ball2 R ∩ g ⁻¹' (Icc 0 (t₀ ^ 2) \ Ureg)) = 0 := by
  intro u v g CritVal Ureg
  let P : ℂ → ℂ := fun z => ⟨poly2Eval pRe (z.re, z.im), poly2Eval pIm (z.re, z.im)⟩
  let gPoly : Polynomial (Polynomial ℝ) := pRe ^ 2 + pIm ^ 2
  have hg_poly : ∀ q, poly2Eval gPoly q = g q := fun q => by
    simp [gPoly, g, u, v, poly2Eval, sq]
  have hg_cd3 : ContDiff ℝ 3 g :=
    (((contDiff_poly2Eval pRe).pow 2).add ((contDiff_poly2Eval pIm).pow 2)).of_le (by norm_num)
  have hg_cd2 : ContDiff ℝ 2 g := hg_cd3.of_le (by norm_num)
  -- Step 1: `P` has a zero `p* ∈ ball2 R` (otherwise `ω_P` is closed `C^1` on `B_R`, giving `2π n = 0`)
  have hzero : ∃ pStar ∈ ball2 R, g pStar = 0 := by
    by_contra hno; push Not at hno
    have hg_pos_cl : ∀ p ∈ closedBall2 R, 0 < g p := fun p hp => by
      rcases lt_or_eq_of_le (show p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 from hp) with hlt | heq
      · exact lt_of_le_of_ne (by dsimp [g]; positivity) (Ne.symm (hno p hlt))
      · exact lt_trans (sq_pos_of_pos ht₀) (hbd p hp heq)
    let ω1 : ℝ × ℝ → ℝ := fun q => (u q * gradGx v q - v q * gradGx u q) / g q
    let ω2 : ℝ × ℝ → ℝ := fun q => (u q * gradGy v q - v q * gradGy u q) / g q
    have hδ_pos : 0 < sInf (g '' closedBall2 R) := by
      have hK := isCompact_closedBall2 R
      have hne : (closedBall2 R).Nonempty := ⟨(0, 0), by simp [closedBall2]; positivity⟩
      obtain ⟨q₀, hq₀, hmin⟩ := hK.exists_isMinOn hne hg_cd2.continuous.continuousOn
      have hgt : 0 < g q₀ := hg_pos_cl q₀ hq₀
      exact lt_of_lt_of_le hgt (le_csInf (hne.image g) fun _ ⟨q, hq, he⟩ => he ▸ hmin hq)
    let δ : ℝ := sInf (g '' closedBall2 R)
    have hδp : 0 < δ := hδ_pos
    have hδ_lt : δ / 4 < δ / 2 := by linarith only [hδp]
    let ψ : ℝ → ℝ := smoothStep (δ / 4) (δ / 2)
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := smoothStep_contDiff hδ_lt
    have hψ0 : ∀ x ≤ δ / 4, ψ x = 0 := fun x hx => smoothStep_of_le hδ_lt hx
    have hψ1 : ∀ x, δ / 2 ≤ x → ψ x = 1 := fun x hx => smoothStep_of_ge hδ_lt hx
    let F1c : ℂ → ℝ := fun z => if g (z.re, z.im) < δ / 8 then 0 else ψ (g (z.re, z.im)) * ω1 (z.re, z.im)
    let F2c : ℂ → ℝ := fun z => if g (z.re, z.im) < δ / 8 then 0 else ψ (g (z.re, z.im)) * ω2 (z.re, z.im)
    have hω_cd : ∀ q : ℝ × ℝ, 0 < g q → ContDiffAt ℝ 2 (fun r => (ω1 r, ω2 r)) q := fun q hq => by
      have hu : ContDiffAt ℝ 2 u q := ((contDiff_poly2Eval pRe).of_le (by norm_num)).contDiffAt
      have hv : ContDiffAt ℝ 2 v q := ((contDiff_poly2Eval pIm).of_le (by norm_num)).contDiffAt
      have hg1 : ContDiffAt ℝ 2 g q := (hu.pow 2).add (hv.pow 2)
      have hux : ContDiffAt ℝ 2 (gradGx u) q := by
        have : gradGx u = poly2Eval (poly2DerivX pRe) := funext (gradGx_poly2Eval pRe)
        rw [this]; exact ((contDiff_poly2Eval _).of_le (by norm_num)).contDiffAt
      have huy : ContDiffAt ℝ 2 (gradGy u) q := by
        have : gradGy u = poly2Eval pRe.derivative := funext (gradGy_poly2Eval pRe)
        rw [this]; exact ((contDiff_poly2Eval _).of_le (by norm_num)).contDiffAt
      have hvx : ContDiffAt ℝ 2 (gradGx v) q := by
        have : gradGx v = poly2Eval (poly2DerivX pIm) := funext (gradGx_poly2Eval pIm)
        rw [this]; exact ((contDiff_poly2Eval _).of_le (by norm_num)).contDiffAt
      have hvy : ContDiffAt ℝ 2 (gradGy v) q := by
        have : gradGy v = poly2Eval pIm.derivative := funext (gradGy_poly2Eval pIm)
        rw [this]; exact ((contDiff_poly2Eval _).of_le (by norm_num)).contDiffAt
      exact (((hu.mul hvx).sub (hv.mul hux)).div hg1 hq.ne').prodMk
            (((hu.mul hvy).sub (hv.mul huy)).div hg1 hq.ne')
    have hF_cd : ContDiff ℝ 2 (fun z : ℂ => (F1c z, F2c z)) := contDiff_iff_contDiffAt.mpr fun z => by
      by_cases hlt : g (z.re, z.im) < δ / 4
      · exact contDiffAt_const.congr_of_eventuallyEq (by
          filter_upwards [(isOpen_lt (hg_cd2.continuous.comp (Complex.continuous_re.prodMk Complex.continuous_im)) continuous_const).mem_nhds hlt] with w hw
          dsimp only [F1c, F2c]
          split_ifs with h1
          · rfl
          · rw [hψ0 (g (w.re, w.im)) (le_of_lt hw)]; simp only [zero_mul])
      · push Not at hlt
        have hp : 0 < g (z.re, z.im) := by linarith only [hδp, hlt]
        have hpr : ContDiffAt ℝ 2 (fun w : ℂ => (w.re, w.im)) z := (Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff).contDiffAt
        exact (((hψ_cd.of_le (by norm_num)).contDiffAt.comp z (hg_cd2.contDiffAt.comp z hpr)).smul
          ((hω_cd (z.re, z.im) hp).comp z hpr)).congr_of_eventuallyEq (by
            filter_upwards [(isOpen_lt continuous_const (hg_cd2.continuous.comp (Complex.continuous_re.prodMk Complex.continuous_im))).mem_nhds (by linarith only [hδp, hlt] : δ / 8 < g (z.re, z.im))] with w hw
            have hnot : ¬g (w.re, w.im) < δ / 8 := not_lt.mpr (le_of_lt hw)
            change (if g (w.re, w.im) < δ / 8 then (0 : ℝ) else ψ (g (w.re, w.im)) * ω1 (w.re, w.im),
                    if g (w.re, w.im) < δ / 8 then (0 : ℝ) else ψ (g (w.re, w.im)) * ω2 (w.re, w.im)) =
                   (ψ (g (w.re, w.im)) * ω1 (w.re, w.im), ψ (g (w.re, w.im)) * ω2 (w.re, w.im))
            rw [ite_eq_right hnot, ite_eq_right hnot])
    have hgd := green_disc hR (contDiff_fst.comp hF_cd) (contDiff_snd.comp hF_cd)
    have hge_cl : ∀ q ∈ closedBall2 R, δ ≤ g q := fun q hq =>
      csInf_le (isCompact_closedBall2 R |>.image hg_cd2.continuous |>.bddBelow) ⟨q, hq, rfl⟩
    have hlhs0 : ∫ z in Metric.ball (0 : ℂ) R, (dx F2c z - dy F1c z) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun z hz => by
        have hz_lt : z.re ^ 2 + z.im ^ 2 < R ^ 2 := by
          rw [Metric.mem_ball, dist_zero_right] at hz
          have h1 : ‖z‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg z]
          rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at h1
        have hg_gt : δ / 2 < g (z.re, z.im) := lt_of_lt_of_le (by linarith only [hδp]) (hge_cl (z.re, z.im) hz_lt.le)
        have hgz_pos : 0 < g (z.re, z.im) := by linarith only [hδp, hg_gt]
        have hF1_eq : F1c =ᶠ[nhds z] fun w => ω1 (w.re, w.im) := by
          filter_upwards [(isOpen_lt continuous_const (hg_cd2.continuous.comp (Complex.continuous_re.prodMk Complex.continuous_im))).mem_nhds hg_gt] with w hw
          have hnot : ¬g (w.re, w.im) < δ / 8 := not_lt.mpr (by linarith only [hδp, show δ / 2 < g (w.re, w.im) from hw])
          change (if g (w.re, w.im) < δ / 8 then (0 : ℝ) else ψ (g (w.re, w.im)) * ω1 (w.re, w.im)) = ω1 (w.re, w.im)
          rw [ite_eq_right hnot, hψ1 (g (w.re, w.im)) (le_of_lt hw), one_mul]
        have hF2_eq : F2c =ᶠ[nhds z] fun w => ω2 (w.re, w.im) := by
          filter_upwards [(isOpen_lt continuous_const (hg_cd2.continuous.comp (Complex.continuous_re.prodMk Complex.continuous_im))).mem_nhds hg_gt] with w hw
          have hnot : ¬g (w.re, w.im) < δ / 8 := not_lt.mpr (by linarith only [hδp, show δ / 2 < g (w.re, w.im) from hw])
          change (if g (w.re, w.im) < δ / 8 then (0 : ℝ) else ψ (g (w.re, w.im)) * ω2 (w.re, w.im)) = ω2 (w.re, w.im)
          rw [ite_eq_right hnot, hψ1 (g (w.re, w.im)) (le_of_lt hw), one_mul]
        have h1 : dx F2c z = gradGx ω2 (z.re, z.im) := by
          have hc : HasDerivAt (fun t : ℝ => (z.re + t, z.im)) (1, 0) 0 :=
            ((hasDerivAt_id' (0 : ℝ)).const_add z.re).prodMk (hasDerivAt_const (0 : ℝ) z.im)
          have hfp : HasFDerivAt (fun r => (ω1 r, ω2 r).2) (fderiv ℝ (fun r => (ω1 r, ω2 r).2) (z.re, z.im)) (z.re + (0 : ℝ), z.im) := by
            rw [add_zero]; exact (((hω_cd (z.re, z.im) hgz_pos).snd).differentiableAt (by norm_num)).hasFDerivAt
          have hd1 := hfp.comp_hasDerivAt (0 : ℝ) hc
          have hF2_t : ∀ᶠ t : ℝ in nhds (0 : ℝ), F2c (z + (t : ℂ)) = ω2 (z.re + t, z.im) := by
            have hc' : Continuous (fun t : ℝ => z + (t : ℂ)) := continuous_const.add Complex.continuous_ofReal
            have hev := (hc'.tendsto (0 : ℝ)).eventually (by rw [Complex.ofReal_zero, add_zero]; exact hF2_eq)
            exact hev.mono fun t ht => by
              change F2c (z + (t : ℂ)) = ω2 ((z + (t : ℂ)).re, (z + (t : ℂ)).im) at ht
              simpa only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero] using ht
          have hd2 : HasDerivAt (fun t : ℝ => F2c (z + (t : ℂ))) (gradGx ω2 (z.re, z.im)) 0 :=
            (hd1.congr_deriv rfl).congr_of_eventuallyEq hF2_t
          exact hd2.deriv
        have h2 : dy F1c z = gradGy ω1 (z.re, z.im) := by
          have hc : HasDerivAt (fun t : ℝ => (z.re, z.im + t)) (0, 1) 0 :=
            (hasDerivAt_const (0 : ℝ) z.re).prodMk ((hasDerivAt_id' (0 : ℝ)).const_add z.im)
          have hfp : HasFDerivAt (fun r => (ω1 r, ω2 r).1) (fderiv ℝ (fun r => (ω1 r, ω2 r).1) (z.re, z.im)) (z.re, z.im + (0 : ℝ)) := by
            rw [add_zero]; exact (((hω_cd (z.re, z.im) hgz_pos).fst).differentiableAt (by norm_num)).hasFDerivAt
          have hd1 := hfp.comp_hasDerivAt (0 : ℝ) hc
          have hF1_t : ∀ᶠ t : ℝ in nhds (0 : ℝ), F1c (z + Complex.I * (t : ℂ)) = ω1 (z.re, z.im + t) := by
            have hc' : Continuous (fun t : ℝ => z + Complex.I * (t : ℂ)) :=
              continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
            have hev := (hc'.tendsto (0 : ℝ)).eventually (by rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hF1_eq)
            exact hev.mono fun t ht => by
              change F1c (z + Complex.I * (t : ℂ)) = ω1 ((z + Complex.I * (t : ℂ)).re, (z + Complex.I * (t : ℂ)).im) at ht
              simpa only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
                Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_add, Complex.add_im, Complex.mul_im, one_mul] using ht
          have hd2 : HasDerivAt (fun t : ℝ => F1c (z + Complex.I * (t : ℂ))) (gradGy ω1 (z.re, z.im)) 0 :=
            (hd1.congr_deriv rfl).congr_of_eventuallyEq hF1_t
          exact hd2.deriv
        rw [h1, h2]; exact poly2_curl_omega_zero pRe pIm hgz_pos
    have hrhs_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        R * (-Real.sin θ * F1c ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
              Real.cos θ * F2c ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) = 2 * Real.pi * (n : ℝ) := by
      rw [← hwind]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      let z : ℂ := (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      have hre_all : ∀ t : ℝ, ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))).re = R * Real.cos t := fun t => by
        rw [mul_comm Complex.I (t : ℂ), Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
      have him_all : ∀ t : ℝ, ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))).im = R * Real.sin t := fun t => by
        rw [mul_comm Complex.I (t : ℂ), Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
      have hzr : z.re = R * Real.cos θ := hre_all θ
      have hzi : z.im = R * Real.sin θ := him_all θ
      have hbd_z : z.re ^ 2 + z.im ^ 2 = R ^ 2 := by rw [hzr, hzi]; nlinarith [Real.cos_sq_add_sin_sq θ]
      have hgz : δ / 2 < g (z.re, z.im) := lt_of_lt_of_le (by linarith only [hδp]) (hge_cl (z.re, z.im) hbd_z.le)
      have hnot_z : ¬g (z.re, z.im) < δ / 8 := not_lt.mpr (by linarith only [hδp, hgz])
      have hF1z : F1c z = ω1 (z.re, z.im) := by
        change (if g (z.re, z.im) < δ / 8 then (0 : ℝ) else ψ (g (z.re, z.im)) * ω1 (z.re, z.im)) = ω1 (z.re, z.im)
        rw [ite_eq_right hnot_z, hψ1 (g (z.re, z.im)) hgz.le, one_mul]
      have hF2z : F2c z = ω2 (z.re, z.im) := by
        change (if g (z.re, z.im) < δ / 8 then (0 : ℝ) else ψ (g (z.re, z.im)) * ω2 (z.re, z.im)) = ω2 (z.re, z.im)
        rw [ite_eq_right hnot_z, hψ1 (g (z.re, z.im)) hgz.le, one_mul]
      have hns : ‖P z‖ ^ 2 = g (z.re, z.im) := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [P, g, u, v]; ring
      have hPz_pos : 0 < ‖P z‖ := by by_contra h; push Not at h; have := le_antisymm h (norm_nonneg _); rw [this] at hns; norm_num at hns; linarith only [hδp, hgz, hns]
      have hP_d : HasDerivAt (fun t : ℝ => P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
          ⟨gradGx u (z.re, z.im) * (-R * Real.sin θ) + gradGy u (z.re, z.im) * (R * Real.cos θ),
           gradGx v (z.re, z.im) * (-R * Real.sin θ) + gradGy v (z.re, z.im) * (R * Real.cos θ)⟩ θ := by
        have hre_d : HasDerivAt (fun t : ℝ => ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))).re) (-R * Real.sin θ) θ := by
          rw [funext hre_all]; exact ((Real.hasDerivAt_cos θ).const_mul R).congr_deriv (by ring)
        have him_d : HasDerivAt (fun t : ℝ => ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))).im) (R * Real.cos θ) θ := by
          rw [funext him_all]; exact ((Real.hasDerivAt_sin θ).const_mul R).congr_deriv (by ring)
        have h1 := ((contDiff_poly2Eval pRe).differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt θ (hre_d.prodMk him_d)
        have h2 := ((contDiff_poly2Eval pIm).differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt θ (hre_d.prodMk him_d)
        rw [fderiv_apply_eq_gradG] at h1 h2
        have hPc : (fun t : ℝ => P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) =
            fun t : ℝ => (u (((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))).re, ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))).im) : ℂ) +
              (v (((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))).re, ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))).im) : ℂ) * Complex.I :=
          funext fun t => Complex.ext (by simp [P, u]) (by simp [P, v])
        have hs_re : (Complex.sin (θ : ℂ)).re = Real.sin θ := by rw [← Complex.ofReal_sin, Complex.ofReal_re]
        have hc_re : (Complex.cos (θ : ℂ)).re = Real.cos θ := by rw [← Complex.ofReal_cos, Complex.ofReal_re]
        rw [hPc]; exact (h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)).congr_deriv
          (Complex.ext (by simp [u, z, hs_re, hc_re]) (by simp [v, z, hs_re, hc_re]))
      have hnm_d : DifferentiableAt ℝ (fun t : ℝ => ‖P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖) θ := by
        have hre_p := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hP_d
        have him_p := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hP_d
        have hsq_pos : 0 < (P z).re ^ 2 + (P z).im ^ 2 := by
          have : (P z).re ^ 2 + (P z).im ^ 2 = ‖P z‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          rw [this]; positivity
        have heq : (fun t : ℝ => ‖P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖) =
            fun t : ℝ => Real.sqrt ((P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))).re ^ 2 +
              (P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))).im ^ 2) :=
          funext fun t => by
            rw [show (P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))).re ^ 2 +
                (P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))).im ^ 2 =
                ‖P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ^ 2 by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring, Real.sqrt_sq (norm_nonneg _)]
        rw [heq]; exact (((hre_p.pow 2).add (him_p.pow 2)).sqrt hsq_pos.ne').differentiableAt
      have hdiv_d := (hP_d.div (hnm_d.hasDerivAt.ofReal_comp) (Complex.ofReal_ne_zero.mpr hPz_pos.ne')).deriv
      change deriv (fun t : ℝ => P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
          (‖P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ : ℂ)) θ = _ at hdiv_d
      rw [hdiv_d]
      set w := P z
      set w' := deriv (fun t : ℝ => P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) θ
      set nr := deriv (fun t : ℝ => ‖P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖) θ
      have hmc : starRingEnd ℂ w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      have hne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPz_pos.ne'
      have halg : starRingEnd ℂ (w / (‖w‖ : ℂ)) * ((w' * (‖w‖ : ℂ) - w * (nr : ℂ)) / ((‖w‖ : ℂ) ^ 2)) =
          (starRingEnd ℂ w * w') / ((‖w‖ ^ 2 : ℝ) : ℂ) - ((nr / ‖w‖ : ℝ) : ℂ) := by
        rw [map_div₀, Complex.conj_ofReal]; push_cast at hmc ⊢; field_simp [hne]; linear_combination -↑nr * hmc
      have h2 := hP_d.deriv
      change w' = _ at h2
      rw [← h2, halg, Complex.sub_im, Complex.ofReal_im, sub_zero,
        show (starRingEnd ℂ w * w') / ((‖w‖ ^ 2 : ℝ) : ℂ) = (‖w‖ ^ 2)⁻¹ • (starRingEnd ℂ w * w') by
          rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div],
        Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, inv_mul_eq_div,
        hns, h2, hF1z, hF2z]
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, u, v, ω1, ω2]; ring
    dsimp only [Function.comp_def] at hgd
    rw [hlhs0, hrhs_eq] at hgd
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  obtain ⟨pStar, hpStar_mem, hpStar_zero⟩ := hzero
  -- Step 2: `g` is nonconstant, `CritSet` and `CritVal` have measure 0
  have hg_nc : ∃ z₁ z₂ : ℝ × ℝ, poly2Eval gPoly z₁ ≠ poly2Eval gPoly z₂ := by
    refine ⟨pStar, (R, 0), ?_⟩
    rw [hg_poly, hg_poly, hpStar_zero]
    have hgt := hbd (R, 0) (by simp [closedBall2]) (by ring)
    exact ne_of_lt (lt_trans (sq_pos_of_pos ht₀) hgt)
  have hcrit_null : volume {p : ℝ × ℝ | fderiv ℝ g p = 0} = 0 := by
    rcases poly2_nonconst_deriv_ne_zero gPoly hg_nc with hdx_ne | hdy_ne
    · refine measure_mono_null (fun p hp => ?_) (volume_zero_set_poly2 (poly2DerivX gPoly) hdx_ne)
      change poly2Eval (poly2DerivX gPoly) p = 0
      have h1 : HasDerivAt (fun t : ℝ => g (t, p.2)) (poly2Eval (poly2DerivX gPoly) p) p.1 :=
        (poly2Eval_hasDerivAt_x gPoly p.1 p.2).congr_of_eventuallyEq (Eventually.of_forall fun t => (hg_poly (t, p.2)).symm)
      have h2 : HasDerivAt (fun t : ℝ => g (t, p.2)) (fderiv ℝ g p (1, 0)) p.1 :=
        ((hg_cd2.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt p.1
          ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
      have he := h1.unique h2
      rw [he, hp]; rfl
    · refine measure_mono_null (fun p hp => ?_) (volume_zero_set_poly2 gPoly.derivative hdy_ne)
      change poly2Eval gPoly.derivative p = 0
      have h1 : HasDerivAt (fun t : ℝ => g (p.1, t)) (poly2Eval gPoly.derivative p) p.2 :=
        (poly2Eval_hasDerivAt_y gPoly p.1 p.2).congr_of_eventuallyEq (Eventually.of_forall fun t => (hg_poly (p.1, t)).symm)
      have h2 : HasDerivAt (fun t : ℝ => g (p.1, t)) (fderiv ℝ g p (0, 1)) p.2 :=
        ((hg_cd2.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt p.2
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
      have he := h1.unique h2
      rw [he, hp]; rfl
  let CritVal : Set ℝ := g '' {p ∈ closedBall2 R | fderiv ℝ g p = 0}
  have hCritVal_closed : IsClosed CritVal :=
    ((isCompact_closedBall2 R).inter_right (isClosed_eq (hg_cd2.continuous_fderiv (by norm_num)) continuous_const)).image hg_cd2.continuous |>.isClosed
  have hCritVal_null : volume CritVal = 0 := by
    have hsub_cb : CritVal ⊆ g '' {p ∈ Metric.closedBall (0 : ℝ × ℝ) R | fderiv ℝ g p = 0} := by
      rintro _ ⟨p, ⟨hp, hf⟩, rfl⟩
      have hle : p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 := hp
      refine ⟨p, ⟨?_, hf⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      exact ⟨by nlinarith [sq_abs p.1, sq_nonneg p.2, hR], by nlinarith [sq_abs p.2, sq_nonneg p.1, hR]⟩
    exact measure_mono_null hsub_cb (volume_crit_values_zero hg_cd3 hR)
  let Ureg : Set ℝ := Ioo 0 (t₀ ^ 2) \ CritVal
  have hUreg_open : IsOpen Ureg := isOpen_Ioo.sdiff hCritVal_closed
  have hreg_U : ∀ c ∈ Ureg, ∀ p ∈ levelSet2 g R c, fderiv ℝ g p ≠ 0 := fun c hc p hp hfd =>
    hc.2 ⟨p, ⟨show p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 from le_of_lt hp.1, hfd⟩, hp.2⟩
  have hbd_U : ∀ c ∈ Ureg, ∀ p ∈ closedBall2 R, p.1 ^ 2 + p.2 ^ 2 = R ^ 2 → c < g p := fun c hc p hp hR' =>
    lt_trans hc.1.2 (hbd p hp hR')
  have hbad_null : volume (ball2 R ∩ g ⁻¹' (Icc 0 (t₀ ^ 2) \ Ureg)) = 0 := by
    have hsub : ball2 R ∩ g ⁻¹' (Icc 0 (t₀ ^ 2) \ Ureg) ⊆
        {p : ℝ × ℝ | fderiv ℝ g p = 0} ∪
        ({p ∈ ball2 R | fderiv ℝ g p ≠ 0} ∩ g ⁻¹' (CritVal ∪ {0, t₀ ^ 2})) := by
      rintro p ⟨hpB, hpI, hpN⟩
      by_cases hf : fderiv ℝ g p = 0
      · exact Or.inl hf
      · right; refine ⟨⟨hpB, hf⟩, ?_⟩
        by_contra hno
        exact hpN ⟨⟨lt_of_le_of_ne hpI.1 (Ne.symm (by intro h; exact hno (Or.inr (Or.inl h)))),
          lt_of_le_of_ne hpI.2 (by intro h; exact hno (Or.inr (Or.inr h)))⟩, fun hcv => hno (Or.inl hcv)⟩
    have hN0 : volume (CritVal ∪ {0, t₀ ^ 2}) = 0 :=
      measure_union_null hCritVal_null ((Set.toFinite ({0, t₀ ^ 2} : Set ℝ)).measure_zero volume)
    exact measure_mono_null hsub (measure_union_null hcrit_null (volume_preimage_null_of_reg hg_cd2 hN0))
  exact ⟨⟨pStar, hpStar_mem, hpStar_zero⟩, hcrit_null, hCritVal_closed, hCritVal_null, hbad_null⟩

lemma poly_disk_pushforward_map {t₀ : ℝ} (ht₀ : 0 < t₀)
    {Ureg : Set ℝ} (hUreg_open : IsOpen Ureg)
    {sArea I_fn : ℝ → ℝ}
    (hIm : Measurable I_fn) (hInn : ∀ t, 0 ≤ I_fn t)
    (hIout : ∀ t, t ∉ Ureg → I_fn t = 0) (hIint : Integrable I_fn)
    (hs0 : sArea 0 = 0) (hS_strict : StrictMonoOn sArea (Icc 0 (t₀ ^ 2)))
    (hS_int_I : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ t₀ ^ 2 →
      sArea b - sArea a = ∫ t in Ioo a b ∩ Ureg, I_fn t) :
    ∃ (R₀ : ℝ) (T : ℝ → ℝ),
      0 < R₀ ∧ Continuous T ∧
      (∀ x ∈ Icc 0 R₀, T x ∈ Icc 0 (t₀ ^ 2)) ∧
      StrictMonoOn T (Icc 0 R₀) ∧ T 0 = 0 ∧ T R₀ = t₀ ^ 2 ∧
      (∀ x ∈ Icc 0 R₀, sArea (T x) = Real.pi * x ^ 2) ∧
      (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ R₀ → ∀ {Φ : ℝ → ℝ≥0∞}, Measurable Φ →
        ∫⁻ x in Ioo a b, Φ (T x) * ENNReal.ofReal (2 * Real.pi * x) =
        ∫⁻ t in Ioo (T a) (T b), Φ t * ENNReal.ofReal (I_fn t)) := by
  let μ0 : Measure ℝ := volume.restrict Ureg
  have hs_nn : ∀ t ∈ Icc 0 (t₀ ^ 2), 0 ≤ sArea t := fun t ht => by
    rw [← hs0]; exact hS_strict.monotoneOn ⟨le_rfl, sq_nonneg t₀⟩ ht ht.1
  have hsArea_cont : ContinuousOn sArea (Icc 0 (t₀ ^ 2)) := by
    have heq : ∀ t ∈ Icc 0 (t₀ ^ 2), sArea t = ∫ x in Ureg, (Ioo 0 t).indicator I_fn x := fun t ht => by
      have h1 := hS_int_I le_rfl ht.1 ht.2
      rw [hs0, sub_zero, inter_comm] at h1
      rw [h1, ← setIntegral_indicator isOpen_Ioo.measurableSet]
    refine fun t ht => ?_
    have hlim : Tendsto (fun s : ℝ => ∫ x in Ureg, (Ioo 0 s).indicator I_fn x) (nhdsWithin t (Icc 0 (t₀ ^ 2)))
        (nhds (∫ x in Ureg, (Ioo 0 t).indicator I_fn x)) := by
      refine tendsto_integral_filter_of_dominated_convergence I_fn ?_ ?_ hIint.integrableOn ?_
      · exact Eventually.of_forall fun s => (hIm.indicator isOpen_Ioo.measurableSet).aestronglyMeasurable
      · exact Eventually.of_forall fun s => Eventually.of_forall fun x => by
          by_cases hx : x ∈ Ioo 0 s
          · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (hInn x)]
          · rw [Set.indicator_of_notMem hx, norm_zero]; exact hInn x
      · have hne_t : ∀ᵐ x ∂μ0, x ≠ t :=
          ae_restrict_of_ae (by rw [ae_iff]; push Not; simp)
        filter_upwards [hne_t] with x hx
        by_cases hgt : 0 < x ∧ x < t
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt.2)] with s hs
          rw [Set.indicator_of_mem (s := Ioo 0 s) ⟨hgt.1, hs⟩, Set.indicator_of_mem (s := Ioo 0 t) hgt]
        · refine tendsto_const_nhds.congr' ?_
          have hnot_t : x ∉ Ioo 0 t := hgt
          by_cases hx0 : x ≤ 0
          · filter_upwards with s
            rw [Set.indicator_of_notMem (fun (h : x ∈ Ioo 0 s) => not_lt.mpr hx0 h.1), Set.indicator_of_notMem hnot_t]
          · have htx : t < x := lt_of_le_of_ne (not_lt.mp fun h => hgt ⟨not_le.mp hx0, h⟩) hx.symm
            filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htx)] with s hs
            have hxs : s < x := hs
            rw [Set.indicator_of_notMem (fun (h : x ∈ Ioo 0 s) => not_lt.mpr hxs.le h.2), Set.indicator_of_notMem hnot_t]
    rw [← heq t ht] at hlim
    exact hlim.congr' (eventually_nhdsWithin_of_forall fun s hs => (heq s hs).symm)
  -- Homeomorphism `rFun : [0, t₀^2] ≃ₜ [0, R₀]` and its continuous strictly increasing inverse `T`
  let R₀ : ℝ := Real.sqrt (sArea (t₀ ^ 2) / Real.pi)
  have hS_top_pos : 0 < sArea (t₀ ^ 2) := by
    rw [← hs0]; exact hS_strict ⟨le_rfl, sq_nonneg t₀⟩ ⟨sq_nonneg t₀, le_rfl⟩ (sq_pos_of_pos ht₀)
  have hR₀_pos : 0 < R₀ := Real.sqrt_pos.mpr (div_pos hS_top_pos Real.pi_pos)
  let rFun : ℝ → ℝ := fun t => Real.sqrt (sArea t / Real.pi)
  have hr_cont : ContinuousOn rFun (Icc 0 (t₀ ^ 2)) :=
    (hsArea_cont.div_const Real.pi).sqrt
  have hr_strict : StrictMonoOn rFun (Icc 0 (t₀ ^ 2)) := fun a ha b hb hab =>
    Real.sqrt_lt_sqrt (div_nonneg (hs_nn a ha) Real.pi_pos.le)
      (div_lt_div_of_pos_right (hS_strict ha hb hab) Real.pi_pos)
  have hr_0 : rFun 0 = 0 := by simp [rFun, hs0]
  have hr_top : rFun (t₀ ^ 2) = R₀ := rfl
  have hr_surj : ∀ x ∈ Icc 0 R₀, ∃ t ∈ Icc 0 (t₀ ^ 2), rFun t = x := fun x hx =>
    intermediate_value_Icc (sq_nonneg t₀) hr_cont (by rwa [hr_0, hr_top])
  let T : ℝ → ℝ := fun x =>
    if hx : x ∈ Icc 0 R₀ then (hr_surj x hx).choose
    else if x < 0 then 0 else t₀ ^ 2
  have hT_mem : ∀ x ∈ Icc 0 R₀, T x ∈ Icc 0 (t₀ ^ 2) := fun x hx => by
    simp only [T, dite_eq_left hx]; exact (hr_surj x hx).choose_spec.1
  have hr_T : ∀ x ∈ Icc 0 R₀, rFun (T x) = x := fun x hx => by
    simp only [T, dite_eq_left hx]; exact (hr_surj x hx).choose_spec.2
  have hT_r : ∀ t ∈ Icc 0 (t₀ ^ 2), T (rFun t) = t := fun t ht => by
    have hrm : rFun t ∈ Icc 0 R₀ :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hS_strict.monotoneOn ht ⟨sq_nonneg t₀, le_rfl⟩ ht.2) Real.pi_pos.le)⟩
    exact hr_strict.injOn (hT_mem _ hrm) ht (hr_T _ hrm)
  have hT_strict : StrictMonoOn T (Icc 0 R₀) := fun x hx y hy hxy => by
    by_contra hge; push Not at hge
    have := hr_strict.monotoneOn (hT_mem y hy) (hT_mem x hx) hge
    rw [hr_T x hx, hr_T y hy] at this; linarith
  have hT_0 : T 0 = 0 := by
    have := hT_r 0 ⟨le_rfl, sq_nonneg t₀⟩; rwa [hr_0] at this
  have hT_top : T R₀ = t₀ ^ 2 := by
    have := hT_r (t₀ ^ 2) ⟨sq_nonneg t₀, le_rfl⟩; rwa [hr_top] at this
  have hT_cont : Continuous T := by
    let e : Icc (0 : ℝ) (t₀ ^ 2) ≃ Icc (0 : ℝ) R₀ :=
      { toFun := fun t => ⟨rFun t.1, Real.sqrt_nonneg _, Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hS_strict.monotoneOn t.2 ⟨sq_nonneg t₀, le_rfl⟩ t.2.2) Real.pi_pos.le)⟩
        invFun := fun x => ⟨T x.1, hT_mem x.1 x.2⟩
        left_inv := fun t => Subtype.ext (hT_r t.1 t.2)
        right_inv := fun x => Subtype.ext (hr_T x.1 x.2) }
    have he_cont : Continuous e :=
      Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hr_cont) _
    have : CompactSpace (Icc (0 : ℝ) (t₀ ^ 2)) := isCompact_iff_compactSpace.mp isCompact_Icc
    let hhomeo : Icc (0 : ℝ) (t₀ ^ 2) ≃ₜ Icc (0 : ℝ) R₀ := he_cont.homeoOfEquivCompactToT2
    have hT_on : ContinuousOn T (Icc 0 R₀) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : (Icc 0 R₀).domRestrict T = Subtype.val ∘ hhomeo.symm := funext fun _ => rfl
      rw [this]; exact continuous_subtype_val.comp hhomeo.symm.continuous
    have hT_eq : T = fun x => T (max 0 (min R₀ x)) := funext fun x => by
      by_cases h1 : x < 0
      · rw [min_eq_right (by linarith), max_eq_left h1.le, hT_0]; simp [T, not_le_of_gt h1, h1]
      · by_cases h2 : R₀ < x
        · rw [min_eq_left h2.le, max_eq_right hR₀_pos.le, hT_top]; simp [T, not_le_of_gt h2, not_lt.mpr (hR₀_pos.le.trans h2.le)]
        · have hx : x ∈ Icc 0 R₀ := ⟨not_lt.mp h1, not_lt.mp h2⟩
          rw [min_eq_right hx.2, max_eq_right hx.1]
    rw [hT_eq]
    exact hT_on.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun x =>
      ⟨le_max_left _ _, max_le hR₀_pos.le (min_le_left _ _)⟩
  -- Pushforward identity: `Measure.map T ((2π x) · vol|_{Ioo 0 R₀}) = I_fn · vol|_{Ioo 0 (t₀^2)}`
  let μ_r : Measure ℝ := (volume.restrict (Ioo 0 R₀)).withDensity (fun x => ENNReal.ofReal (2 * Real.pi * x))
  let μ_t : Measure ℝ := (volume.restrict (Ioo 0 (t₀ ^ 2))).withDensity (fun t => ENNReal.ofReal (I_fn t))
  have hI_lint_Ioo : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ t₀ ^ 2 →
      ∫⁻ t in Ioo a b, ENNReal.ofReal (I_fn t) = ENNReal.ofReal (sArea b - sArea a) := by
    intro a b ha hab hb
    have hsplit : ∫⁻ t in Ioo a b, ENNReal.ofReal (I_fn t) = ∫⁻ t in Ioo a b ∩ Ureg, ENNReal.ofReal (I_fn t) := by
      rw [← lintegral_indicator isOpen_Ioo.measurableSet, ← lintegral_indicator (isOpen_Ioo.measurableSet.inter hUreg_open.measurableSet)]
      congr 1; funext t
      by_cases hU : t ∈ Ureg
      · by_cases hI : t ∈ Ioo a b <;> simp [hU, hI]
      · simp [hU, hIout t hU]
    rw [hsplit, ← ofReal_integral_eq_lintegral_ofReal (hIint.integrableOn) (Eventually.of_forall hInn),
      hS_int_I ha hab hb]
  have h2pi_lint_Ioo : ∀ {r : ℝ}, 0 ≤ r →
      ∫⁻ x in Ioo 0 r, ENNReal.ofReal (2 * Real.pi * x) = ENNReal.ofReal (Real.pi * r ^ 2) := fun {r} hr => by
    have hi : IntegrableOn (fun x : ℝ => 2 * Real.pi * x) (Ioo 0 r) :=
      ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => by positivity [hx.1])]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr]
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.pi * t ^ 2) (2 * Real.pi * x) x := fun x =>
      ((hasDerivAt_pow 2 x).const_mul Real.pi).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)]; ring
  have hmap_eq : Measure.map T μ_r = μ_t := by
    have : IsFiniteMeasure μ_t := ⟨by
      dsimp [μ_t]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        hI_lint_Ioo le_rfl (sq_nonneg t₀) le_rfl]
      exact ENNReal.ofReal_lt_top⟩
    refine (Measure.ext_of_Iic μ_t (Measure.map T μ_r) fun b => ?_).symm
    rw [Measure.map_apply hT_cont.measurable measurableSet_Iic]
    dsimp [μ_r, μ_t]
    rw [withDensity_apply _ (measurableSet_Iic.preimage hT_cont.measurable),
      withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict (measurableSet_Iic.preimage hT_cont.measurable),
      Measure.restrict_restrict measurableSet_Iic]
    by_cases hb0 : b ≤ 0
    · have he1 : T ⁻¹' Iic b ∩ Ioo 0 R₀ = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
        have hpos : 0 < T x := by rw [← hT_0]; exact hT_strict ⟨le_rfl, hR₀_pos.le⟩ (Ioo_subset_Icc_self hx.2) hx.2.1
        exact not_lt.mpr (hx.1.trans hb0) hpos
      have he2 : Iic b ∩ Ioo 0 (t₀ ^ 2) = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
        not_lt.mpr (ht.1.trans hb0) ht.2.1
      rw [he1, he2]; simp
    · push Not at hb0
      by_cases hb1 : t₀ ^ 2 ≤ b
      · have he1 : T ⁻¹' Iic b ∩ Ioo 0 R₀ = Ioo 0 R₀ := Set.inter_eq_right.mpr fun x hx => by
          have := hT_strict (Ioo_subset_Icc_self hx) ⟨hR₀_pos.le, le_rfl⟩ hx.2
          rw [hT_top] at this; exact this.le.trans hb1
        have he2 : Iic b ∩ Ioo 0 (t₀ ^ 2) = Ioo 0 (t₀ ^ 2) := Set.inter_eq_right.mpr fun t ht => ht.2.le.trans hb1
        rw [he1, he2, h2pi_lint_Ioo hR₀_pos.le, hI_lint_Ioo le_rfl (sq_nonneg t₀) le_rfl, hs0, sub_zero,
          show R₀ ^ 2 = sArea (t₀ ^ 2) / Real.pi from Real.sq_sqrt (div_nonneg (hs_nn _ ⟨sq_nonneg t₀, le_rfl⟩) Real.pi_pos.le),
          mul_div_cancel₀ _ Real.pi_pos.ne']
      · push Not at hb1
        let rb : ℝ := rFun b
        have hrb_pos : 0 < rb := by rw [← hr_0]; exact hr_strict ⟨le_rfl, sq_nonneg t₀⟩ ⟨hb0.le, hb1.le⟩ hb0
        have hrb_lt : rb < R₀ := by rw [← hr_top]; exact hr_strict ⟨hb0.le, hb1.le⟩ ⟨sq_nonneg t₀, le_rfl⟩ hb1
        have he1 : T ⁻¹' Iic b ∩ Ioo 0 R₀ = Ioc 0 rb := by
          ext x; constructor
          · rintro ⟨hxT, hx0, hxR⟩; refine ⟨hx0, ?_⟩
            have := hr_strict.monotoneOn (hT_mem x ⟨hx0.le, hxR.le⟩) ⟨hb0.le, hb1.le⟩ hxT
            rwa [hr_T x ⟨hx0.le, hxR.le⟩] at this
          · rintro ⟨hx0, hxr⟩; refine ⟨?_, hx0, lt_of_le_of_lt hxr hrb_lt⟩
            have := hT_strict.monotoneOn ⟨hx0.le, (lt_of_le_of_lt hxr hrb_lt).le⟩ ⟨hrb_pos.le, hrb_lt.le⟩ hxr
            rwa [show T rb = b from hT_r b ⟨hb0.le, hb1.le⟩] at this
        have he2 : Iic b ∩ Ioo 0 (t₀ ^ 2) = Ioc 0 b := by
          ext t; exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, lt_of_le_of_lt h2 hb1⟩⟩
        rw [he1, he2, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
          h2pi_lint_Ioo hrb_pos.le, hI_lint_Ioo le_rfl hb0.le hb1.le, hs0, sub_zero,
          show rb ^ 2 = sArea b / Real.pi from Real.sq_sqrt (div_nonneg (hs_nn _ ⟨hb0.le, hb1.le⟩) Real.pi_pos.le),
          mul_div_cancel₀ _ Real.pi_pos.ne']
  -- Pushforward helper: for any measurable `Φ : ℝ → ℝ≥0∞` and `0 < r₀ < R₀`,
  -- `∫⁻ x in Ioo r₀ R₀, Φ (T x) * (2π x) = ∫⁻ t in Ioo (T r₀) (t₀^2), Φ t * I_fn t`.
  have hpush_lint : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ R₀ → ∀ {Φ : ℝ → ℝ≥0∞}, Measurable Φ →
      ∫⁻ x in Ioo a b, Φ (T x) * ENNReal.ofReal (2 * Real.pi * x) =
      ∫⁻ t in Ioo (T a) (T b), Φ t * ENNReal.ofReal (I_fn t) := by
    intro a b ha hab hb Φ hΦm
    have hpre : T ⁻¹' Ioo (T a) (T b) ∩ Ioo 0 R₀ = Ioo a b := by
      ext x; constructor
      · rintro ⟨⟨h1, h2⟩, hx0, hxR⟩
        refine ⟨?_, ?_⟩
        · by_contra h; push Not at h
          exact not_lt.mpr (hT_strict.monotoneOn ⟨hx0.le, hxR.le⟩ ⟨ha, hab.trans hb⟩ h) h1
        · by_contra h; push Not at h
          exact not_lt.mpr (hT_strict.monotoneOn ⟨ha.trans hab, hb⟩ ⟨hx0.le, hxR.le⟩ h) h2
      · rintro ⟨h1, h2⟩
        have hx0 : 0 < x := lt_of_le_of_lt ha h1
        have hxR : x < R₀ := lt_of_lt_of_le h2 hb
        exact ⟨⟨hT_strict ⟨ha, hab.trans hb⟩ ⟨hx0.le, hxR.le⟩ h1,
                hT_strict ⟨hx0.le, hxR.le⟩ ⟨ha.trans hab, hb⟩ h2⟩, hx0, hxR⟩
    have hsub_t : Ioo (T a) (T b) ⊆ Ioo 0 (t₀ ^ 2) := fun t ht =>
      ⟨lt_of_le_of_lt (hT_mem a ⟨ha, hab.trans hb⟩).1 ht.1,
       lt_of_lt_of_le ht.2 (hT_mem b ⟨ha.trans hab, hb⟩).2⟩
    have hlhs : ∫⁻ x, (Ioo (T a) (T b)).indicator Φ (T x) ∂μ_r =
        ∫⁻ x in Ioo a b, Φ (T x) * ENNReal.ofReal (2 * Real.pi * x) := by
      rw [show (fun x => (Ioo (T a) (T b)).indicator Φ (T x)) =
          (T ⁻¹' Ioo (T a) (T b)).indicator (fun x => Φ (T x)) from rfl]
      dsimp [μ_r]
      have hpm : MeasurableSet (T ⁻¹' Ioo (T a) (T b)) := isOpen_Ioo.measurableSet.preimage hT_cont.measurable
      have hm1 : Measurable (fun x : ℝ => ENNReal.ofReal (2 * Real.pi * x)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id)
      have hm2 : Measurable ((T ⁻¹' Ioo (T a) (T b)).indicator (fun x : ℝ => Φ (T x))) :=
        (hΦm.comp hT_cont.measurable).indicator hpm
      rw [lintegral_withDensity_eq_lintegral_mul _ hm1 hm2]
      have heq : (fun x => ENNReal.ofReal (2 * Real.pi * x) * (T ⁻¹' Ioo (T a) (T b)).indicator (fun x => Φ (T x)) x) =
          (T ⁻¹' Ioo (T a) (T b)).indicator (fun x => Φ (T x) * ENNReal.ofReal (2 * Real.pi * x)) := funext fun x => by
        by_cases hx : x ∈ T ⁻¹' Ioo (T a) (T b) <;> simp [hx, mul_comm]
      simp only [Pi.mul_apply]
      rw [heq, lintegral_indicator hpm, Measure.restrict_restrict hpm, hpre]
    have hrhs : ∫⁻ t, (Ioo (T a) (T b)).indicator Φ t ∂(Measure.map T μ_r) =
        ∫⁻ t in Ioo (T a) (T b), Φ t * ENNReal.ofReal (I_fn t) := by
      rw [hmap_eq]; dsimp [μ_t]
      have hm1 : Measurable (fun t : ℝ => ENNReal.ofReal (I_fn t)) :=
        ENNReal.measurable_ofReal.comp hIm
      rw [lintegral_withDensity_eq_lintegral_mul _ hm1 (hΦm.indicator isOpen_Ioo.measurableSet)]
      have heq : (fun t => ENNReal.ofReal (I_fn t) * (Ioo (T a) (T b)).indicator Φ t) =
          (Ioo (T a) (T b)).indicator (fun t => Φ t * ENNReal.ofReal (I_fn t)) := funext fun t => by
        by_cases ht : t ∈ Ioo (T a) (T b) <;> simp [ht, mul_comm]
      simp only [Pi.mul_apply]
      rw [heq, lintegral_indicator isOpen_Ioo.measurableSet, Measure.restrict_restrict isOpen_Ioo.measurableSet,
        inter_eq_self_of_subset_left hsub_t]
    rw [← hlhs, ← hrhs, lintegral_map (hΦm.indicator isOpen_Ioo.measurableSet) hT_cont.measurable]
  have hS_T : ∀ x ∈ Icc 0 R₀, sArea (T x) = Real.pi * x ^ 2 := fun x hx => by
    have h1 : Real.sqrt (sArea (T x) / Real.pi) = x := hr_T x hx
    have h2 := congr_arg (fun y : ℝ => y ^ 2) h1
    rw [Real.sq_sqrt (div_nonneg (hs_nn _ (hT_mem x hx)) Real.pi_pos.le)] at h2
    exact ((div_eq_iff Real.pi_pos.ne').mp h2).trans (mul_comm _ _)
  exact ⟨R₀, T, hR₀_pos, hT_cont, hT_mem, hT_strict, hT_0, hT_top, hS_T, hpush_lint⟩

end GeoSmoothTypeOne
