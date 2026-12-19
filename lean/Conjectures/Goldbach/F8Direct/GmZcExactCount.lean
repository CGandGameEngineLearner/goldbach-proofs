import Conjectures.Goldbach.F8Direct.GmZcGroup12
import Conjectures.Goldbach.F8Direct.InheritedCritical

namespace F8Direct.ExactCount
open Complex Real Set MeasureTheory Filter
open scoped Topology BigOperators ComplexConjugate Interval
open Conjectures.Goldbach.GmDirichletZeroCountAux
open TernaryGoldbach.Explicit DirichletCountIdentity

open Classical in
theorem symmetric_count_identities {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {T : ℝ} (hT : 2 ≤ T)
    (hgood : dirGoodHeight χ T) :
    ((∑ ρ ∈ dirZeros χ T, analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) = (rectInt (logDeriv (DirichletCharacter.completedLFunction χ))
        (-(1/4:ℂ)-T*I) ((5/4:ℂ)+T*I)).im/(2*Real.pi) ∧
    (rectInt (logDeriv (DirichletCharacter.completedLFunction χ)) (-(1/4:ℂ)-T*I) ((5/4:ℂ)+T*I)).im / (2 * Real.pi) =
      (T / Real.pi) * Real.log (q / Real.pi) +
      (1 / Real.pi) * (∫ y in (-T)..T, (logDeriv (DirichletCharacter.LFunction χ) ((5 / 4 : ℂ) + y * I)).re) -
      (1 / Real.pi) * (∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ), (logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + T * I)).im) -
      (1 / Real.pi) * (∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ), (logDeriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + T * I)).im) +
      (2 * TernaryGoldbach.RSBounds.BacklundGammaPhase.phaseIntegral T / Real.pi +
        if χ.Even then 0 else
        (1 / Real.pi) * ∫ σ in (1 / 2 : ℝ)..(3 / 2), (Complex.digamma (((σ : ℂ) + T * I) / 2)).im) := by
  classical
  have hχ1 : χ ≠ 1 := DirichletBasics.ne_one_of_isPrimitive_of_two_le hq hχ
  have hχ1' : χ⁻¹ ≠ 1 := fun h => hχ1 (by simpa using congrArg Inv.inv h)
  have hT0 : 0 < T := by linarith
  have hp : 0 < Real.pi := Real.pi_pos
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  let Λ := DirichletCharacter.completedLFunction χ
  let Λ' := DirichletCharacter.completedLFunction χ⁻¹
  let L := DirichletCharacter.LFunction χ
  let L' := DirichletCharacter.LFunction χ⁻¹
  let z0 : ℂ := -(1 / 4 : ℂ) - T * I
  let w0 : ℂ := (5 / 4 : ℂ) + T * I
  have hzre : z0.re = (-1 / 4 : ℝ) := by simp [z0]; norm_num
  have hwre : w0.re = (5 / 4 : ℝ) := by simp [w0]
  have hzim : z0.im = -T := by simp [z0]
  have hwim : w0.im = T := by simp [w0]
  have hΛ_ana : AnalyticOnNhd ℂ Λ Set.univ := fun z _ =>
    (DirichletCharacter.differentiable_completedLFunction hχ1).analyticAt z
  have hL_ana : AnalyticOnNhd ℂ L Set.univ := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ1).analyticAt z
  let Rbox : ℝ := 2 * (T + 3)
  have hRbox : 0 < Rbox := by dsimp [Rbox]; linarith
  have hrect : [[z0.re, w0.re]] ×ℂ [[z0.im, w0.im]] ⊆ Metric.ball (5 / 4 : ℂ) (Rbox / 2) := by
    intro u hu
    rw [mem_reProdIm, hzre, hwre, hzim, hwim, Set.uIcc_of_le (by norm_num),
      Set.uIcc_of_le (by linarith)] at hu
    rw [Metric.mem_ball, dist_eq_norm]
    have hre : |u.re - 5 / 4| ≤ 3 / 2 := by
      rw [abs_le]; constructor <;> linarith [hu.1.1, hu.1.2]
    have him : |u.im| ≤ T := by
      rw [abs_le]; constructor <;> linarith [hu.2.1, hu.2.2]
    have hnorm : ‖u - (5 / 4 : ℂ)‖ ≤ |u.re - 5 / 4| + |u.im| := by
      simpa [Complex.sub_re, Complex.sub_im] using Complex.norm_le_abs_re_add_abs_im (u - (5 / 4 : ℂ))
    dsimp [Rbox]
    linarith
  have hsides := completedLFunction_noZerosOnSides hχ hχ1 hT0 hgood
  have hri := rectInt_logDeriv_mul (DirichletCharacter.differentiable_completedLFunction hχ1)
    hRbox (DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by norm_num))
    (by rw [hzre, hwre]; norm_num) (by rw [hzim, hwim]; linarith) hrect hsides
    isOpen_univ (Set.subset_univ _) (differentiableOn_const (1 : ℂ))
  have hsum_eq : (zerosIn Λ (5 / 4 : ℂ) Rbox (Rbox / 2)).filter
      (fun u => z0.re < u.re ∧ u.re < w0.re ∧ z0.im < u.im ∧ u.im < w0.im) =
      dirZeros χ T := by
    ext u
    rw [Finset.mem_filter, dirZeros, Finset.mem_filter]
    constructor
    · rintro ⟨hu, hu1, hu2, hu3, hu4⟩
      have hu_mem := mem_zerosIn hu
      have hsb : u ∈ Metric.closedBall (5 / 4 : ℂ) Rbox := by
        rw [Metric.mem_closedBall, dist_eq_norm]; linarith [hu_mem.1]
      have hf := DirichletCharacter.differentiable_completedLFunction hχ1
      have hdiv := hu_mem.2
      rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply (fun z _ => hf.analyticAt z) hsb] at hdiv
      have hcomp0 : Λ u = 0 := by
        by_contra hne
        exact hdiv (by simp [(hf.analyticAt u).analyticOrderAt_eq_zero.mpr hne])
      have hu_pos : 0 < u.re := by
        by_contra hle; push Not at hle
        exact completedLFunction_ne_zero_of_re_le_zero hχ hχ1 hle hcomp0
      have hu_lt1 : u.re < 1 := by
        by_contra hge; push Not at hge
        exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) hge hcomp0
      have hu_im : |u.im| ≤ T := by
        rw [hzim] at hu3
        rw [hwim] at hu4
        rw [abs_le]; constructor <;> linarith
      have hu' : u ∈ zerosIn (DirichletCharacter.completedLFunction χ) (5 / 4) (2 * (T + 3)) (T + 3) := by
        dsimp [Λ, Rbox] at hu
        rw [show 2 * (T + 3) / 2 = T + 3 by ring] at hu
        exact hu
      exact ⟨hu', hu_pos, hu_lt1, hu_im⟩
    · rintro ⟨hu, hu1, hu2, hu3⟩
      have hu_mem := mem_zerosIn hu
      have hsb : u ∈ Metric.closedBall (5 / 4 : ℂ) Rbox := by
        rw [Metric.mem_closedBall, dist_eq_norm]; linarith [hu_mem.1]
      have hf := DirichletCharacter.differentiable_completedLFunction hχ1
      have hdiv := hu_mem.2
      rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply (fun z _ => hf.analyticAt z) hsb] at hdiv
      have hcomp0 : Λ u = 0 := by
        by_contra hne
        exact hdiv (by simp [(hf.analyticAt u).analyticOrderAt_eq_zero.mpr hne])
      have hu0 : u ≠ 0 := fun h => by rw [h] at hu1; simp at hu1
      have hL0 : L u = 0 := by
        dsimp [L]
        dsimp [Λ] at hcomp0
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ u (.inl hu0), hcomp0, zero_div]
      have him_lt : |u.im| < T := lt_of_le_of_ne hu3 fun heq => hgood u hu1 hu2 heq hL0
      have hu' : u ∈ zerosIn Λ (5 / 4) Rbox (Rbox / 2) := by
        dsimp [Λ, Rbox]
        rw [show 2 * (T + 3) / 2 = T + 3 by ring]
        exact hu
      refine ⟨hu', ?_, ?_, ?_, ?_⟩
      · rw [hzre]; linarith
      · rw [hwre]; linarith
      · rw [hzim]; linarith [(abs_lt.mp him_lt).1]
      · rw [hwim]; linarith [(abs_lt.mp him_lt).2]
  have hcount_eq : ((∑ ρ ∈ dirZeros χ T, analyticOrderNatAt L ρ : ℕ) : ℝ) =
      (rectInt (logDeriv Λ) z0 w0).im / (2 * Real.pi) := by
    simp only [mul_one] at hri
    rw [hsum_eq] at hri
    have hsum_cast : (∑ u ∈ dirZeros χ T, ((divB Λ (5 / 4 : ℂ) Rbox u).toNat : ℂ)) =
        (((∑ u ∈ dirZeros χ T, analyticOrderNatAt L u : ℕ) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu_mem := (mem_dirZeros_iff hχ1 hT0).mp hu
      have hsb : u ∈ Metric.closedBall (5 / 4 : ℂ) Rbox := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (mem_zerosIn (Finset.mem_filter.mp hu).1).1.le.trans (by dsimp [Rbox]; linarith)
      rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
        (fun z _ => (DirichletCharacter.differentiable_completedLFunction hχ1).analyticAt z) hsb]
      have hntop : analyticOrderAt (DirichletCharacter.completedLFunction χ) u ≠ ⊤ := by
        intro htop
        have hzero := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (fun z _ => (DirichletCharacter.differentiable_completedLFunction hχ1).analyticAt z)
          isPreconnected_univ (Set.mem_univ u)
          (analyticOrderAt_eq_top.mp htop)
          (Set.mem_univ (5 / 4 : ℂ))
        exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1)
          (by simp; norm_num) hzero
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hntop
      have hk' : analyticOrderNatAt (DirichletCharacter.completedLFunction χ) u = k := by
        rw [analyticOrderNatAt, ← hk]; rfl
      rw [← analyticOrderNatAt_completed_eq χ hχ1 hu_mem.1]
      norm_cast
      rw [← hk, hk', ENat.map_natCast, WithTop.untop₀_coe]
      rfl
    rw [hsum_cast] at hri
    have him := congrArg Complex.im hri
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, mul_one, mul_zero,
      sub_zero] at him
    have h2pi : (2 * Real.pi) ≠ 0 := by positivity
    rw [him]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat, zero_mul,
      sub_zero, zero_add]
    field_simp [h2pi]
  -- Now evaluate (rectInt (logDeriv Λ) z0 w0).im
  have hrect_im : (rectInt (logDeriv Λ) z0 w0).im =
      (∫ x in (-1 / 4 : ℝ)..(5 / 4 : ℝ), (logDeriv Λ ((x : ℂ) - T * I)).im) -
      (∫ x in (-1 / 4 : ℝ)..(5 / 4 : ℝ), (logDeriv Λ ((x : ℂ) + T * I)).im) +
      (∫ y in (-T)..T, (logDeriv Λ ((5 / 4 : ℂ) + y * I)).re) -
      (∫ y in (-T)..T, (logDeriv Λ (-(1 / 4 : ℂ) + y * I)).re) := by
    have hside1 : ContinuousOn (fun x : ℝ => logDeriv Λ ((x : ℂ) + z0.im * I)) (Set.Icc (-1 / 4) (5 / 4)) := by
      refine ContinuousOn.div ?_ ?_ (fun x hx => by
        exact hsides.1 x (by rw [hzre, hwre, Set.uIcc_of_le (by norm_num)]; exact hx))
      · exact (hΛ_ana.deriv.continuousOn.comp
          (continuous_ofReal.add continuous_const).continuousOn fun _ _ => Set.mem_univ _)
      · exact ((DirichletCharacter.differentiable_completedLFunction hχ1).continuous.comp
          (continuous_ofReal.add continuous_const)).continuousOn
    have hside2 : ContinuousOn (fun x : ℝ => logDeriv Λ ((x : ℂ) + w0.im * I)) (Set.Icc (-1 / 4) (5 / 4)) := by
      refine ContinuousOn.div ?_ ?_ (fun x hx => by
        exact hsides.2.1 x (by rw [hzre, hwre, Set.uIcc_of_le (by norm_num)]; exact hx))
      · exact (hΛ_ana.deriv.continuousOn.comp
          (continuous_ofReal.add continuous_const).continuousOn fun _ _ => Set.mem_univ _)
      · exact ((DirichletCharacter.differentiable_completedLFunction hχ1).continuous.comp
          (continuous_ofReal.add continuous_const)).continuousOn
    have hside3 : ContinuousOn (fun y : ℝ => logDeriv Λ ((w0.re : ℂ) + y * I)) (Set.Icc (-T) T) := by
      refine ContinuousOn.div ?_ ?_ (fun y hy => by
        exact hsides.2.2.1 y (by rw [hzim, hwim, Set.uIcc_of_le (by linarith)]; exact hy))
      · exact (hΛ_ana.deriv.continuousOn.comp
          (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn fun _ _ => Set.mem_univ _)
      · exact ((DirichletCharacter.differentiable_completedLFunction hχ1).continuous.comp
          (continuous_const.add (continuous_ofReal.mul continuous_const))).continuousOn
    have hside4 : ContinuousOn (fun y : ℝ => logDeriv Λ ((z0.re : ℂ) + y * I)) (Set.Icc (-T) T) := by
      refine ContinuousOn.div ?_ ?_ (fun y hy => by
        exact hsides.2.2.2 y (by rw [hzim, hwim, Set.uIcc_of_le (by linarith)]; exact hy))
      · exact (hΛ_ana.deriv.continuousOn.comp
          (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn fun _ _ => Set.mem_univ _)
      · exact ((DirichletCharacter.differentiable_completedLFunction hχ1).continuous.comp
          (continuous_const.add (continuous_ofReal.mul continuous_const))).continuousOn
    have hi1 : IntervalIntegrable (fun x : ℝ => logDeriv Λ ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
        volume (-1 / 4 : ℝ) (5 / 4 : ℝ) := by
      simpa [hzim] using hside1.intervalIntegrable_of_Icc (by norm_num)
    have hi2 : IntervalIntegrable (fun x : ℝ => logDeriv Λ ((x : ℂ) + ((T : ℝ) : ℂ) * I))
        volume (-1 / 4 : ℝ) (5 / 4 : ℝ) := by
      simpa [hwim] using hside2.intervalIntegrable_of_Icc (by norm_num)
    have hi3 : IntervalIntegrable (fun y : ℝ => logDeriv Λ (((5 / 4 : ℝ) : ℂ) + y * I))
        volume (-T) T := by
      simpa [hwre] using hside3.intervalIntegrable_of_Icc (by linarith)
    have hi4 : IntervalIntegrable (fun y : ℝ => logDeriv Λ (((-1 / 4 : ℝ) : ℂ) + y * I))
        volume (-T) T := by
      simpa [hzre] using hside4.intervalIntegrable_of_Icc (by linarith)
    unfold rectInt
    rw [hzre, hwre, hzim, hwim]
    rw [Complex.sub_im, Complex.add_im, Complex.sub_im,
      ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hi1,
      ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hi2,
      smul_eq_mul, smul_eq_mul,
      show ∀ c : ℂ, (I * c).im = c.re from fun c => by simp,
      show ∀ c : ℂ, (I * c).im = c.re from fun c => by simp,
      ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hi3,
      ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hi4]
    simp only [Complex.imCLM_apply, Complex.reCLM_apply]
    have hc1 : (∫ x in (-1 / 4 : ℝ)..(5 / 4 : ℝ), (logDeriv Λ ((x : ℂ) + ((-T : ℝ) : ℂ) * I)).im) =
        ∫ x in (-1 / 4 : ℝ)..(5 / 4 : ℝ), (logDeriv Λ ((x : ℂ) - T * I)).im :=
      intervalIntegral.integral_congr fun x _ => by
        rw [show (x : ℂ) + ((-T : ℝ) : ℂ) * I = (x : ℂ) - T * I by push_cast; ring]
    have hc3 : (∫ y in (-T)..T, (logDeriv Λ (((5 / 4 : ℝ) : ℂ) + y * I)).re) =
        ∫ y in (-T)..T, (logDeriv Λ ((5 / 4 : ℂ) + y * I)).re :=
      intervalIntegral.integral_congr fun y _ => by
        rw [show (((5 / 4 : ℝ) : ℂ) + y * I) = (5 / 4 : ℂ) + y * I by push_cast; ring]
    have hc4 : (∫ y in (-T)..T, (logDeriv Λ (((-1 / 4 : ℝ) : ℂ) + y * I)).re) =
        ∫ y in (-T)..T, (logDeriv Λ (-(1 / 4 : ℂ) + y * I)).re :=
      intervalIntegral.integral_congr fun y _ => by
        rw [show (((-1 / 4 : ℝ) : ℂ) + y * I) = -(1 / 4 : ℂ) + y * I by push_cast; ring]
    rw [hc1, hc3, hc4]
  -- Left edge via FE + conj symmetry
  have hleft_eq : (∫ y in (-T)..T, (logDeriv Λ (-(1 / 4 : ℂ) + y * I)).re) =
      -2 * T * Real.log q - ∫ y in (-T)..T, (logDeriv Λ ((5 / 4 : ℂ) + y * I)).re := by
    have hpt : ∀ y : ℝ, (logDeriv Λ (-(1 / 4 : ℂ) + y * I)).re =
        -Real.log q - (logDeriv Λ ((5 / 4 : ℂ) + y * I)).re := by
      intro y
      have h1_eq : 1 - (-(1 / 4 : ℂ) + y * I) = conj ((5 / 4 : ℂ) + y * I) := by
        apply Complex.ext <;> simp [map_ofNat] <;> norm_num
      have hnz : Λ' (1 - (-(1 / 4 : ℂ) + y * I)) ≠ 0 :=
        DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ⁻¹ (.inl hχ1') (by simp)
      rw [logDeriv_completedLFunction_one_sub hχ hχ1 hnz, h1_eq,
        logDeriv_completedLFunction_conj χ⁻¹ hχ1' ((5 / 4 : ℂ) + y * I), inv_inv]
      simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.conj_re]
      rfl
    simp_rw [hpt]
    have hintR : IntervalIntegrable (fun y : ℝ => (logDeriv Λ ((5 / 4 : ℂ) + y * I)).re) volume (-T) T := by
      refine (ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_)
      refine Complex.continuous_re.comp_continuousOn ?_
      refine ContinuousOn.div ?_ ?_ fun y _ =>
        DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by simp; norm_num)
      · exact (hΛ_ana.deriv.continuousOn.comp
          (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn fun _ _ => Set.mem_univ _)
      · exact ((DirichletCharacter.differentiable_completedLFunction hχ1).continuous.comp
          (continuous_const.add (continuous_ofReal.mul continuous_const))).continuousOn
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) hintR,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  -- Horizontal edges via conj + FE symmetry
  have hL_chi : ∀ σ : ℝ, L ((σ : ℂ) + T * I) ≠ 0 :=
    LFunction_horizontal_ne_zero hχ hχ1 hT0 hgood
  have hL_inv : ∀ σ : ℝ, L' ((σ : ℂ) + T * I) ≠ 0 :=
    LFunction_horizontal_ne_zero hχ.inv hχ1' hT0 (dirGoodHeight_inv hχ1 hgood)
  have hΛ_chi : ∀ σ : ℝ, Λ ((σ : ℂ) + T * I) ≠ 0 := by
    intro σ
    by_cases h1 : 1 ≤ σ
    · exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by simp; exact h1)
    · by_cases h0 : σ ≤ 0
      · exact completedLFunction_ne_zero_of_re_le_zero hχ hχ1 (by simp; exact h0)
      · push Not at h0 h1
        have hs0 : (σ : ℂ) + T * I ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        have := hL_chi σ
        change DirichletCharacter.LFunction χ ((σ : ℂ) + T * I) ≠ 0 at this
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ _ (.inl hs0)] at this
        exact left_ne_zero_of_mul this
  have hΛ_inv : ∀ σ : ℝ, Λ' ((σ : ℂ) + T * I) ≠ 0 := by
    intro σ
    by_cases h1 : 1 ≤ σ
    · exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ⁻¹ (.inl hχ1') (by simp; exact h1)
    · by_cases h0 : σ ≤ 0
      · exact completedLFunction_ne_zero_of_re_le_zero hχ.inv hχ1' (by simp; exact h0)
      · push Not at h0 h1
        have hs0 : (σ : ℂ) + T * I ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        have := hL_inv σ
        change DirichletCharacter.LFunction χ⁻¹ ((σ : ℂ) + T * I) ≠ 0 at this
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ _ (.inl hs0)] at this
        exact left_ne_zero_of_mul this
  have hcont_Λ : ∀ (χ0 : DirichletCharacter ℂ q), χ0 ≠ 1 →
      (∀ σ : ℝ, DirichletCharacter.completedLFunction χ0 ((σ : ℂ) + T * I) ≠ 0) →
      Continuous (fun σ : ℝ => (logDeriv (DirichletCharacter.completedLFunction χ0) ((σ : ℂ) + T * I)).im) := by
    intro χ0 h10 hnz
    have hana0 : AnalyticOnNhd ℂ (DirichletCharacter.completedLFunction χ0) Set.univ := fun z _ =>
      (DirichletCharacter.differentiable_completedLFunction h10).analyticAt z
    refine Complex.continuous_im.comp (Continuous.div ?_ ?_ hnz)
    · exact (hana0.deriv.continuousOn.comp_continuous
        (Complex.continuous_ofReal.add continuous_const) fun _ => Set.mem_univ _)
    · exact (DirichletCharacter.differentiable_completedLFunction h10).continuous.comp
        (Complex.continuous_ofReal.add continuous_const)
  have hcont_Λc := hcont_Λ χ hχ1 hΛ_chi
  have hcont_Λi := hcont_Λ χ⁻¹ hχ1' hΛ_inv
  have hbot_eq : (∫ x in (-1 / 4 : ℝ)..(5 / 4 : ℝ), (logDeriv Λ ((x : ℂ) - T * I)).im) =
      -∫ x in (-1 / 4 : ℝ)..(5 / 4 : ℝ), (logDeriv Λ' ((x : ℂ) + T * I)).im := by
    have hpt : ∀ x : ℝ, (logDeriv Λ ((x : ℂ) - T * I)).im =
        -(logDeriv Λ' ((x : ℂ) + T * I)).im := by
      intro x
      have hc : (x : ℂ) - T * I = conj ((x : ℂ) + T * I) := by
        apply Complex.ext <;> simp
      rw [hc, logDeriv_completedLFunction_conj χ hχ1 ((x : ℂ) + T * I), Complex.conj_im]
    simp_rw [hpt, intervalIntegral.integral_neg]
  have hsymm_Λ : ∀ (χ0 : DirichletCharacter ℂ q), χ0.IsPrimitive → χ0 ≠ 1 →
      (∀ σ : ℝ, DirichletCharacter.completedLFunction χ0 ((σ : ℂ) + T * I) ≠ 0) →
      (∫ x in (-1 / 4 : ℝ)..(5 / 4 : ℝ),
        (logDeriv (DirichletCharacter.completedLFunction χ0) ((x : ℂ) + T * I)).im) =
      2 * ∫ x in (1 / 2 : ℝ)..(5 / 4 : ℝ),
        (logDeriv (DirichletCharacter.completedLFunction χ0) ((x : ℂ) + T * I)).im := by
    intro χ0 hχ0 h10 hnz0
    have hcont0 := hcont_Λ χ0 h10 hnz0
    have hsplit : (∫ x in (-1 / 4 : ℝ)..(5 / 4 : ℝ),
        (logDeriv (DirichletCharacter.completedLFunction χ0) ((x : ℂ) + T * I)).im) =
        (∫ x in (-1 / 4 : ℝ)..(1 / 2 : ℝ),
          (logDeriv (DirichletCharacter.completedLFunction χ0) ((x : ℂ) + T * I)).im) +
        (∫ x in (1 / 2 : ℝ)..(5 / 4 : ℝ),
          (logDeriv (DirichletCharacter.completedLFunction χ0) ((x : ℂ) + T * I)).im) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont0.intervalIntegrable (-1 / 4) (1 / 2))
        (hcont0.intervalIntegrable (1 / 2) (5 / 4))).symm
    have hpt_refl : ∀ x : ℝ,
        (logDeriv (DirichletCharacter.completedLFunction χ0) ((x : ℂ) + T * I)).im =
        (logDeriv (DirichletCharacter.completedLFunction χ0) (((1 - x : ℝ) : ℂ) + T * I)).im := by
      intro x
      have h10' : χ0⁻¹ ≠ 1 := fun h => h10 (by simpa using congrArg Inv.inv h)
      have hc : 1 - ((x : ℂ) + T * I) = conj (((1 - x : ℝ) : ℂ) + T * I) := by
        apply Complex.ext <;> simp
      have hnz' : DirichletCharacter.completedLFunction χ0⁻¹ (1 - ((x : ℂ) + T * I)) ≠ 0 := by
        rw [hc, DirichletBasics.completedLFunction_conj χ0⁻¹ h10' (((1 - x : ℝ) : ℂ) + T * I), inv_inv]
        exact (map_ne_zero _).mpr (hnz0 (1 - x))
      rw [logDeriv_completedLFunction_one_sub hχ0 h10 hnz', hc,
        logDeriv_completedLFunction_conj χ0⁻¹ h10' (((1 - x : ℝ) : ℂ) + T * I), inv_inv]
      simp only [Complex.sub_im, Complex.neg_im, Complex.ofReal_im, Complex.conj_im]
      ring
    have hleft_half : (∫ x in (-1 / 4 : ℝ)..(1 / 2 : ℝ),
        (logDeriv (DirichletCharacter.completedLFunction χ0) ((x : ℂ) + T * I)).im) =
        ∫ u in (1 / 2 : ℝ)..(5 / 4 : ℝ),
          (logDeriv (DirichletCharacter.completedLFunction χ0) ((u : ℂ) + T * I)).im := by
      rw [show (∫ x in (-1 / 4 : ℝ)..(1 / 2 : ℝ),
          (logDeriv (DirichletCharacter.completedLFunction χ0) ((x : ℂ) + T * I)).im) =
          ∫ x in (-1 / 4 : ℝ)..(1 / 2 : ℝ),
          (logDeriv (DirichletCharacter.completedLFunction χ0) (((1 - x : ℝ) : ℂ) + T * I)).im from
        intervalIntegral.integral_congr fun x _ => hpt_refl x]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => (logDeriv (DirichletCharacter.completedLFunction χ0) ((u : ℂ) + T * I)).im)
        (a := (-1 / 4 : ℝ)) (b := (1 / 2 : ℝ)) 1
      rw [show (1 : ℝ) - (1 / 2 : ℝ) = 1 / 2 by ring,
        show (1 : ℝ) - (-1 / 4 : ℝ) = 5 / 4 by ring] at hsub
      exact hsub
    rw [hsplit, hleft_half, two_mul]
  -- Split logDeriv Λ on vertical line Re = 5/4 and horizontal segment [1/2, 5/4]
  have hdig_conj : ∀ {w : ℂ}, 0 < w.re → (Complex.digamma (conj w)).re = (Complex.digamma w).re := by
    intro w hw
    have hw' : 0 < (conj w).re := by simpa using hw
    have hd : Complex.digamma (conj w) = conj (Complex.digamma w) := by
      rw [GammaSolution.digamma_eq_gaussSum hw', GammaSolution.digamma_eq_gaussSum hw,
        GammaSolution.gaussSum, GammaSolution.gaussSum, map_add, map_neg, Complex.conj_ofReal,
        Complex.conj_tsum]
      congr 1
      refine tsum_congr fun k => ?_
      simp only [GammaSolution.gaussTerm, map_sub, map_inv₀, map_add, map_one, Complex.conj_natCast]
    rw [hd, Complex.conj_re]
  -- Evaluate vertical integral on Re = 5/4
  have h54_re : ∀ y : ℝ, 0 < ((5 / 4 : ℂ) + y * I).re := fun _ => by simp
  have hL_54_cont : Continuous (fun y : ℝ => logDeriv L ((5 / 4 : ℂ) + y * I)) := by
    refine Continuous.div ?_ ?_ (DirichletBasics.LFunction_anchor_ne_zero χ)
    · exact (hL_ana.deriv.continuousOn.comp_continuous
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun _ => Set.mem_univ _)
    · exact (DirichletCharacter.differentiable_LFunction hχ1).continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  let a_re : ℝ := if χ.Even then 5 / 4 else 9 / 4
  have ha_re : 1 / 2 ≤ a_re := by dsimp [a_re]; split_ifs <;> norm_num
  have hdig_cont_y : Continuous (fun y : ℝ => (Complex.digamma (((a_re : ℂ) + y * I) / 2)).re) := by
    refine Complex.continuous_re.comp (GammaSolution.analyticOnNhd_digamma.continuousOn.comp_continuous
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).div_const 2) fun y => ?_)
    rw [GammaSolution.mem_rightHalfPlane_iff]
    dsimp [a_re]; split_ifs <;> simp [Complex.div_ofNat_re] <;> norm_num
  have hdig_even_y : (∫ y in (-T)..T, (Complex.digamma (((a_re : ℂ) + y * I) / 2)).re) =
      2 * ∫ y in (0 : ℝ)..T, (Complex.digamma (((a_re : ℂ) + y * I) / 2)).re := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hdig_cont_y.intervalIntegrable (-T) 0) (hdig_cont_y.intervalIntegrable 0 T)).symm
    have h2 : (∫ y in (-T)..(0 : ℝ), (Complex.digamma (((a_re : ℂ) + y * I) / 2)).re) =
        ∫ y in (0 : ℝ)..T, (Complex.digamma (((a_re : ℂ) + y * I) / 2)).re := by
      have hc := intervalIntegral.integral_comp_neg
        (fun y : ℝ => (Complex.digamma (((a_re : ℂ) + y * I) / 2)).re) (a := (0 : ℝ)) (b := T)
      rw [neg_zero] at hc
      refine hc.symm.trans (intervalIntegral.integral_congr fun y _ => ?_)
      have hcw : ((a_re : ℂ) + ((-y : ℝ) : ℂ) * I) / 2 = conj (((a_re : ℂ) + (y : ℂ) * I) / 2) := by
        rw [map_div₀, map_add, map_mul, Complex.conj_I, map_ofNat, Complex.conj_ofReal,
          Complex.conj_ofReal]
        push_cast
        ring
      rw [hcw]
      exact hdig_conj (by dsimp [a_re]; split_ifs <;> simp [Complex.div_ofNat_re] <;> norm_num)
    rw [h1, h2, two_mul]
  have hvert_split : (∫ y in (-T)..T, (logDeriv Λ ((5 / 4 : ℂ) + y * I)).re) =
      (∫ y in (-T)..T, (logDeriv L ((5 / 4 : ℂ) + y * I)).re) -
      T * Real.log Real.pi +
      (∫ y in (0 : ℝ)..T, (Complex.digamma (((a_re : ℂ) + y * I) / 2)).re) := by
    have hpt : ∀ y : ℝ, (logDeriv Λ ((5 / 4 : ℂ) + y * I)).re =
        (logDeriv L ((5 / 4 : ℂ) + y * I)).re - (1 / 2) * Real.log Real.pi +
        (1 / 2) * (Complex.digamma (((a_re : ℂ) + y * I) / 2)).re := by
      intro y
      rw [logDeriv_completed_eq_add_of_re_pos χ hχ1 (h54_re y) (DirichletBasics.LFunction_anchor_ne_zero χ y),
        logDeriv_gammaFactor_of_re_pos χ (h54_re y)]
      have harg_eq : (if χ.Even then ((5 / 4 : ℂ) + y * I) / 2 else (((5 / 4 : ℂ) + y * I) + 1) / 2) =
          ((a_re : ℂ) + y * I) / 2 := by
        dsimp [a_re]; split_ifs
        · push_cast; rfl
        · push_cast; ring
      rw [harg_eq]
      simp [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re]
      ring
    simp_rw [hpt]
    have hiL : IntervalIntegrable (fun y : ℝ => (logDeriv L ((5 / 4 : ℂ) + y * I)).re) volume (-T) T :=
      (Complex.continuous_re.comp hL_54_cont).intervalIntegrable (-T) T
    have hic : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ) * Real.log Real.pi) volume (-T) T :=
      continuous_const.intervalIntegrable _ _
    have hid := hdig_cont_y.intervalIntegrable (-T) T (μ := volume)
    rw [intervalIntegral.integral_add (hiL.sub hic) (hid.const_mul _),
      intervalIntegral.integral_sub hiL hic, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, hdig_even_y, smul_eq_mul]
    ring
  have hdig_rect := TernaryGoldbach.RSBounds.BacklundGammaPhase.digamma_rectangle ha_re T
  have hhor_split : ∀ (χ0 : DirichletCharacter ℂ q), χ0 ≠ 1 →
      (∀ σ : ℝ, DirichletCharacter.LFunction χ0 ((σ : ℂ) + T * I) ≠ 0) →
      (∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ),
        (logDeriv (DirichletCharacter.completedLFunction χ0) ((σ : ℂ) + T * I)).im) =
      (∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ),
        (logDeriv (DirichletCharacter.LFunction χ0) ((σ : ℂ) + T * I)).im) +
      (1 / 2) * ∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ),
        (Complex.digamma (if χ0.Even then ((σ : ℂ) + T * I) / 2
          else (((σ : ℂ) + T * I) + 1) / 2)).im := by
    intro χ0 h10 hL0
    have hana0 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ0) Set.univ := fun z _ =>
      (DirichletCharacter.differentiable_LFunction h10).analyticAt z
    have hpt : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 4),
        (logDeriv (DirichletCharacter.completedLFunction χ0) ((σ : ℂ) + T * I)).im =
        (logDeriv (DirichletCharacter.LFunction χ0) ((σ : ℂ) + T * I)).im +
        (1 / 2) * (Complex.digamma (if χ0.Even then ((σ : ℂ) + T * I) / 2
          else (((σ : ℂ) + T * I) + 1) / 2)).im := by
      intro σ hσ
      have hre : 0 < ((σ : ℂ) + T * I).re := by simp; linarith [hσ.1]
      rw [logDeriv_completed_eq_add_of_re_pos χ0 h10 hre (hL0 σ),
        logDeriv_gammaFactor_of_re_pos χ0 hre]
      simp [Complex.add_im, Complex.neg_im, Complex.mul_im]
    have hcongr : (∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ),
        (logDeriv (DirichletCharacter.completedLFunction χ0) ((σ : ℂ) + T * I)).im) =
        ∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ),
        ((logDeriv (DirichletCharacter.LFunction χ0) ((σ : ℂ) + T * I)).im +
        (1 / 2) * (Complex.digamma (if χ0.Even then ((σ : ℂ) + T * I) / 2
          else (((σ : ℂ) + T * I) + 1) / 2)).im) :=
      intervalIntegral.integral_congr fun σ hσ =>
        hpt σ (by rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 4)] at hσ; exact hσ)
    rw [hcongr]
    have hiL : ContinuousOn (fun σ : ℝ =>
        (logDeriv (DirichletCharacter.LFunction χ0) ((σ : ℂ) + T * I)).im) (Set.Icc (1 / 2) (5 / 4)) := by
      refine Complex.continuous_im.comp_continuousOn (ContinuousOn.div ?_ ?_ fun σ _ => hL0 σ)
      · exact (hana0.deriv.continuousOn.comp
          (continuous_ofReal.add continuous_const).continuousOn fun _ _ => Set.mem_univ _)
      · exact (DirichletCharacter.differentiable_LFunction h10).continuous.comp_continuousOn
          (continuous_ofReal.add continuous_const).continuousOn
    have hiD : ContinuousOn (fun σ : ℝ =>
        (Complex.digamma (if χ0.Even then ((σ : ℂ) + T * I) / 2
          else (((σ : ℂ) + T * I) + 1) / 2)).im) (Set.Icc (1 / 2) (5 / 4)) := by
      split_ifs
      · exact Complex.continuous_im.comp_continuousOn
          (GammaSolution.analyticOnNhd_digamma.continuousOn.comp
            ((continuous_ofReal.add continuous_const).div_const 2).continuousOn fun σ hσ => by
              rw [GammaSolution.mem_rightHalfPlane_iff]; simp [Complex.div_ofNat_re]; linarith [hσ.1])
      · exact Complex.continuous_im.comp_continuousOn
          (GammaSolution.analyticOnNhd_digamma.continuousOn.comp
            (((continuous_ofReal.add continuous_const).add continuous_const).div_const 2).continuousOn
              fun σ hσ => by
                rw [GammaSolution.mem_rightHalfPlane_iff]; simp [Complex.div_ofNat_re]; linarith [hσ.1])
    rw [intervalIntegral.integral_add (hiL.intervalIntegrable_of_Icc (by norm_num))
        ((hiD.const_mul _).intervalIntegrable_of_Icc (by norm_num)),
      intervalIntegral.integral_const_mul]
  have hhor_c := hhor_split χ hχ1 hL_chi
  have hhor_i := hhor_split χ⁻¹ hχ1' hL_inv
  have hev_eq : χ⁻¹.Even ↔ χ.Even := DirichletBasics.even_inv_iff χ
  have hrect_full : (rectInt (logDeriv Λ) z0 w0).im / (2 * Real.pi) =
      (T / Real.pi) * Real.log (q / Real.pi) +
      (1 / Real.pi) * (∫ y in (-T)..T, (logDeriv L ((5 / 4 : ℂ) + y * I)).re) -
      (1 / Real.pi) * (∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ), (logDeriv L ((σ : ℂ) + T * I)).im) -
      (1 / Real.pi) * (∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ), (logDeriv L' ((σ : ℂ) + T * I)).im) +
      (2 * TernaryGoldbach.RSBounds.BacklundGammaPhase.phaseIntegral T / Real.pi +
        if χ.Even then 0 else
        (1 / Real.pi) * ∫ σ in (1 / 2 : ℝ)..(3 / 2), (Complex.digamma (((σ : ℂ) + T * I) / 2)).im) := by
    rw [hrect_im, hleft_eq, hbot_eq, hsymm_Λ χ hχ hχ1 hΛ_chi, hsymm_Λ χ⁻¹ hχ.inv hχ1' hΛ_inv,
      hvert_split, hhor_c, hhor_i]
    simp only [hev_eq]
    by_cases hev : χ.Even
    · simp only [hev, ↓reduceIte]
      have hare : a_re = 5 / 4 := by dsimp [a_re]; simp [hev]
      simp only [hare, Complex.ofReal_div, Complex.ofReal_ofNat]
      rw [hare] at hdig_rect
      push_cast at hdig_rect
      have hrect54 : ∫ t in (0 : ℝ)..T, (Complex.digamma (((5 / 4 : ℂ) + t * I) / 2)).re =
          2 * TernaryGoldbach.RSBounds.BacklundGammaPhase.phaseIntegral T +
          ∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ), (Complex.digamma (((σ : ℂ) + T * I) / 2)).im := by
        linarith
      rw [hrect54, show Real.log (q / Real.pi) = Real.log q - Real.log Real.pi from
        Real.log_div hq0.ne' hp.ne']
      field_simp [hp.ne']
      ring
    · simp only [hev, ↓reduceIte]
      have hare : a_re = 9 / 4 := by dsimp [a_re]; simp [hev]
      simp only [hare, Complex.ofReal_div, Complex.ofReal_ofNat]
      rw [hare] at hdig_rect
      push_cast at hdig_rect
      have hrect94 : ∫ t in (0 : ℝ)..T, (Complex.digamma (((9 / 4 : ℂ) + t * I) / 2)).re =
          2 * TernaryGoldbach.RSBounds.BacklundGammaPhase.phaseIntegral T +
          ∫ σ in (1 / 2 : ℝ)..(9 / 4 : ℝ), (Complex.digamma (((σ : ℂ) + T * I) / 2)).im := by
        linarith
      have hshift_int : (∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ),
          (Complex.digamma ((((σ : ℂ) + T * I) + 1) / 2)).im) =
          ∫ u in (3 / 2 : ℝ)..(9 / 4 : ℝ), (Complex.digamma (((u : ℂ) + T * I) / 2)).im := by
        have hcomp := intervalIntegral.integral_comp_add_right
          (fun u : ℝ => (Complex.digamma (((u : ℂ) + T * I) / 2)).im) (1 : ℝ)
          (a := (1 / 2 : ℝ)) (b := (5 / 4 : ℝ))
        convert hcomp using 2
        · ext σ; congr 2; push_cast; ring
        · norm_num
        · norm_num
      have hdig_im_contOn : ContinuousOn
          (fun σ : ℝ => (Complex.digamma (((σ : ℂ) + T * I) / 2)).im) (Set.Icc (1 / 2) (9 / 4)) := by
        refine Complex.continuous_im.comp_continuousOn
          (GammaSolution.analyticOnNhd_digamma.continuousOn.comp
            ((continuous_ofReal.add continuous_const).div_const 2).continuousOn fun σ hσ => ?_)
        rw [GammaSolution.mem_rightHalfPlane_iff]
        simp [Complex.div_ofNat_re]
        linarith [hσ.1]
      have hsplit94 : (∫ σ in (1 / 2 : ℝ)..(9 / 4 : ℝ), (Complex.digamma (((σ : ℂ) + T * I) / 2)).im) =
          (∫ σ in (1 / 2 : ℝ)..(3 / 2 : ℝ), (Complex.digamma (((σ : ℂ) + T * I) / 2)).im) +
          (∫ σ in (3 / 2 : ℝ)..(9 / 4 : ℝ), (Complex.digamma (((σ : ℂ) + T * I) / 2)).im) :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((hdig_im_contOn.mono (Set.Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc (by norm_num))
          ((hdig_im_contOn.mono (Set.Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc (by norm_num))).symm
      rw [hrect94, hsplit94, hshift_int, show Real.log (q / Real.pi) = Real.log q - Real.log Real.pi from
        Real.log_div hq0.ne' hp.ne']
      field_simp [hp.ne']
      ring
  exact ⟨hcount_eq, hrect_full⟩

theorem symmetric_count_eq {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {T : ℝ} (hT : 2 ≤ T)
    (hgood : dirGoodHeight χ T) :
    ((∑ ρ ∈ dirZeros χ T, analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) = (rectInt (logDeriv (DirichletCharacter.completedLFunction χ))
        (-(1/4:ℂ)-T*I) ((5/4:ℂ)+T*I)).im/(2*Real.pi) :=
  (symmetric_count_identities hq hχ hT hgood).1

open Classical in
theorem symmetric_count_decomposition {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {T : ℝ} (hT : 2 ≤ T)
    (hgood : dirGoodHeight χ T) :
    ((∑ ρ ∈ dirZeros χ T, analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) =
      (T / Real.pi) * Real.log (q / Real.pi) +
      (1 / Real.pi) * (∫ y in (-T)..T, (logDeriv (DirichletCharacter.LFunction χ) ((5 / 4 : ℂ) + y * I)).re) -
      (1 / Real.pi) * (∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ), (logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + T * I)).im) -
      (1 / Real.pi) * (∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ), (logDeriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + T * I)).im) +
      (2 * TernaryGoldbach.RSBounds.BacklundGammaPhase.phaseIntegral T / Real.pi +
        if χ.Even then 0 else
        (1 / Real.pi) * ∫ σ in (1 / 2 : ℝ)..(3 / 2), (Complex.digamma (((σ : ℂ) + T * I) / 2)).im) := by
  obtain ⟨hcount, hrect⟩ := symmetric_count_identities hq hχ hT hgood
  exact hcount.trans hrect


theorem right_vertical (t : ℝ) :
    0 < (Zero1.chi.LFunction ((5/4:ℂ)+t*I)).re :=
  DirichletBasics.re_LFunction_anchor_pos Zero1.chi t

end F8Direct.ExactCount
