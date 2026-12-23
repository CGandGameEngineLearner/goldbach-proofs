import Conjectures.CenterManuscripts.FujiiOriginalFailure.LandauConverseEuler
import Conjectures.CenterManuscripts.FujiiOriginalFailure.LandauConverseStable
import Conjectures.CenterManuscripts.FujiiOriginalFailure.ExponentialMellin
import Mathlib.Probability.Moments.ComplexMGF

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex Set MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Fujii.IntroProgress
open Landau

private def heat (a t : ℝ) : ℝ :=
  ∑' p : Nat.Primes, primeCoeff p.val * expKernel a ((p.val : ℝ) * t)

private lemma heat_eq (a t : ℝ) : heat a t = expRace a (1/t) := by
  unfold expRace race
  simp only [div_div_eq_mul_div, div_one]
  unfold heat
  apply tsum_subtype_eq_of_support_subset (s := {n : ℕ | n.Prime}) (f := fun n : ℕ ↦ primeCoeff n * expKernel a (n*t))
  intro n hn
  by_contra hp
  exact hn (by simp [primeCoeff, show ¬n.Prime from hp])

private lemma heat_measurable (a : ℝ) : Measurable (heat a) :=
  Measurable.tsum fun p ↦ by unfold expKernel; fun_prop

private lemma kernel_pos (a t : ℝ) : 0 < expKernel a t := Real.exp_pos _


private lemma heat_upper {a M : ℝ} (ha : 0 < a) (hu : ∀ X > 0, expRace a X ≤ M) :
    ∃ C : ℝ, ∀ t > 0, heat a t ≤ C * expKernel a t := by
  let b (p : Nat.Primes) : ℝ := expKernel a p.val * Real.exp 1
  have hs₀ : Summable (fun n : ℕ ↦ expKernel a n) := by
    simpa only [expKernel, pow_zero, one_mul, neg_one_mul] using
      (expRace_moment_summable ha 0 (show (0 : ℝ) < 1 by norm_num))
  have hb : Summable b := (hs₀.comp_injective Subtype.val_injective).mul_right _
  refine ⟨max (∑' p, b p) (max M 0 * Real.exp 1), fun t ht ↦ ?_⟩
  by_cases h : 1 ≤ t
  · have hdom (p : Nat.Primes) : ‖primeCoeff p.val * expKernel a ((p.val : ℝ)*t)‖ ≤
        b p * expKernel a t := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (kernel_pos _ _).le]
      calc
        _ ≤ expKernel a ((p.val : ℝ)*t) :=
          mul_le_of_le_one_left (kernel_pos _ _).le (abs_primeCoeff_le _)
        _ ≤ _ := by
          dsimp only [b, expKernel]
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.mul_rpow (by positivity) ht.le]
          have hn := Real.one_le_rpow (show 1 ≤ (p.val : ℝ) by exact_mod_cast p.prop.one_le) ha.le
          nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr (Real.one_le_rpow h ha.le))]
    calc
      heat a t ≤ ∑' p, b p * expKernel a t :=
        (((hb.mul_right _).of_norm_bounded hdom).tsum_le_tsum
          (fun p ↦ (le_abs_self _).trans (hdom p)) (hb.mul_right _))
      _ ≤ _ := by
        rw [tsum_mul_right]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (kernel_pos _ _).le
  · calc
      heat a t ≤ max M 0 := (heat_eq a t ▸ hu _ (by positivity)).trans (le_max_left _ _)
      _ ≤ max M 0 * (Real.exp 1 * expKernel a t) := by
        apply le_mul_of_one_le_right (le_max_right _ _)
        rw [expKernel, ← Real.exp_add, Real.one_le_exp_iff]
        linarith [Real.rpow_le_one ht.le (le_of_not_ge h) ha.le]
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (kernel_pos _ _).le


theorem expRace_hasMellin {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun t : ℝ ↦ (expRace a (1/t) : ℂ)) s (Gamma (s/a)/a * primeSeries s) := by
  let K (t : ℝ) : ℂ := expKernel a t
  let F (p : Nat.Primes) (t : ℝ) : ℂ :=
    (t : ℂ)^(s-1) * ((primeCoeff p.val : ℂ) * K ((p.val : ℝ)*t))
  let ν := volume.restrict (Ioi (0 : ℝ))
  have hpos (p : Nat.Primes) : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
  have hK : MellinConvergent K s := expKernel_mellinConvergent ha (zero_lt_one.trans hs)
  have hF (p : Nat.Primes) : Integrable (F p) ν :=
    ((MellinConvergent.comp_mul_left (f := K) (s := s) (hpos p)).mpr hK).const_smul
      (primeCoeff p.val : ℂ)
  let f (u : ℝ) := u^(s.re-1) * expKernel a u
  have hnorm (p : Nat.Primes) : ∫ t, ‖F p t‖ ∂ν =
      (|primeCoeff p.val| * (p.val : ℝ)^(-s.re)) * ∫ t, f t ∂ν := by
    let q : ℝ := p.val
    have hq : 0 < q := hpos p
    have he (t : ℝ) (ht : 0 < t) : ‖F p t‖ =
        (|primeCoeff p.val| / q^(s.re-1)) * f (q*t) := by
      simp only [F, K, f, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (kernel_pos _ _),
        norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, Real.mul_rpow hq.le ht.le]
      change _ = _ * (_ * expKernel a ((p.val : ℝ)*t))
      field_simp [(Real.rpow_pos_of_pos hq (s.re-1)).ne']
    change (∫ t in Ioi 0, ‖F p t‖) = _
    rw [setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) (fun t ht ↦ he t ht), integral_const_mul,
      integral_comp_mul_left_Ioi f 0 hq, mul_zero, smul_eq_mul]
    change _ = (|primeCoeff p.val| * q^(-s.re)) * ∫ t in Ioi 0, f t
    rw [Real.rpow_sub hq, Real.rpow_one, Real.rpow_neg hq.le]
    field_simp [hq.ne', (Real.rpow_pos_of_pos hq s.re).ne']
  have hsum : Summable (fun p : Nat.Primes ↦ ∫ t, ‖F p t‖ ∂ν) := by
    simp_rw [hnorm]
    apply Summable.mul_right
    apply ((Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).comp_injective
      Subtype.val_injective).of_norm_bounded
    intro p
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
    exact mul_le_of_le_one_left (by positivity) (abs_primeCoeff_le _)
  have hpoint (t : ℝ) : (∑' p, F p t) = (t : ℂ)^(s-1) * (heat a t : ℂ) := by
    simp only [F, K, heat, Complex.ofReal_tsum, ofReal_mul, tsum_mul_left]
  have hInt : Integrable (fun t ↦ ∑' p, F p t) ν := by
    refine ⟨AEStronglyMeasurable.tsum (fun p ↦ (hF p).1), ?_⟩
    calc
      ∫⁻ t, ‖∑' p, F p t‖ₑ ∂ν ≤ ∫⁻ t, ∑' p, ‖F p t‖ₑ ∂ν :=
        lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' p, ENNReal.ofReal (∫ t, ‖F p t‖ ∂ν) := by
        rw [lintegral_tsum (fun p ↦ (hF p).1.eNorm)]
        exact tsum_congr fun p ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF p)).symm
      _ < ⊤ := hsum.tsum_ofReal_lt_top
  have hatom (p : Nat.Primes) : ∫ t, F p t ∂ν = Gamma (s/a)/a * primeAtom p s := by
    change mellin (fun t ↦ (primeCoeff p.val : ℂ) • K ((p.val : ℝ)*t)) s = _
    rw [mellin_const_smul, mellin_comp_mul_left K s (hpos p)]
    simp only [K, expKernel_mellin ha (zero_lt_one.trans hs), smul_eq_mul, primeAtom, ofReal_natCast]
    ring
  simp_rw [← heat_eq]
  constructor
  · exact hInt.congr (.of_forall hpoint)
  · change (∫ t, (t : ℂ)^(s-1) * (heat a t : ℂ) ∂ν) = _
    simp_rw [← hpoint]
    rw [← integral_tsum_of_summable_integral_norm hF hsum]
    simp only [hatom, primeSeries, tsum_mul_left]



theorem exists_expRace_mellin_measure {a M : ℝ} (ha : 0 < a)
    (hM : ∀ᶠ X in atTop, expRace a X ≤ M) :
    ∃ (C : ℝ) (μ : Measure ℝ), ∀ s : ℂ, 1 < s.re →
      s.re ∈ integrableExpSet Real.log μ ∧
      complexMGF Real.log μ s = Gamma (s/a)/a * (C - primeSeries s) := by
  obtain ⟨M',hu⟩ := expRace_bddAbove_of_eventually_le ha hM
  obtain ⟨C,hC⟩ := heat_upper ha hu
  let w (t : ℝ) := C * expKernel a t - heat a t
  let d (t : ℝ) := (w t / t).toNNReal
  have hk : Measurable (expKernel a) := by unfold expKernel; fun_prop
  have hwmeas : Measurable w := (measurable_const.mul hk).sub (heat_measurable a)
  have hd : Measurable d := (hwmeas.div measurable_id).real_toNNReal
  let μ := (volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ (d t : ENNReal)
  refine ⟨C, μ, fun s hs ↦ ?_⟩
  have he := expKernel_mellinConvergent ha (zero_lt_one.trans hs)
  have hpr := expRace_hasMellin ha hs
  simp_rw [← heat_eq] at hpr
  have hm := hasMellin_sub (hasMellin_const_smul he (C : ℂ)).1 hpr.1
  have hw : HasMellin (fun t ↦ (w t : ℂ)) s (Gamma (s/a)/a * (C-primeSeries s)) := by
    rw [(hasMellin_const_smul he (C : ℂ)).2, expKernel_mellin ha (zero_lt_one.trans hs),
      hpr.2, smul_eq_mul] at hm
    convert hm using 1
    · ext t; simp [w, smul_eq_mul]
    · ring
  have hi : (fun t : ℝ ↦ d t • exp (s * (Real.log t : ℂ))) =ᵐ[volume.restrict (Ioi 0)]
      fun t : ℝ ↦ (t:ℂ)^(s-1) • (w t:ℂ) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t (ht : 0 < t)
    have htn := ofReal_ne_zero.mpr ht.ne'
    rw [NNReal.smul_def, Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr (hC t ht)) ht.le),
      Complex.real_smul, smul_eq_mul, ofReal_div, cpow_sub _ _ htn, cpow_one, cpow_def_of_ne_zero htn,
      ← ofReal_log ht.le, mul_comm s, div_mul_eq_mul_div]; ring
  have hI : Integrable (fun t : ℝ ↦ exp (s * (Real.log t : ℂ))) μ :=
    (integrable_withDensity_iff_integrable_smul hd).mpr (hw.1.congr hi.symm)
  refine ⟨hI.norm.congr (by simp [norm_exp]), ?_⟩
  exact (integral_withDensity_eq_integral_smul hd _).trans ((integral_congr_ae hi).trans hw.2)

end Fujii.IntroProgress
