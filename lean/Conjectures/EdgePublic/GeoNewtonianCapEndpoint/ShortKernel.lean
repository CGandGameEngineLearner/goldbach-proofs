import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.RieszPosDef

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.RieszPosDef

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel

private abbrev Vec (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-! ### Section 1: Short kernel, smooth tail, Gaussian dyadic shells, and radial bounds -/

def shortK (s L r : ℝ) : ℝ :=
  (Real.Gamma (s / 2))⁻¹ * ∫ a in Set.Ioi (L ^ (-2 : ℝ)), Real.exp (-a * r ^ 2) * a ^ (s / 2 - 1)

def tailK (s L r : ℝ) : ℝ :=
  (Real.Gamma (s / 2))⁻¹ * ∫ a in Set.Ioo (0 : ℝ) (L ^ (-2 : ℝ)), Real.exp (-a * r ^ 2) * a ^ (s / 2 - 1)

def shellK (s a b r : ℝ) : ℝ :=
  (Real.Gamma (s / 2))⁻¹ * ∫ t in Set.Ioo a b, Real.exp (-t * r ^ 2) * t ^ (s / 2 - 1)

def shortKDeriv (s L r : ℝ) : ℝ :=
  -2 * r * (Real.Gamma (s / 2))⁻¹ * ∫ a in Set.Ioi (L ^ (-2 : ℝ)), Real.exp (-a * r ^ 2) * a ^ (s / 2)

def shortKDeriv2 (s L r : ℝ) : ℝ :=
  -2 * (Real.Gamma (s / 2))⁻¹ * (∫ a in Set.Ioi (L ^ (-2 : ℝ)), Real.exp (-a * r ^ 2) * a ^ (s / 2)) +
    4 * r ^ 2 * (Real.Gamma (s / 2))⁻¹ * (∫ a in Set.Ioi (L ^ (-2 : ℝ)), Real.exp (-a * r ^ 2) * a ^ (s / 2 + 1))

def shortKSq (s L w : ℝ) : ℝ :=
  (Real.Gamma (s / 2))⁻¹ * ∫ a in Set.Ioi (L ^ (-2 : ℝ)), Real.exp (-a * w) * a ^ (s / 2 - 1)

lemma rpow_neg_two_eq_inv_sq {L : ℝ} (hL : 0 < L) : L ^ (-2 : ℝ) = (L ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hL.le, rpow_natCast]

theorem shortK_add_tailK {s L r : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 0 < r) :
    shortK s L r + tailK s L r = r ^ (-s) := by
  unfold shortK tailK
  rw [← mul_add, add_comm, rpow_neg_eq_gamma_integral hs hr]; congr 1
  set c := L ^ (-2 : ℝ)
  have hc : 0 < c := rpow_pos_of_pos hL _
  have hint := integrableOn_exp_mul_rpow hs hr
  have hdisj : Disjoint (Ioo (0 : ℝ) c) (Ioi c) :=
    disjoint_left.mpr fun _ h1 h2 => not_lt_of_gt h1.2 h2
  rw [← setIntegral_union hdisj measurableSet_Ioi
    (hint.mono_set Ioo_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hc.le))]
  refine setIntegral_congr_set ?_
  have hdiff : (Ioo (0 : ℝ) c ∪ Ioi c : Set ℝ) = Ioi 0 \ {c} := by
    ext a; simp only [mem_union, mem_Ioo, mem_Ioi, Set.mem_sdiff, mem_singleton_iff]
    exact ⟨fun h => h.elim (fun ⟨h0, h1⟩ => ⟨h0, h1.ne⟩) (fun h1 => ⟨lt_trans hc h1, h1.ne'⟩),
      fun ⟨h0, hne⟩ => (lt_or_gt_of_ne hne).imp (fun h => ⟨h0, h⟩) id⟩
  rw [hdiff]
  exact sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton c))

theorem shortK_nonneg {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (r : ℝ) : 0 ≤ shortK s L r :=
  mul_nonneg (inv_nonneg.mpr (Gamma_pos_of_pos (half_pos hs)).le)
    (setIntegral_nonneg measurableSet_Ioi fun _ ha =>
      mul_nonneg (exp_pos _).le (rpow_nonneg (lt_trans (rpow_pos_of_pos hL _) ha).le _))

theorem tailK_nonneg {s L : ℝ} (hs : 0 < s) (_hL : 0 < L) (r : ℝ) : 0 ≤ tailK s L r :=
  mul_nonneg (inv_nonneg.mpr (Gamma_pos_of_pos (half_pos hs)).le)
    (setIntegral_nonneg measurableSet_Ioo fun _ ha => mul_nonneg (exp_pos _).le (rpow_nonneg ha.1.le _))

theorem shellK_nonneg {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (r : ℝ) : 0 ≤ shellK s a b r :=
  mul_nonneg (inv_nonneg.mpr (Gamma_pos_of_pos (half_pos hs)).le)
    (setIntegral_nonneg measurableSet_Ioo fun _ ht => mul_nonneg (exp_pos _).le (rpow_nonneg (le_trans ha ht.1.le) _))

theorem shortK_le_rpow {s L r : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 0 < r) :
    shortK s L r ≤ r ^ (-s) := by
  linarith [shortK_add_tailK hs hL hr, tailK_nonneg hs hL r]

lemma integral_Ioi_exp_mul_rpow_gauss_bound {p L w : ℝ} (hp : 0 < p) (hL : 0 < L) (hw : 0 < w) :
    ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * w) * a ^ (p - 1) ≤
      Gamma p * 2 ^ p * w ^ (-p) * exp (-w / (2 * L ^ 2)) := by
  have hc : 0 < L ^ (-2 : ℝ) := rpow_pos_of_pos hL _
  have hint1 := (integrableOn_exp_mul_rpow_w hp hw).mono_set (Ioi_subset_Ioi hc.le)
  have hint2 := integrableOn_exp_mul_rpow_w hp (half_pos hw)
  have hpoint : ∀ a ∈ Ioi (L ^ (-2 : ℝ)),
      exp (-a * w) * a ^ (p - 1) ≤ exp (-w / (2 * L ^ 2)) * (exp (-a * (w / 2)) * a ^ (p - 1)) := by
    intro a ha
    have ha0 : 0 < a := lt_trans hc ha
    have ha_gt : (L ^ 2)⁻¹ < a := by rwa [← rpow_neg_two_eq_inv_sq hL]
    have hsplit : exp (-a * w) = exp (-a * (w / 2)) * exp (-a * (w / 2)) := by rw [← exp_add]; congr 1; ring
    have hexp_le : exp (-a * (w / 2)) ≤ exp (-w / (2 * L ^ 2)) := exp_le_exp.mpr <| by
      have h1 : (L ^ 2)⁻¹ * (w / 2) ≤ a * (w / 2) := mul_le_mul_of_nonneg_right ha_gt.le (half_pos hw).le
      have h2 : -w / (2 * L ^ 2) = -((L ^ 2)⁻¹ * (w / 2)) := by field_simp
      linarith
    rw [hsplit]
    have hmul := mul_le_mul_of_nonneg_right hexp_le
      (mul_nonneg (exp_pos (-a * (w / 2))).le (rpow_nonneg ha0.le (p - 1)))
    linarith [show exp (-a * (w / 2)) * exp (-a * (w / 2)) * a ^ (p - 1) =
      exp (-a * (w / 2)) * (exp (-a * (w / 2)) * a ^ (p - 1)) by ring]
  calc ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * w) * a ^ (p - 1)
      ≤ ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-w / (2 * L ^ 2)) * (exp (-a * (w / 2)) * a ^ (p - 1)) :=
        setIntegral_mono_on hint1 ((hint2.mono_set (Ioi_subset_Ioi hc.le)).const_mul _) measurableSet_Ioi hpoint
    _ = exp (-w / (2 * L ^ 2)) * ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * (w / 2)) * a ^ (p - 1) :=
        integral_const_mul _ _
    _ ≤ exp (-w / (2 * L ^ 2)) * ∫ a in Ioi (0 : ℝ), exp (-a * (w / 2)) * a ^ (p - 1) :=
        mul_le_mul_of_nonneg_left (integral_mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hc.le) le_rfl)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with _ ha
              exact mul_nonneg (exp_pos _).le (rpow_nonneg ha.le _)) hint2) (exp_pos _).le
    _ = Gamma p * 2 ^ p * w ^ (-p) * exp (-w / (2 * L ^ 2)) := by
        rw [integral_exp_mul_rpow_w hp (half_pos hw), div_rpow hw.le (by norm_num : (0 : ℝ) ≤ 2),
          rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]; ring

theorem shortK_gauss_bound (s : ℝ) (hs : 0 < s) :
    ∃ C > 0, ∀ L > 0, ∀ r > 0,
      shortK s L r ≤ C * r ^ (-s) * Real.exp (-(r ^ 2) / (2 * L ^ 2)) := by
  have hs2 : 0 < s / 2 := half_pos hs
  have hG := Gamma_pos_of_pos hs2
  refine ⟨2 ^ (s / 2), by positivity, fun L hL r hr => ?_⟩
  unfold shortK
  have hbd := integral_Ioi_exp_mul_rpow_gauss_bound hs2 hL (sq_pos_of_pos hr)
  rw [show (r ^ 2) ^ (-(s / 2)) = r ^ (-s) by
    rw [show r ^ 2 = r ^ (2 : ℝ) by norm_cast, ← rpow_mul hr.le]; congr 1; ring] at hbd
  calc (Gamma (s / 2))⁻¹ * ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * r ^ 2) * a ^ (s / 2 - 1)
      ≤ (Gamma (s / 2))⁻¹ * (Gamma (s / 2) * 2 ^ (s / 2) * r ^ (-s) * exp (-(r ^ 2) / (2 * L ^ 2))) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hG.le)
    _ = 2 ^ (s / 2) * r ^ (-s) * exp (-(r ^ 2) / (2 * L ^ 2)) := by field_simp [hG.ne']

lemma hasDerivAt_integral_Ioi_exp_mul_rpow_w {p L w : ℝ} (hp : 0 < p) (hL : 0 < L) (hw : 0 < w) :
    HasDerivAt (fun u : ℝ => ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * u) * a ^ (p - 1))
      (-(∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * w) * a ^ p)) w := by
  have hc : 0 < L ^ (-2 : ℝ) := rpow_pos_of_pos hL _
  let μ := volume.restrict (Ioi (L ^ (-2 : ℝ)))
  let F : ℝ → ℝ → ℝ := fun u a => exp (-a * u) * a ^ (p - 1)
  let F' : ℝ → ℝ → ℝ := fun u a => -(exp (-a * u) * a ^ p)
  have hF_meas : ∀ᶠ u in 𝓝 w, AEStronglyMeasurable (F u) μ := Eventually.of_forall fun _ =>
    ContinuousOn.aestronglyMeasurable (fun a ha =>
      ((continuous_exp.comp ((continuous_id.neg).mul continuous_const)).continuousAt.mul
        (continuousAt_rpow_const a (p - 1) (Or.inl (lt_trans hc ha).ne'))).continuousWithinAt) measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' w) μ :=
    ContinuousOn.aestronglyMeasurable (fun a ha =>
      (((continuous_exp.comp ((continuous_id.neg).mul continuous_const)).continuousAt.mul
        (continuousAt_rpow_const a p (Or.inl (lt_trans hc ha).ne'))).neg).continuousWithinAt) measurableSet_Ioi
  have hbound_int : Integrable (fun a => exp (-a * (w / 2)) * a ^ p) μ :=
    ((integrableOn_exp_mul_rpow_w (p := p + 1) (by linarith) (half_pos hw)).mono_set
      (Ioi_subset_Ioi hc.le)).congr (Eventually.of_forall fun _ => by simp)
  have hbound : ∀ᵐ a ∂μ, ∀ u ∈ ball w (w / 2), ‖F' u a‖ ≤ exp (-a * (w / 2)) * a ^ p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha u hu
    have ha0 : 0 < a := lt_trans hc ha
    have hu_gt : w / 2 < u := by linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hu)).1]
    rw [norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg ha0.le _))]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) (rpow_nonneg ha0.le _)
  have hdiff : ∀ᵐ a ∂μ, ∀ u ∈ ball w (w / 2), HasDerivAt (fun x => F x a) (F' u a) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha u _
    have ha0 : 0 < a := lt_trans hc ha
    have hd1 : HasDerivAt (fun x => -a * x) (-a) u := by simpa using (hasDerivAt_id u).const_mul (-a)
    refine ((hd1.exp).mul_const (a ^ (p - 1))).congr_deriv ?_
    have hap : a * a ^ (p - 1) = a ^ p := by
      calc a * a ^ (p - 1) = a ^ (1 : ℝ) * a ^ (p - 1) := by rw [rpow_one]
        _ = a ^ (1 + (p - 1)) := (rpow_add ha0 1 (p - 1)).symm
        _ = a ^ p := by congr 1; ring
    dsimp [F']; linear_combination -exp (-a * u) * hap
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w (half_pos hw))
    hF_meas ((integrableOn_exp_mul_rpow_w hp hw).mono_set (Ioi_subset_Ioi hc.le))
    hF'_meas hbound hbound_int hdiff).2).congr_deriv (by dsimp [F']; rw [integral_neg])

lemma hasDerivAt_shortKSq {s L w : ℝ} (hs : 0 < s) (hL : 0 < L) (hw : 0 < w) :
    HasDerivAt (shortKSq s L)
      (-((Gamma (s / 2))⁻¹ * ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * w) * a ^ (s / 2))) w :=
  ((hasDerivAt_integral_Ioi_exp_mul_rpow_w (half_pos hs) hL hw).const_mul (Gamma (s / 2))⁻¹).congr_deriv
    (by ring)

lemma hasDerivAt_shortKSq_deriv {s L w : ℝ} (hs : 0 < s) (hL : 0 < L) (hw : 0 < w) :
    HasDerivAt (fun u : ℝ => -((Gamma (s / 2))⁻¹ * ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * u) * a ^ (s / 2)))
      ((Gamma (s / 2))⁻¹ * ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * w) * a ^ (s / 2 + 1)) w := by
  have h1 : HasDerivAt (fun u : ℝ => ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * u) * a ^ (s / 2))
      (-(∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * w) * a ^ (s / 2 + 1))) w := by
    convert hasDerivAt_integral_Ioi_exp_mul_rpow_w (p := s / 2 + 1) (by linarith) hL hw using 1
    ext u; simp only [add_sub_cancel_right]
  exact (((h1.const_mul (Gamma (s / 2))⁻¹).neg).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)

theorem hasDerivAt_shortK {s L r : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 0 < r) :
    HasDerivAt (shortK s L) (shortKDeriv s L r) r := by
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  refine ((hasDerivAt_shortKSq hs hL (sq_pos_of_pos hr)).comp r hsq).congr_deriv ?_
  unfold shortKDeriv; ring

theorem mul_deriv_shortK {s L r : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 0 < r) :
    r * shortKDeriv s L r =
      -s * shortK s L r - 2 * (Real.Gamma (s / 2))⁻¹ * L ^ (-s) * Real.exp (-(r ^ 2) / L ^ 2) := by
  set c := L ^ (-2 : ℝ)
  have hc : 0 < c := rpow_pos_of_pos hL _
  let F : ℝ → ℝ := fun a => exp (-a * r ^ 2) * a ^ (s / 2)
  let F' : ℝ → ℝ := fun a => (-r ^ 2) * (exp (-a * r ^ 2) * a ^ (s / 2)) + (s / 2) * (exp (-a * r ^ 2) * a ^ (s / 2 - 1))
  have hderiv : ∀ a ∈ Ioi c, HasDerivAt F (F' a) a := fun a ha =>
    (((by simpa using ((hasDerivAt_id a).neg).mul_const (r ^ 2) :
      HasDerivAt (fun t => -t * r ^ 2) (-r ^ 2) a).exp).mul
      (hasDerivAt_rpow_const (Or.inl (lt_trans hc ha).ne'))).congr_deriv (by dsimp [F']; ring)
  have hcont : ContinuousWithinAt F (Ici c) c :=
    ((continuous_exp.comp ((continuous_id.neg).mul continuous_const)).continuousAt.mul
      (continuousAt_rpow_const c (s / 2) (Or.inl hc.ne'))).continuousWithinAt
  have htend : Tendsto F atTop (nhds 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / 2) (r ^ 2) (sq_pos_of_pos hr)).congr fun a => by
      dsimp [F]; rw [show -a * r ^ 2 = -(r ^ 2) * a by ring, mul_comm]
  have hint1 : IntegrableOn (fun a : ℝ => exp (-a * r ^ 2) * a ^ (s / 2)) (Ioi c) volume := by
    simpa [add_sub_cancel_right] using
      (integrableOn_exp_mul_rpow_w (p := s / 2 + 1) (by linarith) (sq_pos_of_pos hr)).mono_set (Ioi_subset_Ioi hc.le)
  have hint2 := (integrableOn_exp_mul_rpow hs hr).mono_set (Ioi_subset_Ioi hc.le)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    ((hint1.const_mul (-r ^ 2)).add (hint2.const_mul (s / 2))) htend
  have hFc : F c = L ^ (-s) * exp (-(r ^ 2) / L ^ 2) := by
    dsimp [F, c]; rw [← rpow_mul hL.le, show (-2 : ℝ) * (s / 2) = -s by ring,
      rpow_neg_two_eq_inv_sq hL, show -(L ^ 2)⁻¹ * r ^ 2 = -(r ^ 2) / L ^ 2 by field_simp, mul_comm]
  rw [zero_sub, hFc] at hftc
  have hsplit : ∫ a in Ioi c, F' a = (-r ^ 2) * (∫ a in Ioi c, exp (-a * r ^ 2) * a ^ (s / 2)) +
      (s / 2) * (∫ a in Ioi c, exp (-a * r ^ 2) * a ^ (s / 2 - 1)) := by
    dsimp [F']; rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul]
  rw [hsplit] at hftc
  have hscaled := congrArg (fun t => 2 * (Gamma (s / 2))⁻¹ * t) hftc
  unfold shortKDeriv shortK; dsimp only [c] at hscaled; linarith

theorem hasDerivAt_shortKDeriv {s L r : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 0 < r) :
    HasDerivAt (shortKDeriv s L) (shortKDeriv2 s L r) r := by
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have h1 : HasDerivAt (fun u : ℝ => ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * u) * a ^ (s / 2))
      (-(∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * r ^ 2) * a ^ (s / 2 + 1))) (r ^ 2) := by
    convert hasDerivAt_integral_Ioi_exp_mul_rpow_w (p := s / 2 + 1) (by linarith) hL (sq_pos_of_pos hr) using 1
    ext u; simp only [add_sub_cancel_right]
  have hlin : HasDerivAt (fun x : ℝ => -2 * x * (Gamma (s / 2))⁻¹) (-2 * (Gamma (s / 2))⁻¹) r := by
    simpa using ((hasDerivAt_id r).const_mul (-2 : ℝ)).mul_const (Gamma (s / 2))⁻¹
  refine ((hlin.mul (h1.comp r hsq)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  dsimp only [comp_apply]; unfold shortKDeriv2; ring

lemma continuousOn_shortKDeriv2 {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    ContinuousOn (shortKDeriv2 s L) (Ioi 0) := by
  have hc : 0 < L ^ (-2 : ℝ) := rpow_pos_of_pos hL _
  have hcont_I : ∀ p : ℝ, 0 < p →
      ContinuousOn (fun r : ℝ => ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * r ^ 2) * a ^ (p - 1)) (Ioi 0) := by
    intro p hp r hr
    have hr0 : 0 < r := hr
    have hmeas : ∀ x : ℝ, AEStronglyMeasurable
        (fun a : ℝ => exp (-a * x ^ 2) * a ^ (p - 1)) (volume.restrict (Ioi (L ^ (-2 : ℝ)))) := fun x =>
      ContinuousOn.aestronglyMeasurable (f := fun a : ℝ => exp (-a * x ^ 2) * a ^ (p - 1)) (fun a ha =>
        ((continuous_exp.comp ((continuous_id.neg).mul continuous_const)).continuousAt.mul
          (continuousAt_rpow_const a (p - 1) (Or.inl (lt_trans hc ha).ne'))).continuousWithinAt) measurableSet_Ioi
    have hpt : ∀ a : ℝ, ContinuousAt (fun x : ℝ => exp (-a * x ^ 2) * a ^ (p - 1)) r := fun a =>
      ((continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul continuous_const).continuousAt
    refine (continuousAt_of_dominated (F := fun x a => exp (-a * x ^ 2) * a ^ (p - 1))
      (bound := fun a => exp (-a * (r / 2) ^ 2) * a ^ (p - 1))
      (Eventually.of_forall hmeas)
      ?_ ((integrableOn_exp_mul_rpow_w hp (sq_pos_of_pos (half_pos hr0))).mono_set (Ioi_subset_Ioi hc.le))
      (Eventually.of_forall hpt)).continuousWithinAt
    refine eventually_of_mem (ball_mem_nhds r (half_pos hr0)) fun x hx => ?_
    have hx_gt : r / 2 < x := by linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hx)).1]
    have hsq_le : (r / 2) ^ 2 ≤ x ^ 2 := by nlinarith
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha0 : 0 < a := lt_trans hc ha
    rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg ha0.le _))]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) (rpow_nonneg ha0.le _)
  have h1 : ContinuousOn (fun r : ℝ => ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * r ^ 2) * a ^ (s / 2)) (Ioi 0) := by
    simpa [add_sub_cancel_right] using hcont_I (s / 2 + 1) (by linarith)
  have h2 : ContinuousOn (fun r : ℝ => ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * r ^ 2) * a ^ (s / 2 + 1)) (Ioi 0) := by
    simpa [show s / 2 + 2 - 1 = s / 2 + 1 by ring] using hcont_I (s / 2 + 2) (by linarith)
  unfold shortKDeriv2
  exact (continuousOn_const.mul h1).add
    (((continuousOn_const.mul (continuous_pow 2).continuousOn).mul continuousOn_const).mul h2)

theorem shortK_contDiffOn_two {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    ContDiffOn ℝ 2 (shortK s L) (Set.Ioi 0) := by
  have hopen : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl,
    contDiffOn_succ_iff_derivWithin hopen.uniqueDiffOn]
  refine ⟨fun _ hr => (hasDerivAt_shortK hs hL hr).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_congr (fun _ hr => (hasDerivAt_shortK hs hL hr).hasDerivWithinAt.derivWithin (hopen.uniqueDiffOn _ hr)),
    show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by rfl,
    contDiffOn_succ_iff_derivWithin hopen.uniqueDiffOn]
  refine ⟨fun _ hr => (hasDerivAt_shortKDeriv hs hL hr).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_congr (fun _ hr => (hasDerivAt_shortKDeriv hs hL hr).hasDerivWithinAt.derivWithin (hopen.uniqueDiffOn _ hr)),
    Nat.cast_zero, contDiffOn_zero]
  exact continuousOn_shortKDeriv2 hs hL

private lemma shortK_moment_bound {s L r : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 0 < r) (j : ℕ) :
    r ^ (2 * j) * (Gamma (s / 2))⁻¹ *
        ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * r ^ 2) * a ^ (s / 2 + (j : ℝ) - 1) ≤
      ((Gamma (s / 2))⁻¹ * Gamma (s / 2 + j) * 2 ^ (s / 2 + (j : ℝ))) *
        r ^ (-s) * exp (-(r ^ 2) / (2 * L ^ 2)) := by
  have hG := Gamma_pos_of_pos (half_pos hs)
  have hp : 0 < s / 2 + (j : ℝ) := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  have hbd := integral_Ioi_exp_mul_rpow_gauss_bound hp hL (sq_pos_of_pos hr)
  have hrpow : r ^ (2 * j) * (r ^ 2) ^ (-(s / 2 + (j : ℝ))) = r ^ (-s) := by
    rw [show r ^ (2 * j) = r ^ ((2 * j : ℕ) : ℝ) by norm_cast,
      show r ^ 2 = r ^ (2 : ℝ) by norm_cast, ← rpow_mul hr.le, ← rpow_add hr]
    congr 1; push_cast; ring
  calc r ^ (2 * j) * (Gamma (s / 2))⁻¹ *
        ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * r ^ 2) * a ^ (s / 2 + (j : ℝ) - 1)
      ≤ r ^ (2 * j) * (Gamma (s / 2))⁻¹ * (Gamma (s / 2 + j) * 2 ^ (s / 2 + (j : ℝ)) *
          (r ^ 2) ^ (-(s / 2 + (j : ℝ))) * exp (-(r ^ 2) / (2 * L ^ 2))) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = ((Gamma (s / 2))⁻¹ * Gamma (s / 2 + j) * 2 ^ (s / 2 + (j : ℝ))) *
        (r ^ (2 * j) * (r ^ 2) ^ (-(s / 2 + (j : ℝ)))) * exp (-(r ^ 2) / (2 * L ^ 2)) := by ring
    _ = ((Gamma (s / 2))⁻¹ * Gamma (s / 2 + j) * 2 ^ (s / 2 + (j : ℝ))) *
        r ^ (-s) * exp (-(r ^ 2) / (2 * L ^ 2)) := by rw [hrpow]

theorem shortK_deriv_gauss_bound (s : ℝ) (hs : 0 < s) :
    ∃ C > 0, ∀ L > 0, ∀ r > 0,
      |r * deriv (shortK s L) r| ≤ C * r ^ (-s) * Real.exp (-(r ^ 2) / (2 * L ^ 2)) := by
  have hG := Gamma_pos_of_pos (half_pos hs)
  have hG1 := Gamma_pos_of_pos (show 0 < s / 2 + 1 by linarith)
  refine ⟨2 * ((Gamma (s / 2))⁻¹ * Gamma (s / 2 + 1) * 2 ^ (s / 2 + 1)), by positivity, fun L hL r hr => ?_⟩
  rw [(hasDerivAt_shortK hs hL hr).deriv]; unfold shortKDeriv
  have hc : 0 < L ^ (-2 : ℝ) := rpow_pos_of_pos hL _
  have hI_nn : 0 ≤ ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * r ^ 2) * a ^ (s / 2) :=
    setIntegral_nonneg measurableSet_Ioi fun _ ha => mul_nonneg (exp_pos _).le (rpow_nonneg (lt_trans hc ha).le _)
  rw [show r * (-2 * r * (Gamma (s / 2))⁻¹ * ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * r ^ 2) * a ^ (s / 2)) =
      -(2 * (r ^ 2 * (Gamma (s / 2))⁻¹ * ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * r ^ 2) * a ^ (s / 2))) by ring,
    abs_neg, abs_of_nonneg (by positivity)]
  have hm := shortK_moment_bound hs hL hr 1
  simp only [Nat.cast_one, add_sub_cancel_right, mul_one] at hm; linarith

theorem shortK_deriv2_gauss_bound (s : ℝ) (hs : 0 < s) :
    ∃ C > 0, ∀ L > 0, ∀ r > 0,
      |r ^ 2 * deriv (deriv (shortK s L)) r| ≤ C * r ^ (-s) * Real.exp (-(r ^ 2) / (2 * L ^ 2)) := by
  have hG := Gamma_pos_of_pos (half_pos hs)
  have hG1 := Gamma_pos_of_pos (show 0 < s / 2 + 1 by linarith)
  have hG2 := Gamma_pos_of_pos (show 0 < s / 2 + 2 by linarith)
  let C₁ := 2 * ((Gamma (s / 2))⁻¹ * Gamma (s / 2 + 1) * 2 ^ (s / 2 + 1))
  let C₂ := 4 * ((Gamma (s / 2))⁻¹ * Gamma (s / 2 + 2) * 2 ^ (s / 2 + 2))
  refine ⟨C₁ + C₂, by positivity, fun L hL r hr => ?_⟩
  have hderiv_eq : deriv (shortK s L) =ᶠ[𝓝 r] shortKDeriv s L := by
    filter_upwards [isOpen_Ioi.mem_nhds (show r ∈ Ioi (0 : ℝ) from hr)] with x hx
    exact (hasDerivAt_shortK hs hL hx).deriv
  rw [hderiv_eq.deriv_eq, (hasDerivAt_shortKDeriv hs hL hr).deriv]; unfold shortKDeriv2
  have hc : 0 < L ^ (-2 : ℝ) := rpow_pos_of_pos hL _
  set A := 2 * (r ^ 2 * (Gamma (s / 2))⁻¹ * ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * r ^ 2) * a ^ (s / 2))
  set B := 4 * (r ^ 4 * (Gamma (s / 2))⁻¹ * ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * r ^ 2) * a ^ (s / 2 + 1))
  have hA_nn : 0 ≤ A := mul_nonneg (by norm_num) (mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Ioi fun _ ha => mul_nonneg (exp_pos _).le (rpow_nonneg (lt_trans hc ha).le _)))
  have hB_nn : 0 ≤ B := mul_nonneg (by norm_num) (mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Ioi fun _ ha => mul_nonneg (exp_pos _).le (rpow_nonneg (lt_trans hc ha).le _)))
  have hm1 := shortK_moment_bound hs hL hr 1
  simp only [Nat.cast_one, add_sub_cancel_right, mul_one] at hm1
  have hm2 := shortK_moment_bound hs hL hr 2
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, show s / 2 + 2 - 1 = s / 2 + 1 by ring,
    show (2 * 2 : ℕ) = 4 by norm_num] at hm2
  have htri : |-A + B| ≤ A + B := by
    calc |-A + B| ≤ |-A| + |B| := abs_add_le _ _
      _ = A + B := by rw [abs_neg, abs_of_nonneg hA_nn, abs_of_nonneg hB_nn]
  rw [show r ^ 2 * (-2 * (Gamma (s / 2))⁻¹ * (∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * r ^ 2) * a ^ (s / 2)) +
      4 * r ^ 2 * (Gamma (s / 2))⁻¹ * (∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * r ^ 2) * a ^ (s / 2 + 1))) =
      -A + B by dsimp [A, B]; ring]
  dsimp [C₁, C₂, A, B] at htri ⊢; linarith

/-! ### Section 2: Matrix-deformation Taylor expansion and determinant of exponential -/

private lemma taylor_remainder_two {g g' g'' : ℝ → ℝ} {R B t : ℝ} (hR : 0 < R) (ht : |t| ≤ R)
    (hB : 0 ≤ B)
    (hd1 : ∀ u ∈ Icc (-R) R, HasDerivAt g (g' u) u)
    (hd2 : ∀ u ∈ Icc (-R) R, HasDerivAt g' (g'' u) u)
    (hbd : ∀ u ∈ Icc (-R) R, |g'' u| ≤ B) :
    |g t - g 0 - t * g' 0| ≤ B * t ^ 2 := by
  have h1 : ∀ u ∈ Icc (-R) R, |g' u - g' 0| ≤ B * |u| := fun u hu => by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g') (f' := g'') (s := Icc (-R) R) (C := B)
      (fun x hx => (hd2 x hx).hasDerivWithinAt)
      (fun x hx => by rw [norm_eq_abs]; exact hbd x hx)
      (convex_Icc (-R) R) ⟨by linarith, hR.le⟩ hu
    simpa [norm_eq_abs] using hmvt
  let h : ℝ → ℝ := fun u => g u - g 0 - u * g' 0
  have hhd : ∀ u ∈ Icc (-R) R, HasDerivAt h (g' u - g' 0) u := fun u hu =>
    ((hd1 u hu).sub_const (g 0)).sub (by simpa using (hasDerivAt_id u).mul_const (g' 0))
  have hsub : Icc (-|t|) |t| ⊆ Icc (-R) R := fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := h) (f' := fun u => g' u - g' 0) (s := Icc (-|t|) |t|) (C := B * |t|)
    (fun x hx => (hhd x (hsub hx)).hasDerivWithinAt)
    (fun x hx => by
      rw [norm_eq_abs]
      exact le_trans (h1 x (hsub hx)) (mul_le_mul_of_nonneg_left (abs_le.mpr hx) hB))
    (convex_Icc (-|t|) |t|) ⟨by linarith [abs_nonneg t], abs_nonneg t⟩ (abs_le.mp le_rfl)
  rw [show h 0 = 0 by simp [h], sub_zero, norm_eq_abs, norm_eq_abs, sub_zero] at hmvt
  calc |h t| ≤ B * |t| * |t| := hmvt
    _ = B * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

private lemma norm_exp_clm_le {d : ℕ} (A : Vec d →L[ℝ] Vec d) : ‖NormedSpace.exp A‖ ≤ exp ‖A‖ := by
  have : CompleteSpace (Vec d →L[ℝ] Vec d) := FiniteDimensional.completeSpace ℝ _
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hsum_rhs : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * ‖A‖ ^ n) := by
    simpa [smul_eq_mul] using NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) ‖A‖
  refine le_trans (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A))
    (Summable.tsum_le_tsum (fun n => ?_) (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A) hsum_rhs)
  rw [norm_smul, norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  cases n with
  | zero =>
    rw [pow_zero, pow_zero]
    change ‖ContinuousLinearMap.id ℝ (Vec d)‖ ≤ 1
    exact ContinuousLinearMap.norm_id_le
  | succ k => exact norm_pow_le' A (Nat.succ_pos k)

private lemma exp_zero_smul {d : ℕ} (M : Vec d →L[ℝ] Vec d) : NormedSpace.exp ((0 : ℝ) • M) = 1 := by
  rw [zero_smul ℝ M, NormedSpace.exp_zero]

private lemma exp_add_smul {d : ℕ} (M : Vec d →L[ℝ] Vec d) (u v : ℝ) :
    NormedSpace.exp ((u + v) • M) = NormedSpace.exp (u • M) * NormedSpace.exp (v • M) := by
  have : CompleteSpace (Vec d →L[ℝ] Vec d) := FiniteDimensional.completeSpace ℝ _
  rw [add_smul u v M]
  have hcomm : Commute (u • M) (v • M) := by
    change (u • M) * (v • M) = (v • M) * (u • M)
    refine ContinuousLinearMap.ext fun x => ?_
    change u • M (v • M x) = v • M (u • M x)
    rw [map_smul, map_smul, smul_comm u v]
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
    ((NormedSpace.expSeries_radius_eq_top ℝ (Vec d →L[ℝ] Vec d)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ (Vec d →L[ℝ] Vec d)).symm ▸ edist_lt_top _ _)

private lemma hasDerivAt_exp_apply {d : ℕ} (M : Vec d →L[ℝ] Vec d) (z : Vec d) (u : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • M) z) (M (NormedSpace.exp (u • M) z)) u := by
  have : CompleteSpace (Vec d →L[ℝ] Vec d) := FiniteDimensional.completeSpace ℝ _
  let ev : (Vec d →L[ℝ] Vec d) →L[ℝ] Vec d := ContinuousLinearMap.apply ℝ (Vec d) z
  have h := ev.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_exp_smul_const' M u)
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv rfl

private lemma shortK_curve_taylor {d : ℕ} {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ {L : ℝ}, 0 < L → ∀ (z : Vec d), z ≠ 0 →
      ∀ (v v' v'' : ℝ → Vec d), v 0 = z →
        (∀ u ∈ Icc (-(1 / 10 : ℝ)) (1 / 10), HasDerivAt v (v' u) u) →
        (∀ u ∈ Icc (-(1 / 10 : ℝ)) (1 / 10), HasDerivAt v' (v'' u) u) →
        (∀ u ∈ Icc (-(1 / 10 : ℝ)) (1 / 10),
          (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤ ‖v u‖ ^ 2 ∧ ‖v u‖ ≤ 2 * ‖z‖ ∧
          ‖v' u‖ ≤ 2 * ‖z‖ ∧ ‖v'' u‖ ≤ 2 * ‖z‖) →
        ∀ t : ℝ, |t| ≤ 1 / 10 →
          |shortK s L ‖v t‖ - shortK s L ‖z‖ -
            t * (shortKDeriv s L ‖z‖ / ‖z‖) * inner ℝ z (v' 0)| ≤
            C * t ^ 2 * ‖z‖ ^ (-s) * exp (-(‖z‖ ^ 2) / (4 * L ^ 2)) := by
  have hG := Gamma_pos_of_pos (half_pos hs)
  have hG1 := Gamma_pos_of_pos (show 0 < s / 2 + 1 by linarith)
  have hG2 := Gamma_pos_of_pos (show 0 < s / 2 + 2 by linarith)
  let K1 : ℝ := (Gamma (s / 2))⁻¹ * Gamma (s / 2 + 1) * (4 : ℝ) ^ (s / 2 + 1)
  let K2 : ℝ := (Gamma (s / 2))⁻¹ * Gamma (s / 2 + 2) * (4 : ℝ) ^ (s / 2 + 2)
  let C : ℝ := 64 * K2 + 16 * K1
  refine ⟨C, by positivity, fun {L} hL z hz v v' v'' hv0 hdv hdv' hbd t ht => ?_⟩
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let w : ℝ → ℝ := fun u => ‖v u‖ ^ 2
  let w' : ℝ → ℝ := fun u => 2 * inner ℝ (v u) (v' u)
  let w'' : ℝ → ℝ := fun u => 2 * (inner ℝ (v' u) (v' u) + inner ℝ (v u) (v'' u))
  have hdw : ∀ u ∈ Icc (-(1 / 10 : ℝ)) (1 / 10), HasDerivAt w (w' u) u := fun u hu => (hdv u hu).norm_sq
  have hdw' : ∀ u ∈ Icc (-(1 / 10 : ℝ)) (1 / 10), HasDerivAt w' (w'' u) u := fun u hu =>
    ((HasDerivAt.inner ℝ (hdv u hu) (hdv' u hu)).const_mul 2).congr_deriv (by dsimp [w'']; ring)
  let φ' : ℝ → ℝ := fun u => -((Gamma (s / 2))⁻¹ * ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * u) * a ^ (s / 2))
  let φ'' : ℝ → ℝ := fun u => (Gamma (s / 2))⁻¹ * ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * u) * a ^ (s / 2 + 1)
  let g : ℝ → ℝ := fun u => shortKSq s L (w u)
  let g' : ℝ → ℝ := fun u => φ' (w u) * w' u
  let g'' : ℝ → ℝ := fun u => φ'' (w u) * (w' u) ^ 2 + φ' (w u) * w'' u
  have hw_pos : ∀ u ∈ Icc (-(1 / 10 : ℝ)) (1 / 10), 0 < w u := fun u hu =>
    by linarith [(hbd u hu).1, sq_pos_of_pos hz_pos]
  have hdg : ∀ u ∈ Icc (-(1 / 10 : ℝ)) (1 / 10), HasDerivAt g (g' u) u :=
    fun u hu => (hasDerivAt_shortKSq hs hL (hw_pos u hu)).comp u (hdw u hu)
  have hdg' : ∀ u ∈ Icc (-(1 / 10 : ℝ)) (1 / 10), HasDerivAt g' (g'' u) u := fun u hu =>
    (((hasDerivAt_shortKSq_deriv hs hL (hw_pos u hu)).comp u (hdw u hu)).mul (hdw' u hu)).congr_deriv
      (by dsimp [g'']; ring)
  have hB_bd : ∀ u ∈ Icc (-(1 / 10 : ℝ)) (1 / 10),
      |g'' u| ≤ C * ‖z‖ ^ (-s) * exp (-(‖z‖ ^ 2) / (4 * L ^ 2)) := by
    intro u hu
    obtain ⟨hw_lo, hv_hi, hv'_hi, hv''_hi⟩ := hbd u hu
    have hw_u_pos : 0 < w u := hw_pos u hu
    have hc : 0 < L ^ (-2 : ℝ) := rpow_pos_of_pos hL _
    have hexp_cmp : exp (-(w u) / (2 * L ^ 2)) ≤ exp (-(‖z‖ ^ 2) / (4 * L ^ 2)) := exp_le_exp.mpr <| by
      rw [show -(w u) / (2 * L ^ 2) = -(2 * w u) / (4 * L ^ 2) by field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hI_bd : ∀ p : ℝ, 0 < p →
        (Gamma (s / 2))⁻¹ * ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * w u) * a ^ (p - 1) ≤
          (Gamma (s / 2))⁻¹ * Gamma p * (4 : ℝ) ^ p * ‖z‖ ^ (-2 * p) * exp (-(‖z‖ ^ 2) / (4 * L ^ 2)) := by
      intro p hp
      have hGp := Gamma_pos_of_pos hp
      have hpow_cmp : (w u) ^ (-p) ≤ (2 : ℝ) ^ p * ‖z‖ ^ (-2 * p) := by
        have h1 := rpow_le_rpow_of_nonpos (by positivity) hw_lo (show -p ≤ 0 by linarith)
        rw [mul_rpow (by positivity) (sq_nonneg _), show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
          inv_rpow (by norm_num : (0 : ℝ) ≤ 2), rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv,
          show ‖z‖ ^ 2 = ‖z‖ ^ (2 : ℝ) by norm_cast, ← rpow_mul hz_pos.le,
          show (2 : ℝ) * -p = -2 * p by ring] at h1
        exact h1
      have h4 : (2 : ℝ) ^ p * (2 : ℝ) ^ p = (4 : ℝ) ^ p := by
        rw [← mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      calc (Gamma (s / 2))⁻¹ * ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * w u) * a ^ (p - 1)
          ≤ (Gamma (s / 2))⁻¹ * (Gamma p * (2 : ℝ) ^ p * (w u) ^ (-p) * exp (-(w u) / (2 * L ^ 2))) :=
            mul_le_mul_of_nonneg_left (integral_Ioi_exp_mul_rpow_gauss_bound hp hL hw_u_pos) (inv_nonneg.mpr hG.le)
        _ ≤ (Gamma (s / 2))⁻¹ * (Gamma p * (2 : ℝ) ^ p * ((2 : ℝ) ^ p * ‖z‖ ^ (-2 * p)) *
              exp (-(‖z‖ ^ 2) / (4 * L ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hpow_cmp (by positivity))
              hexp_cmp (exp_pos _).le (by positivity)) (inv_nonneg.mpr hG.le)
        _ = (Gamma (s / 2))⁻¹ * Gamma p * ((2 : ℝ) ^ p * (2 : ℝ) ^ p) * ‖z‖ ^ (-2 * p) *
              exp (-(‖z‖ ^ 2) / (4 * L ^ 2)) := by ring
        _ = (Gamma (s / 2))⁻¹ * Gamma p * (4 : ℝ) ^ p * ‖z‖ ^ (-2 * p) *
              exp (-(‖z‖ ^ 2) / (4 * L ^ 2)) := by rw [h4]
    have hφ' : |φ' (w u)| ≤ K1 * ‖z‖ ^ (-s - 2) * exp (-(‖z‖ ^ 2) / (4 * L ^ 2)) := by
      have hnn : 0 ≤ ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * w u) * a ^ (s / 2) :=
        setIntegral_nonneg measurableSet_Ioi fun _ ha => mul_nonneg (exp_pos _).le (rpow_nonneg (lt_trans hc ha).le _)
      dsimp [φ', K1]; rw [abs_neg, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hG.le) hnn)]
      have h := hI_bd (s / 2 + 1) (by linarith)
      simp only [add_sub_cancel_right] at h; rwa [show -2 * (s / 2 + 1) = -s - 2 by ring] at h
    have hφ'' : |φ'' (w u)| ≤ K2 * ‖z‖ ^ (-s - 4) * exp (-(‖z‖ ^ 2) / (4 * L ^ 2)) := by
      have hnn : 0 ≤ ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * w u) * a ^ (s / 2 + 1) :=
        setIntegral_nonneg measurableSet_Ioi fun _ ha => mul_nonneg (exp_pos _).le (rpow_nonneg (lt_trans hc ha).le _)
      dsimp [φ'', K2]; rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hG.le) hnn)]
      have h := hI_bd (s / 2 + 2) (by linarith)
      rwa [show s / 2 + 2 - 1 = s / 2 + 1 by ring, show -2 * (s / 2 + 2) = -s - 4 by ring] at h
    have hw'_bd : |w' u| ≤ 8 * ‖z‖ ^ 2 := by
      dsimp [w']; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [mul_le_mul hv_hi hv'_hi (norm_nonneg _) (by positivity), abs_real_inner_le_norm (v u) (v' u)]
    have hw'_sq : (w' u) ^ 2 ≤ 64 * ‖z‖ ^ 4 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hw'_bd 2
      rw [sq_abs] at hsq; linarith [show (8 * ‖z‖ ^ 2) ^ 2 = 64 * ‖z‖ ^ 4 by ring]
    have hw''_bd : |w'' u| ≤ 16 * ‖z‖ ^ 2 := by
      dsimp [w'']; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [mul_le_mul hv'_hi hv'_hi (norm_nonneg _) (by positivity),
        mul_le_mul hv_hi hv''_hi (norm_nonneg _) (by positivity),
        abs_real_inner_le_norm (v' u) (v' u), abs_real_inner_le_norm (v u) (v'' u),
        abs_add_le (inner ℝ (v' u) (v' u)) (inner ℝ (v u) (v'' u))]
    have hz4 : ‖z‖ ^ (-s - 4) * ‖z‖ ^ 4 = ‖z‖ ^ (-s) := by
      rw [show ‖z‖ ^ 4 = ‖z‖ ^ (4 : ℝ) by norm_cast, ← rpow_add hz_pos]; congr 1; ring
    have hz2 : ‖z‖ ^ (-s - 2) * ‖z‖ ^ 2 = ‖z‖ ^ (-s) := by
      rw [show ‖z‖ ^ 2 = ‖z‖ ^ (2 : ℝ) by norm_cast, ← rpow_add hz_pos]; congr 1; ring
    have hmul1 := mul_le_mul hφ'' hw'_sq (sq_nonneg _) (by positivity)
    have hmul2 := mul_le_mul hφ' hw''_bd (abs_nonneg _) (by positivity)
    have hcomb_eq : (K2 * ‖z‖ ^ (-s - 4) * exp (-(‖z‖ ^ 2) / (4 * L ^ 2))) * (64 * ‖z‖ ^ 4) +
        (K1 * ‖z‖ ^ (-s - 2) * exp (-(‖z‖ ^ 2) / (4 * L ^ 2))) * (16 * ‖z‖ ^ 2) =
        C * ‖z‖ ^ (-s) * exp (-(‖z‖ ^ 2) / (4 * L ^ 2)) := by
      have hA : (K2 * ‖z‖ ^ (-s - 4) * exp (-(‖z‖ ^ 2) / (4 * L ^ 2))) * (64 * ‖z‖ ^ 4) =
          64 * K2 * (‖z‖ ^ (-s - 4) * ‖z‖ ^ 4) * exp (-(‖z‖ ^ 2) / (4 * L ^ 2)) := by ring
      have hB : (K1 * ‖z‖ ^ (-s - 2) * exp (-(‖z‖ ^ 2) / (4 * L ^ 2))) * (16 * ‖z‖ ^ 2) =
          16 * K1 * (‖z‖ ^ (-s - 2) * ‖z‖ ^ 2) * exp (-(‖z‖ ^ 2) / (4 * L ^ 2)) := by ring
      rw [hA, hB, hz4, hz2]; dsimp [C]; ring
    calc |g'' u| ≤ |φ'' (w u) * (w' u) ^ 2| + |φ' (w u) * w'' u| := abs_add_le _ _
      _ = |φ'' (w u)| * (w' u) ^ 2 + |φ' (w u)| * |w'' u| := by rw [abs_mul (φ'' (w u)), abs_mul (φ' (w u)), abs_sq]
      _ ≤ C * ‖z‖ ^ (-s) * exp (-(‖z‖ ^ 2) / (4 * L ^ 2)) := by linarith
  have htay := taylor_remainder_two (g := g) (g' := g') (g'' := g'')
    (R := 1 / 10) (B := C * ‖z‖ ^ (-s) * exp (-(‖z‖ ^ 2) / (4 * L ^ 2)))
    (by norm_num) ht (by positivity) hdg hdg' hB_bd
  have hg'0 : g' 0 = (shortKDeriv s L ‖z‖ / ‖z‖) * inner ℝ z (v' 0) := by
    dsimp only [g', φ', w', w]; rw [hv0]; unfold shortKDeriv
    set I := ∫ a in Ioi (L ^ (-2 : ℝ)), exp (-a * ‖z‖ ^ 2) * a ^ (s / 2)
    have hz0 : ‖z‖ ≠ 0 := hz_pos.ne'
    field_simp [hz0]
  rw [show g t = shortK s L ‖v t‖ from rfl, show g 0 = shortK s L ‖z‖ by simp [g, w, hv0, shortK, shortKSq],
    hg'0] at htay
  calc |shortK s L ‖v t‖ - shortK s L ‖z‖ - t * (shortKDeriv s L ‖z‖ / ‖z‖) * inner ℝ z (v' 0)|
      = |shortK s L ‖v t‖ - shortK s L ‖z‖ - t * ((shortKDeriv s L ‖z‖ / ‖z‖) * inner ℝ z (v' 0))| := by congr 1; ring
    _ ≤ C * ‖z‖ ^ (-s) * exp (-(‖z‖ ^ 2) / (4 * L ^ 2)) * t ^ 2 := htay
    _ = C * t ^ 2 * ‖z‖ ^ (-s) * exp (-(‖z‖ ^ 2) / (4 * L ^ 2)) := by ring

private lemma hasDerivAt_shortK_curve {d : ℕ} {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    {z w : Vec d} (hz : z ≠ 0) {v : ℝ → Vec d} (hv0 : v 0 = z) (hdv : HasDerivAt v w 0) :
    HasDerivAt (fun t : ℝ => shortK s L ‖v t‖) ((shortKDeriv s L ‖z‖ / ‖z‖) * inner ℝ z w) 0 := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hdw : HasDerivAt (fun t : ℝ => ‖v t‖ ^ 2) (2 * inner ℝ z w) 0 := by
    have h := hdv.norm_sq; rwa [hv0] at h
  have hnorm : HasDerivAt (fun t : ℝ => ‖v t‖) (inner ℝ z w / ‖z‖) 0 := by
    have h0 : ‖v 0‖ ^ 2 ≠ 0 := by rw [hv0]; exact (sq_pos_of_pos hz_pos).ne'
    have h1 : HasDerivAt (fun t : ℝ => sqrt (‖v t‖ ^ 2)) (2 * inner ℝ z w / (2 * sqrt (‖v 0‖ ^ 2))) 0 :=
      hdw.sqrt h0
    have h2 : HasDerivAt (fun t : ℝ => ‖v t‖) (2 * inner ℝ z w / (2 * sqrt (‖v 0‖ ^ 2))) 0 :=
      h1.congr_of_eventuallyEq (Eventually.of_forall fun t => (sqrt_sq (norm_nonneg (v t))).symm)
    refine h2.congr_deriv ?_
    rw [hv0, sqrt_sq hz_pos.le, mul_div_mul_left _ _ two_ne_zero]
  have hsk : HasDerivAt (shortK s L) (shortKDeriv s L ‖z‖) ‖v 0‖ := by
    rw [hv0]; exact hasDerivAt_shortK hs hL hz_pos
  refine (hsk.comp 0 hnorm).congr_deriv ?_
  ring

theorem hasDerivAt_shortK_exp {d : ℕ} {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0)
    (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t : ℝ => shortK s L ‖NormedSpace.exp (t • M) z‖)
      ((shortKDeriv s L ‖z‖ / ‖z‖) * inner ℝ z (M z)) 0 :=
  hasDerivAt_shortK_curve hs hL hz (by rw [exp_zero_smul]; rfl)
    (by
      have h := hasDerivAt_exp_apply M z 0
      rw [exp_zero_smul, one_apply_eq_self] at h
      exact h)

theorem shortK_matrix_taylor (d : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ {L : ℝ}, 0 < L → ∀ (z : EuclideanSpace ℝ (Fin d)), z ≠ 0 →
      ∀ (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)), ‖M‖ ≤ 1 →
      ∀ t : ℝ, |t| ≤ 1 / 10 →
        |shortK s L ‖NormedSpace.exp (t • M) z‖ - shortK s L ‖z‖ -
          t * (shortKDeriv s L ‖z‖ / ‖z‖) * inner ℝ z (M z)| ≤
          C * t ^ 2 * ‖z‖ ^ (-s) * Real.exp (-(‖z‖ ^ 2) / (4 * L ^ 2)) := by
  obtain ⟨C, hC, hcurve⟩ := shortK_curve_taylor (d := d) hs
  refine ⟨C, hC, fun {L} hL z hz M hM t ht => ?_⟩
  let v : ℝ → Vec d := fun u => NormedSpace.exp (u • M) z
  let v' : ℝ → Vec d := fun u => M (NormedSpace.exp (u • M) z)
  let v'' : ℝ → Vec d := fun u => M (M (NormedSpace.exp (u • M) z))
  have hdv : ∀ u ∈ Icc (-(1 / 10 : ℝ)) (1 / 10), HasDerivAt v (v' u) u := fun u _ => hasDerivAt_exp_apply M z u
  have hdv' : ∀ u ∈ Icc (-(1 / 10 : ℝ)) (1 / 10), HasDerivAt v' (v'' u) u := fun u hu =>
    (M.hasFDerivAt.comp_hasDerivAt u (hdv u hu)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hexp_bound : exp (1 / 10 : ℝ) ≤ 6 / 5 := by
    have h1 := exp_bound (x := (1 / 10 : ℝ)) (n := 2) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at h1; linarith [(abs_le.mp h1).2]
  have hbd : ∀ u ∈ Icc (-(1 / 10 : ℝ)) (1 / 10),
      (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤ ‖v u‖ ^ 2 ∧ ‖v u‖ ≤ 2 * ‖z‖ ∧
      ‖v' u‖ ≤ 2 * ‖z‖ ∧ ‖v'' u‖ ≤ 2 * ‖z‖ := by
    intro u hu
    have habs : |u| ≤ 1 / 10 := abs_le.mpr hu
    have hpos_op : ‖NormedSpace.exp (u • M)‖ ≤ 6 / 5 := le_trans (norm_exp_clm_le _)
      (le_trans (exp_le_exp.mpr (by rw [norm_smul, norm_eq_abs]; nlinarith [norm_nonneg M])) hexp_bound)
    have hneg_op : ‖NormedSpace.exp ((-u) • M)‖ ≤ 6 / 5 := le_trans (norm_exp_clm_le _)
      (le_trans (exp_le_exp.mpr (by rw [norm_smul, norm_eq_abs, abs_neg]; nlinarith [norm_nonneg M])) hexp_bound)
    have hv_hi1 : ‖v u‖ ≤ (6 / 5 : ℝ) * ‖z‖ :=
      le_trans (ContinuousLinearMap.le_opNorm _ z) (mul_le_mul_of_nonneg_right hpos_op (norm_nonneg z))
    have hv_lo : (5 / 6 : ℝ) * ‖z‖ ≤ ‖v u‖ := by
      have hinv : NormedSpace.exp ((-u) • M) (v u) = z := by
        change (NormedSpace.exp ((-u) • M) * NormedSpace.exp (u • M)) z = z
        rw [← exp_add_smul M (-u) u, neg_add_cancel, exp_zero_smul]; rfl
      have hle : ‖z‖ ≤ (6 / 5 : ℝ) * ‖v u‖ := by
        calc ‖z‖ = ‖NormedSpace.exp ((-u) • M) (v u)‖ := by rw [hinv]
          _ ≤ ‖NormedSpace.exp ((-u) • M)‖ * ‖v u‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (6 / 5 : ℝ) * ‖v u‖ := mul_le_mul_of_nonneg_right hneg_op (norm_nonneg _)
      linarith
    have hv_sq : (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤ ‖v u‖ ^ 2 := by
      nlinarith [pow_le_pow_left₀ (by positivity) hv_lo 2, sq_nonneg ‖z‖]
    have hv_hi : ‖v u‖ ≤ 2 * ‖z‖ := by linarith [norm_nonneg z]
    have hv'_hi : ‖v' u‖ ≤ 2 * ‖z‖ := le_trans (M.le_opNorm _) (by nlinarith [norm_nonneg (v u)])
    exact ⟨hv_sq, hv_hi, hv'_hi, le_trans (M.le_opNorm _) (by nlinarith [norm_nonneg (v' u)])⟩
  have hres := hcurve hL z hz v v' v'' (by dsimp [v]; rw [exp_zero_smul]; rfl) hdv hdv' hbd t ht
  dsimp [v, v'] at hres; rwa [exp_zero_smul] at hres

theorem hasDerivAt_shortK_linear {d : ℕ} {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0)
    (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t : ℝ => shortK s L ‖z + t • M z‖)
      ((shortKDeriv s L ‖z‖ / ‖z‖) * inner ℝ z (M z)) 0 :=
  hasDerivAt_shortK_curve hs hL hz (by simp)
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (M z)).const_add z)

theorem shortK_linear_taylor (d : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ {L : ℝ}, 0 < L → ∀ (z : EuclideanSpace ℝ (Fin d)), z ≠ 0 →
      ∀ (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)), ‖M‖ ≤ 1 →
      ∀ t : ℝ, |t| ≤ 1 / 10 →
        |shortK s L ‖z + t • M z‖ - shortK s L ‖z‖ -
          t * (shortKDeriv s L ‖z‖ / ‖z‖) * inner ℝ z (M z)| ≤
          C * t ^ 2 * ‖z‖ ^ (-s) * Real.exp (-(‖z‖ ^ 2) / (4 * L ^ 2)) := by
  obtain ⟨C, hC, hcurve⟩ := shortK_curve_taylor (d := d) hs
  refine ⟨C, hC, fun {L} hL z hz M hM t ht => ?_⟩
  let v : ℝ → Vec d := fun u => z + u • M z
  let v' : ℝ → Vec d := fun _ => M z
  let v'' : ℝ → Vec d := fun _ => 0
  have hbd : ∀ u ∈ Icc (-(1 / 10 : ℝ)) (1 / 10),
      (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤ ‖v u‖ ^ 2 ∧ ‖v u‖ ≤ 2 * ‖z‖ ∧ ‖v' u‖ ≤ 2 * ‖z‖ ∧ ‖v'' u‖ ≤ 2 * ‖z‖ := by
    intro u hu
    have hMz : ‖M z‖ ≤ ‖z‖ := le_trans (M.le_opNorm z) (by nlinarith [norm_nonneg z])
    have huMz : ‖u • M z‖ ≤ (1 / 10 : ℝ) * ‖z‖ := by
      rw [norm_smul, norm_eq_abs]; exact mul_le_mul (abs_le.mpr hu) hMz (norm_nonneg _) (by norm_num)
    have hv_lo : (9 / 10 : ℝ) * ‖z‖ ≤ ‖v u‖ := by
      have h1 := norm_sub_norm_le z (-(u • M z))
      simp only [sub_neg_eq_add, norm_neg] at h1; linarith
    exact ⟨by nlinarith [pow_le_pow_left₀ (by positivity) hv_lo 2, sq_nonneg ‖z‖],
      by linarith [norm_add_le z (u • M z), norm_nonneg z],
      by linarith [norm_nonneg z], by dsimp [v'']; rw [norm_zero]; positivity⟩
  simpa [v, v'] using hcurve hL z hz v v' v'' (by simp [v])
    (fun u _ => by simpa [v, v'] using ((hasDerivAt_id u).smul_const (M z)).const_add z)
    (fun u _ => hasDerivAt_const u (M z)) hbd t ht

theorem det_exp_eq_exp_trace {d : ℕ}
    (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    LinearMap.det (NormedSpace.exp (t • M)).toLinearMap =
      Real.exp (t * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) M.toLinearMap) := by
  have : CompleteSpace (Vec d →L[ℝ] Vec d) := FiniteDimensional.completeSpace ℝ _
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let f : ℝ → ℝ := fun u => LinearMap.det (NormedSpace.exp (u • M)).toLinearMap
  let tr : ℝ := LinearMap.trace ℝ (Vec d) M.toLinearMap
  have hf0 : f 0 = 1 := by dsimp [f]; rw [exp_zero_smul]; exact LinearMap.det_id
  have hf_add : ∀ u v : ℝ, f (u + v) = f u * f v := fun u v => by
    dsimp [f]; rw [exp_add_smul M u v]; exact LinearMap.det_comp _ _
  have hmat_deriv : ∀ i j : Fin d,
      HasDerivAt (fun u : ℝ => LinearMap.toMatrix b b (NormedSpace.exp (u • M)).toLinearMap i j)
        (LinearMap.toMatrix b b M.toLinearMap i j) 0 := by
    intro i j
    let φ : (Vec d →L[ℝ] Vec d) →L[ℝ] ℝ :=
      { toFun := fun A => LinearMap.toMatrix b b A.toLinearMap i j
        map_add' := fun _ _ => by simp [map_add]
        map_smul' := fun _ _ => by simp [map_smul]
        cont := by
          have hEq : (fun A : Vec d →L[ℝ] Vec d => LinearMap.toMatrix b b A.toLinearMap i j) =
              fun A => (EuclideanSpace.proj i) ((EuclideanSpace.basisFun (Fin d) ℝ).repr (A (b j))) := by
            ext A; simp [b, LinearMap.toMatrix_apply, EuclideanSpace.proj]
          rw [hEq]
          exact (EuclideanSpace.proj i).continuous.comp
            ((EuclideanSpace.basisFun (Fin d) ℝ).repr.continuous.comp
              (ContinuousLinearMap.apply ℝ (Vec d) (b j)).continuous) }
    have h1 := φ.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const M 0)
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
      (by simp [φ, exp_zero_smul])
  have hderiv_zero : HasDerivAt f tr 0 := by
    have hf_eq : f = fun u : ℝ => ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) *
        ∏ i : Fin d, LinearMap.toMatrix b b (NormedSpace.exp (u • M)).toLinearMap (σ i) i := by
      ext u; dsimp [f]; rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
      exact Finset.sum_congr rfl fun _ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [hf_eq]
    have hterm : ∀ σ : Equiv.Perm (Fin d),
        HasDerivAt (fun u : ℝ => (Equiv.Perm.sign σ : ℝ) *
            ∏ i : Fin d, LinearMap.toMatrix b b (NormedSpace.exp (u • M)).toLinearMap (σ i) i)
          (if σ = 1 then tr else 0) 0 := by
      intro σ
      have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin d)))
        (fun i _ => hmat_deriv (σ i) i)
      refine (hprod.const_mul (Equiv.Perm.sign σ : ℝ)).congr_deriv ?_
      have h0 : ∀ i j : Fin d,
          LinearMap.toMatrix b b (NormedSpace.exp ((0 : ℝ) • M)).toLinearMap i j =
            if i = j then 1 else 0 := fun i j => by
        rw [exp_zero_smul]; change LinearMap.toMatrix b b LinearMap.id i j = _
        rw [LinearMap.toMatrix_id, Matrix.one_apply]
      simp_rw [smul_eq_mul, h0]
      by_cases hσ : σ = 1
      · subst hσ
        simp only [↓reduceIte, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
          Equiv.Perm.coe_one, id_eq, Finset.prod_const_one]
        dsimp [tr]
        rw [LinearMap.trace_eq_matrix_trace ℝ b]
        rfl
      · simp only [hσ, ↓reduceIte]
        obtain ⟨k, hk⟩ : ∃ k : Fin d, σ k ≠ k := by by_contra h; push Not at h; exact hσ (Equiv.ext h)
        have hσk : σ (σ k) ≠ σ k := fun h => hk (σ.injective h)
        have hsum0 : ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, (if σ j = j then (1 : ℝ) else 0)) *
            LinearMap.toMatrix b b M.toLinearMap (σ i) i = 0 := Finset.sum_eq_zero fun i _ => by
          have hprod0 : ∏ j ∈ Finset.univ.erase i, (if σ j = j then (1 : ℝ) else 0) = 0 := by
            by_cases hik : i = k
            · exact Finset.prod_eq_zero (i := σ k) (Finset.mem_erase.mpr ⟨hik ▸ hk, Finset.mem_univ _⟩) (by simp [hσk])
            · exact Finset.prod_eq_zero (i := k) (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ _⟩) (by simp [hk])
          rw [hprod0, zero_mul]
        rw [hsum0, mul_zero]
    simpa using HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin d)))) (fun σ _ => hterm σ)
  have hderiv_all : ∀ u : ℝ, HasDerivAt f (f u * tr) u := fun u => by
    let shift : ℝ → ℝ := fun x => x - u
    have h1 : HasDerivAt (fun h : ℝ => f (u + h)) (f u * tr) (shift u) := by
      dsimp only [shift]; rw [sub_self]
      exact (hderiv_zero.const_mul (f u)).congr_of_eventuallyEq (Eventually.of_forall (hf_add u))
    have hsub : HasDerivAt shift 1 u := (hasDerivAt_id u).sub_const u
    exact ((h1.comp u hsub).congr_of_eventuallyEq
      (Eventually.of_forall fun x => by dsimp only [comp_apply, shift]; rw [add_sub_cancel])).congr_deriv (mul_one _)
  let g : ℝ → ℝ := fun u => f u * exp (-(u * tr))
  have hg_deriv : ∀ u : ℝ, HasDerivAt g 0 u := fun u => by
    have hlin : HasDerivAt (fun x : ℝ => -(x * tr)) (-tr) u :=
      (((hasDerivAt_id u).const_mul (-tr)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by dsimp only [id_eq]; ring)).congr_deriv (by ring)
    exact ((hderiv_all u).mul hlin.exp).congr_deriv (by ring)
  have hg_const := is_const_of_deriv_eq_zero (fun u => (hg_deriv u).differentiableAt)
    (fun u => (hg_deriv u).deriv) t 0
  rw [show g 0 = 1 by simp [g, hf0]] at hg_const
  dsimp [g] at hg_const
  calc f t = f t * exp (-(t * tr)) * exp (t * tr) := by
        rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    _ = exp (t * tr) := by rw [hg_const, one_mul]

theorem det_exp_eq_one_of_trace_zero {d : ℕ}
    (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) M.toLinearMap = 0) (t : ℝ) :
    LinearMap.det (NormedSpace.exp (t • M)).toLinearMap = 1 := by
  rw [det_exp_eq_exp_trace, htr, mul_zero, exp_zero]

/-! ### Section 3: Smoothness, iteratedFDeriv bounds, and dyadic shell decomposition -/

def tailKVec (m : ℕ) (s L : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ := tailK s L ‖x‖

def shellKVec (m : ℕ) (s a b : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ := shellK s a b ‖x‖

private lemma contDiff_top_laplace_Ioo {s B : ℝ} (hs : 0 < s) (hB : 0 < B)
    {S : Set ℝ} (hSm : MeasurableSet S) (hSB : S ⊆ Ioo 0 B) :
    ContDiff ℝ ⊤ (fun w : ℝ => (Gamma (s / 2))⁻¹ * ∫ a in S, exp (-a * w) * a ^ (s / 2 - 1)) := by
  have hint_a : IntegrableOn (fun a : ℝ => a ^ (s / 2 - 1)) S volume :=
    (integrableOn_rpow_Ioo (half_pos hs) hB).mono_set hSB
  have han : AnalyticOnNhd ℝ (fun w : ℝ =>
      (Gamma (s / 2))⁻¹ * ∫ a in S, exp (-a * w) * a ^ (s / 2 - 1)) univ := by
    intro w₀ _
    let c : ℕ → ℝ := fun n => (Gamma (s / 2))⁻¹ * ((-1 : ℝ) ^ n / (n.factorial : ℝ)) *
      ∫ a in S, exp (-a * w₀) * a ^ (s / 2 - 1) * a ^ n
    let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
    have hexp_pt : ∀ (n : ℕ) {a : ℝ}, a ∈ S → exp (-a * w₀) * a ^ n ≤ exp (B * |w₀|) * B ^ n := by
      intro n a ha; have haB := hSB ha
      have h1 : exp (-a * w₀) ≤ exp (B * |w₀|) := exp_le_exp.mpr <| by
        have hle1 : -a * w₀ ≤ a * |w₀| := by
          rw [show -a * w₀ = a * (-w₀) by ring]; exact mul_le_mul_of_nonneg_left (neg_le_abs w₀) haB.1.le
        linarith [mul_le_mul_of_nonneg_right haB.2.le (abs_nonneg w₀)]
      exact mul_le_mul h1 (pow_le_pow_left₀ haB.1.le haB.2.le n) (pow_nonneg haB.1.le _) (exp_pos _).le
    have hmeas_n : ∀ n : ℕ, AEStronglyMeasurable
        (fun a : ℝ => exp (-a * w₀) * a ^ (s / 2 - 1) * a ^ n) (volume.restrict S) := fun n =>
      ((continuous_exp.comp ((continuous_id.neg).mul continuous_const)).aestronglyMeasurable.mul
        hint_a.aestronglyMeasurable).mul (continuous_pow n).aestronglyMeasurable
    have hpt_n : ∀ (n : ℕ) {a : ℝ}, a ∈ S →
        ‖exp (-a * w₀) * a ^ (s / 2 - 1) * a ^ n‖ ≤ (exp (B * |w₀|) * B ^ n) * a ^ (s / 2 - 1) := by
      intro n a ha; have haB := hSB ha
      rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg haB.1.le _))
        (pow_nonneg haB.1.le _))]
      nlinarith [hexp_pt n ha, rpow_nonneg haB.1.le (s / 2 - 1)]
    have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
      refine FormalMultilinearSeries.le_radius_of_bound p
        (|(Gamma (s / 2))⁻¹| * exp (B * |w₀|) * (∫ a in S, a ^ (s / 2 - 1)) * exp B) fun n => ?_
      have hpn : ‖p n‖ ≤ |c n| := by
        dsimp [p, FormalMultilinearSeries.ofScalars]; rw [norm_smul, norm_eq_abs]
        exact le_trans (mul_le_mul_of_nonneg_left ContinuousMultilinearMap.norm_mkPiAlgebraFin_le (abs_nonneg _)) (mul_one _).le
      have hint_n : IntegrableOn (fun a : ℝ => exp (-a * w₀) * a ^ (s / 2 - 1) * a ^ n) S volume :=
        (hint_a.const_mul (exp (B * |w₀|) * B ^ n)).mono' (hmeas_n n)
          (ae_restrict_of_forall_mem hSm fun _ ha => hpt_n n ha)
      have hI_bd : |∫ a in S, exp (-a * w₀) * a ^ (s / 2 - 1) * a ^ n| ≤
          exp (B * |w₀|) * B ^ n * ∫ a in S, a ^ (s / 2 - 1) := by
        calc |∫ a in S, exp (-a * w₀) * a ^ (s / 2 - 1) * a ^ n|
            = ‖∫ a in S, exp (-a * w₀) * a ^ (s / 2 - 1) * a ^ n‖ := (norm_eq_abs _).symm
          _ ≤ ∫ a in S, ‖exp (-a * w₀) * a ^ (s / 2 - 1) * a ^ n‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ a in S, (exp (B * |w₀|) * B ^ n) * a ^ (s / 2 - 1) :=
              setIntegral_mono_on hint_n.norm (hint_a.const_mul _) hSm fun _ ha => hpt_n n ha
          _ = exp (B * |w₀|) * B ^ n * ∫ a in S, a ^ (s / 2 - 1) := integral_const_mul _ _
      have hI_nn : 0 ≤ ∫ a in S, a ^ (s / 2 - 1) := setIntegral_nonneg hSm fun _ ha => rpow_nonneg (hSB ha).1.le _
      have hc_bd : |c n| ≤ |(Gamma (s / 2))⁻¹| * exp (B * |w₀|) * (∫ a in S, a ^ (s / 2 - 1)) *
          (B ^ n / (n.factorial : ℝ)) := by
        dsimp [c]; rw [abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ))]
        calc |(Gamma (s / 2))⁻¹| * (1 / (n.factorial : ℝ)) * |∫ a in S, exp (-a * w₀) * a ^ (s / 2 - 1) * a ^ n|
            ≤ |(Gamma (s / 2))⁻¹| * (1 / (n.factorial : ℝ)) * (exp (B * |w₀|) * B ^ n * ∫ a in S, a ^ (s / 2 - 1)) :=
              mul_le_mul_of_nonneg_left hI_bd (by positivity)
          _ = |(Gamma (s / 2))⁻¹| * exp (B * |w₀|) * (∫ a in S, a ^ (s / 2 - 1)) * (B ^ n / (n.factorial : ℝ)) := by ring
      calc ‖p n‖ * (1 : ℝ≥0) ^ n = ‖p n‖ := by simp
        _ ≤ |(Gamma (s / 2))⁻¹| * exp (B * |w₀|) * (∫ a in S, a ^ (s / 2 - 1)) * exp B :=
            le_trans hpn (le_trans hc_bd (mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp B hB.le n) (by positivity)))
    refine ⟨p, 1, ⟨hrad, zero_lt_one, fun {y} _ => ?_⟩⟩
    have hsum_int : HasSum
        (fun n : ℕ => ∫ a in S, ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * y ^ n *
          (exp (-a * w₀) * a ^ (s / 2 - 1) * a ^ n))
        (∫ a in S, exp (-a * (w₀ + y)) * a ^ (s / 2 - 1)) := by
      let bound : ℕ → ℝ → ℝ := fun n a => exp (B * |w₀|) * ((B * |y|) ^ n / (n.factorial : ℝ)) * a ^ (s / 2 - 1)
      refine hasSum_integral_of_dominated_convergence (bound := bound)
        (fun n => (hmeas_n n).const_mul _) ?_ ?_ ?_ ?_
      · intro n; filter_upwards [ae_restrict_mem hSm] with a ha; have haB := hSB ha
        rw [norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ)), abs_pow,
          abs_of_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg haB.1.le _)) (pow_nonneg haB.1.le _))]
        dsimp [bound]; rw [mul_pow]
        have hstep := mul_le_mul_of_nonneg_right (hexp_pt n ha)
          (mul_nonneg (by positivity : (0 : ℝ) ≤ |y| ^ n / (n.factorial : ℝ))
            (rpow_nonneg haB.1.le (s / 2 - 1)))
        linarith [show (1 / (n.factorial : ℝ)) * |y| ^ n * (exp (-a * w₀) * a ^ (s / 2 - 1) * a ^ n) =
            (exp (-a * w₀) * a ^ n) * ((|y| ^ n / (n.factorial : ℝ)) * a ^ (s / 2 - 1)) by ring,
          show (exp (B * |w₀|) * B ^ n) * ((|y| ^ n / (n.factorial : ℝ)) * a ^ (s / 2 - 1)) =
            exp (B * |w₀|) * (B ^ n * |y| ^ n / (n.factorial : ℝ)) * a ^ (s / 2 - 1) by ring]
      · filter_upwards [ae_restrict_mem hSm] with a _
        simpa [bound, mul_assoc] using
          ((summable_pow_div_factorial (B * |y|)).mul_left (exp (B * |w₀|))).mul_right (a ^ (s / 2 - 1))
      · have htsum_eq : (fun a : ℝ => ∑' n : ℕ, bound n a) =
            fun a => (exp (B * |w₀|) * exp (B * |y|)) * a ^ (s / 2 - 1) := by
          ext a
          have hexpBy : HasSum (fun n : ℕ => (B * |y|) ^ n / (n.factorial : ℝ)) (exp (B * |y|)) := by
            simpa [exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (B * |y|)
          exact ((hexpBy.mul_left (exp (B * |w₀|))).mul_right (a ^ (s / 2 - 1))).tsum_eq
        rw [htsum_eq]; exact hint_a.const_mul _
      · filter_upwards [ae_restrict_mem hSm] with a _
        have hexp : HasSum (fun n : ℕ => (-a * y) ^ n / (n.factorial : ℝ)) (exp (-a * y)) := by
          simpa [exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-a * y)
        have hmul := hexp.mul_right (exp (-a * w₀) * a ^ (s / 2 - 1))
        rw [show exp (-a * y) * (exp (-a * w₀) * a ^ (s / 2 - 1)) =
            exp (-a * (w₀ + y)) * a ^ (s / 2 - 1) by rw [← mul_assoc, ← exp_add]; congr 2; ring] at hmul
        refine hmul.congr_fun fun n => ?_
        rw [show (-a * y) ^ n = (-1 : ℝ) ^ n * a ^ n * y ^ n by
          rw [show -a * y = (-1 : ℝ) * a * y by ring, mul_pow, mul_pow]]; ring
    refine (hsum_int.mul_left (Gamma (s / 2))⁻¹).congr_fun fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, integral_const_mul]; dsimp [c]; ring
  exact han.contDiff

theorem tailKVec_contDiff {m : ℕ} {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    ContDiff ℝ ⊤ (tailKVec m s L) :=
  (contDiff_top_laplace_Ioo hs (rpow_pos_of_pos hL _) measurableSet_Ioo Subset.rfl).comp (contDiff_norm_sq ℝ)

theorem shellKVec_contDiff {m : ℕ} {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b) :
    ContDiff ℝ ⊤ (shellKVec m s a b) :=
  (contDiff_top_laplace_Ioo hs (lt_of_lt_of_le ha hab) measurableSet_Ioo
    (fun _ ht => ⟨lt_trans ha ht.1, ht.2⟩)).comp (contDiff_norm_sq ℝ)

theorem tailKVec_contDiff_infty {m : ℕ} {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    ContDiff ℝ ∞ (tailKVec m s L) :=
  (tailKVec_contDiff hs hL).of_le le_top

theorem shellKVec_contDiff_infty {m : ℕ} {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b) :
    ContDiff ℝ ∞ (shellKVec m s a b) :=
  (shellKVec_contDiff hs ha hab).of_le le_top

private lemma clm_iteratedFDeriv_ge_two {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {j : ℕ} (hj : 2 ≤ j) (y : E) :
    ‖iteratedFDeriv ℝ j L y‖ = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r)]; simp

private lemma gaussian_iteratedFDeriv_bound (m : ℕ) :
    ∀ (k : ℕ) (c : ℝ), 0 < c → c < 1 →
      ∃ C > 0, ∀ y : Vec m,
        ‖iteratedFDeriv ℝ k (fun x : Vec m => exp (-‖x‖ ^ 2)) y‖ ≤ C * exp (-c * ‖y‖ ^ 2) := by
  let g : Vec m → ℝ := fun x => exp (-‖x‖ ^ 2)
  have hg_cd : ContDiff ℝ ⊤ g := contDiff_exp.comp (contDiff_norm_sq ℝ).neg
  let L : Vec m →L[ℝ] (Vec m →L[ℝ] ℝ) := (-2 : ℝ) • innerSL ℝ (E := Vec m)
  have hg_fderiv : fderiv ℝ g = fun x => g x • L x := by
    funext x
    have hd_neg : HasFDerivAt (fun y : Vec m => -‖y‖ ^ 2) (L x) x := by
      have h1 : HasFDerivAt (fun y : Vec m => -‖y‖ ^ 2)
          (-(2 • innerSL ℝ (E := Vec m) x)) x :=
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg
      refine h1.congr_fderiv ?_
      ext w
      simp [L, smul_apply, nsmul_eq_mul]
      rw [show ((innerSL ℝ (E := Vec m)) x) w = inner ℝ x w from rfl]
    exact hd_neg.exp.fderiv
  have hL_norm : ∀ y : Vec m, ‖L y‖ ≤ 2 * ‖y‖ := fun y =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
      change ‖-2 * inner ℝ y v‖ ≤ 2 * ‖y‖ * ‖v‖
      rw [norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y v) (by norm_num)
  have hL_deriv1 : ∀ y : Vec m, ‖iteratedFDeriv ℝ 1 L y‖ ≤ 2 := fun y => by
    rw [norm_iteratedFDeriv_one, L.fderiv]; exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) hL_norm
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro c hc hc1
    cases k with
    | zero =>
      refine ⟨1, zero_lt_one, fun y => ?_⟩
      rw [norm_iteratedFDeriv_zero, norm_eq_abs, abs_of_nonneg (exp_pos _).le, one_mul]
      exact exp_le_exp.mpr (by nlinarith [sq_nonneg ‖y‖])
    | succ n =>
      let c' : ℝ := (c + 1) / 2
      have hδ : 0 < c' - c := by dsimp [c']; linarith
      obtain ⟨C₀, hC₀, hbd₀⟩ := ih n (Nat.lt_succ_self n) c' (by dsimp [c']; linarith) (by dsimp [c']; linarith)
      have habsorb : ∀ y : Vec m, C₀ * exp (-c' * ‖y‖ ^ 2) * (2 * ‖y‖) ≤
          (2 * C₀ / sqrt (c' - c)) * exp (-c * ‖y‖ ^ 2) := by
        intro y
        set α := sqrt (c' - c)
        have hα : 0 < α := sqrt_pos.mpr hδ
        have hle : α * ‖y‖ ≤ exp ((α * ‖y‖) ^ 2) := by
          nlinarith [add_one_le_exp ((α * ‖y‖) ^ 2), sq_nonneg (α * ‖y‖ - 1)]
        have hprod : α * ‖y‖ * exp (-((α * ‖y‖) ^ 2)) ≤ 1 := by
          rw [exp_neg]
          have h1 := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (exp_pos ((α * ‖y‖) ^ 2)).le)
          rw [mul_inv_cancel₀ (exp_pos ((α * ‖y‖) ^ 2)).ne'] at h1
          exact h1
        rw [show -((α * ‖y‖) ^ 2) = -(c' - c) * ‖y‖ ^ 2 by rw [mul_pow, sq_sqrt hδ.le]; ring] at hprod
        have hlin : ‖y‖ * exp (-(c' - c) * ‖y‖ ^ 2) ≤ 1 / α := by rw [le_div_iff₀ hα]; linarith
        have hsp : exp (-c' * ‖y‖ ^ 2) = exp (-(c' - c) * ‖y‖ ^ 2) * exp (-c * ‖y‖ ^ 2) := by
          rw [← exp_add]; congr 1; ring
        calc C₀ * exp (-c' * ‖y‖ ^ 2) * (2 * ‖y‖)
            = 2 * C₀ * (‖y‖ * exp (-(c' - c) * ‖y‖ ^ 2)) * exp (-c * ‖y‖ ^ 2) := by rw [hsp]; ring
          _ ≤ 2 * C₀ * (1 / α) * exp (-c * ‖y‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin (by positivity)) (exp_pos _).le
          _ = (2 * C₀ / α) * exp (-c * ‖y‖ ^ 2) := by ring
      cases n with
      | zero =>
        refine ⟨2 * C₀ / sqrt (c' - c), by positivity, fun y => ?_⟩
        rw [← norm_iteratedFDeriv_fderiv, hg_fderiv, norm_iteratedFDeriv_zero, norm_smul]
        exact le_trans (mul_le_mul (by simpa [g, norm_iteratedFDeriv_zero] using hbd₀ y) (hL_norm y)
          (norm_nonneg _) (by positivity)) (habsorb y)
      | succ p =>
        obtain ⟨C₁, hC₁, hbd₁⟩ := ih p (by omega) c' (by dsimp [c']; linarith) (by dsimp [c']; linarith)
        let C : ℝ := 2 * C₀ / sqrt (c' - c) + 2 * ((p + 1 : ℕ) : ℝ) * C₁
        refine ⟨C, by positivity, fun y => ?_⟩
        rw [← norm_iteratedFDeriv_fderiv, hg_fderiv]
        have hleib := norm_iteratedFDeriv_smul_le hg_cd L.contDiff y (n := p + 1) le_top
        have hsum_split : ∑ i ∈ Finset.range (p + 2),
            ((p + 1).choose i : ℝ) * ‖iteratedFDeriv ℝ i g y‖ * ‖iteratedFDeriv ℝ (p + 1 - i) L y‖ =
            ‖iteratedFDeriv ℝ (p + 1) g y‖ * ‖iteratedFDeriv ℝ 0 L y‖ +
            ((p + 1 : ℕ) : ℝ) * ‖iteratedFDeriv ℝ p g y‖ * ‖iteratedFDeriv ℝ 1 L y‖ := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hrest : ∑ i ∈ Finset.range p,
              ((p + 1).choose i : ℝ) * ‖iteratedFDeriv ℝ i g y‖ * ‖iteratedFDeriv ℝ (p + 1 - i) L y‖ = 0 :=
            Finset.sum_eq_zero fun i hi => by
              have hi' : i < p := Finset.mem_range.mp hi; rw [clm_iteratedFDeriv_ge_two L (by omega) y, mul_zero]
          rw [hrest, zero_add, Nat.choose_self, Nat.sub_self, Nat.choose_succ_self_right,
            show p + 1 - p = 1 by omega]; push_cast; ring
        rw [hsum_split] at hleib
        have ht1 : ‖iteratedFDeriv ℝ (p + 1) g y‖ * ‖iteratedFDeriv ℝ 0 L y‖ ≤
            (2 * C₀ / sqrt (c' - c)) * exp (-c * ‖y‖ ^ 2) := by
          rw [norm_iteratedFDeriv_zero]
          exact le_trans (mul_le_mul (hbd₀ y) (hL_norm y) (norm_nonneg _) (by positivity)) (habsorb y)
        have ht2 : ((p + 1 : ℕ) : ℝ) * ‖iteratedFDeriv ℝ p g y‖ * ‖iteratedFDeriv ℝ 1 L y‖ ≤
            (2 * ((p + 1 : ℕ) : ℝ) * C₁) * exp (-c * ‖y‖ ^ 2) := by
          have hexp_le : exp (-c' * ‖y‖ ^ 2) ≤ exp (-c * ‖y‖ ^ 2) := exp_le_exp.mpr (by nlinarith [sq_nonneg ‖y‖])
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hbd₁ y) (Nat.cast_nonneg (p + 1))) (hL_deriv1 y)
            (norm_nonneg _) (by positivity)
          have h2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hC₁.le) (Nat.cast_nonneg (p + 1)))
            (by norm_num : (0 : ℝ) ≤ 2)
          dsimp only [g]; linarith
        have hsum_le : ‖iteratedFDeriv ℝ (p + 1) (fun x => g x • L x) y‖ ≤
            (2 * C₀ / sqrt (c' - c)) * exp (-c * ‖y‖ ^ 2) +
            (2 * ((p + 1 : ℕ) : ℝ) * C₁) * exp (-c * ‖y‖ ^ 2) := by linarith
        simpa [C, add_mul] using hsum_le

private lemma scaled_gaussian_iteratedFDeriv_bound (m k : ℕ) :
    ∃ C > 0, ∀ {a : ℝ}, 0 < a → ∀ x : Vec m,
      ‖iteratedFDeriv ℝ k (fun y : Vec m => exp (-a * ‖y‖ ^ 2)) x‖ ≤
        C * a ^ ((k : ℝ) / 2) * exp (-a * ‖x‖ ^ 2 / 2) := by
  obtain ⟨C, hC, hbd⟩ := gaussian_iteratedFDeriv_bound m k (1 / 2) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun {a} ha x => ?_⟩
  let g : Vec m → ℝ := fun y => exp (-‖y‖ ^ 2)
  have hg_cd : ContDiff ℝ ⊤ g := contDiff_exp.comp (contDiff_norm_sq ℝ).neg
  let T : Vec m →L[ℝ] Vec m := sqrt a • ContinuousLinearMap.id ℝ (Vec m)
  have hEq : (fun y : Vec m => exp (-a * ‖y‖ ^ 2)) = g ∘ T := by
    ext y; simp only [comp_apply, g, T, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      norm_eq_abs, abs_of_nonneg (sqrt_nonneg a), mul_pow, sq_sqrt ha.le]; congr 1; ring
  rw [hEq, T.iteratedFDeriv_comp_right hg_cd x le_top]
  have hT_le : ‖T‖ ≤ sqrt a := ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg a) fun y => by
    simp [T, norm_smul, norm_eq_abs, abs_of_nonneg (sqrt_nonneg a)]
  have hnorm_comp : ‖(iteratedFDeriv ℝ k g (T x)).compContinuousLinearMap fun _ => T‖ ≤
      ‖iteratedFDeriv ℝ k g (T x)‖ * (sqrt a) ^ k :=
    le_trans (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hT_le k) (norm_nonneg _))
  have hsqrt_pow : (sqrt a) ^ k = a ^ ((k : ℝ) / 2) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul ha.le]; congr 1; ring
  have hTx : ‖T x‖ ^ 2 = a * ‖x‖ ^ 2 := by
    simp [T, norm_smul, norm_eq_abs, abs_of_nonneg (sqrt_nonneg a), mul_pow, sq_sqrt ha.le]
  calc ‖(iteratedFDeriv ℝ k g (T x)).compContinuousLinearMap fun _ => T‖
      ≤ ‖iteratedFDeriv ℝ k g (T x)‖ * a ^ ((k : ℝ) / 2) := by rw [← hsqrt_pow]; exact hnorm_comp
    _ ≤ (C * exp (-(1 / 2) * ‖T x‖ ^ 2)) * a ^ ((k : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (hbd (T x)) (rpow_nonneg ha.le _)
    _ = C * a ^ ((k : ℝ) / 2) * exp (-a * ‖x‖ ^ 2 / 2) := by
        rw [hTx, show -(1 / 2 : ℝ) * (a * ‖x‖ ^ 2) = -a * ‖x‖ ^ 2 / 2 by ring]; ring

private lemma aestronglyMeasurable_iteratedFDeriv_gaussian {m : ℕ} {s B : ℝ} {S : Set ℝ}
    (hSm : MeasurableSet S) (hSB : S ⊆ Ioo 0 B) (k : ℕ) (x : Vec m) :
    AEStronglyMeasurable
      (fun a : ℝ => a ^ (s / 2 - 1) • iteratedFDeriv ℝ k (fun y : Vec m => exp (-a * ‖y‖ ^ 2)) x)
      (volume.restrict S) := by
  let g : Vec m → ℝ := fun y => exp (-‖y‖ ^ 2)
  have hg_cd : ContDiff ℝ ⊤ g := contDiff_exp.comp (contDiff_norm_sq ℝ).neg
  have hcont_on : ContinuousOn
      (fun a : ℝ => a ^ (s / 2 - 1) • iteratedFDeriv ℝ k (fun y : Vec m => exp (-a * ‖y‖ ^ 2)) x) (Ioi 0) := by
    have hEq : EqOn
        (fun a : ℝ => a ^ (s / 2 - 1) • iteratedFDeriv ℝ k (fun y : Vec m => exp (-a * ‖y‖ ^ 2)) x)
        (fun a : ℝ => (a ^ (s / 2 - 1) * (sqrt a) ^ k) • iteratedFDeriv ℝ k g (sqrt a • x)) (Ioi 0) := by
      intro a ha; have ha0 : 0 < a := ha; dsimp only
      let T : Vec m →L[ℝ] Vec m := sqrt a • ContinuousLinearMap.id ℝ (Vec m)
      have hcomp_eq : (fun y : Vec m => exp (-a * ‖y‖ ^ 2)) = g ∘ T := by
        ext y; simp only [comp_apply, g, T, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
          norm_eq_abs, abs_of_nonneg (sqrt_nonneg a), mul_pow, sq_sqrt ha0.le]; congr 1; ring
      rw [hcomp_eq, T.iteratedFDeriv_comp_right hg_cd x le_top]
      ext v
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, T, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousMultilinearMap.map_smul_univ,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    have h1 : ContinuousOn (fun a : ℝ => a ^ (s / 2 - 1) * (sqrt a) ^ k) (Ioi 0) := fun a ha =>
      ((continuousAt_rpow_const a (s / 2 - 1) (Or.inl ha.ne')).mul ((continuous_sqrt.pow k).continuousAt)).continuousWithinAt
    exact ContinuousOn.congr (h1.smul ((hg_cd.continuous_iteratedFDeriv (m := k) le_top).comp
      (continuous_sqrt.smul continuous_const)).continuousOn) hEq
  exact (hcont_on.mono fun _ ha => (hSB ha).1).aestronglyMeasurable hSm

private lemma rpow_mul_scaled_le {m : ℕ} {s C a : ℝ} {j : ℕ} {x : Vec m} (hC : 0 < C) (ha : 0 < a)
    {v : ℝ} (hv : v ≤ C * a ^ ((j : ℝ) / 2) * exp (-a * ‖x‖ ^ 2 / 2)) :
    a ^ (s / 2 - 1) * v ≤ C * a ^ ((s + (j : ℝ)) / 2 - 1) := by
  have h2 : exp (-a * ‖x‖ ^ 2 / 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
  have hapow : a ^ (s / 2 - 1) * a ^ ((j : ℝ) / 2) = a ^ ((s + (j : ℝ)) / 2 - 1) := by
    rw [← rpow_add ha]; congr 1; ring
  have hCpos : 0 ≤ C * a ^ ((j : ℝ) / 2) := mul_nonneg hC.le (rpow_nonneg ha.le _)
  have ha_nn : 0 ≤ a ^ (s / 2 - 1) := rpow_nonneg ha.le _
  calc a ^ (s / 2 - 1) * v
      ≤ a ^ (s / 2 - 1) * (C * a ^ ((j : ℝ) / 2) * exp (-a * ‖x‖ ^ 2 / 2)) := mul_le_mul_of_nonneg_left hv ha_nn
    _ ≤ a ^ (s / 2 - 1) * (C * a ^ ((j : ℝ) / 2) * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hCpos) ha_nn
    _ = C * (a ^ (s / 2 - 1) * a ^ ((j : ℝ) / 2)) := by ring
    _ = C * a ^ ((s + (j : ℝ)) / 2 - 1) := by rw [hapow]

private lemma iteratedFDeriv_gaussian_integral {m : ℕ} {s B : ℝ} (hs : 0 < s) (hB : 0 < B)
    {S : Set ℝ} (hSm : MeasurableSet S) (hSB : S ⊆ Ioo 0 B) :
    ∀ (k : ℕ) (x : Vec m),
      iteratedFDeriv ℝ k (fun y : Vec m => ∫ a in S, exp (-a * ‖y‖ ^ 2) * a ^ (s / 2 - 1)) x =
        ∫ a in S, a ^ (s / 2 - 1) • iteratedFDeriv ℝ k (fun y : Vec m => exp (-a * ‖y‖ ^ 2)) x := by
  have hG := Gamma_pos_of_pos (half_pos hs)
  have hI_cd : ContDiff ℝ ⊤ (fun y : Vec m => ∫ a in S, exp (-a * ‖y‖ ^ 2) * a ^ (s / 2 - 1)) := by
    have h1 : ContDiff ℝ ⊤ (fun y : Vec m =>
        Gamma (s / 2) * ((Gamma (s / 2))⁻¹ * ∫ a in S, exp (-a * ‖y‖ ^ 2) * a ^ (s / 2 - 1))) :=
      contDiff_const.mul ((contDiff_top_laplace_Ioo hs hB hSm hSB).comp (contDiff_norm_sq ℝ))
    have hEq : (fun y : Vec m => Gamma (s / 2) * ((Gamma (s / 2))⁻¹ * ∫ a in S, exp (-a * ‖y‖ ^ 2) * a ^ (s / 2 - 1))) =
        fun y : Vec m => ∫ a in S, exp (-a * ‖y‖ ^ 2) * a ^ (s / 2 - 1) := by
      ext y; exact mul_inv_cancel_left₀ hG.ne' _
    rwa [hEq] at h1
  have hga_cd : ∀ a : ℝ, ContDiff ℝ ⊤ (fun y : Vec m => exp (-a * ‖y‖ ^ 2)) :=
    fun _ => contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hint_iter : ∀ (j : ℕ) (x : Vec m),
      IntegrableOn (fun a : ℝ => a ^ (s / 2 - 1) •
        iteratedFDeriv ℝ j (fun y : Vec m => exp (-a * ‖y‖ ^ 2)) x) S volume := by
    intro j x; obtain ⟨Cj, hCj, hbdj⟩ := scaled_gaussian_iteratedFDeriv_bound m j
    have hpj : 0 < (s + (j : ℝ)) / 2 := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
    refine ((integrableOn_rpow_Ioo hpj hB).mono_set hSB |>.const_mul Cj).mono'
      (aestronglyMeasurable_iteratedFDeriv_gaussian hSm hSB j x) ?_
    filter_upwards [ae_restrict_mem hSm] with a ha
    rw [norm_smul, norm_eq_abs, abs_of_nonneg (rpow_nonneg (hSB ha).1.le _)]
    exact rpow_mul_scaled_le hCj (hSB ha).1 (hbdj (hSB ha).1 x)
  intro k; induction k with
  | zero =>
    intro x; let e := continuousMultilinearCurryFin0 ℝ (Vec m) ℝ; apply e.injective
    have hcomm := e.toContinuousLinearEquiv.integral_comp_comm (μ := volume.restrict S)
      (fun a : ℝ => a ^ (s / 2 - 1) • iteratedFDeriv ℝ 0 (fun y : Vec m => exp (-a * ‖y‖ ^ 2)) x)
    change e (iteratedFDeriv ℝ 0 _ x) = e.toContinuousLinearEquiv _; rw [← hcomm]
    simp only [e, LinearIsometryEquiv.coe_toContinuousLinearEquiv, continuousMultilinearCurryFin0_apply,
      iteratedFDeriv_zero_apply]
    exact setIntegral_congr_fun hSm fun _ _ => by simp [mul_comm]
  | succ k ih =>
    intro x
    ext v
    rw [ContinuousMultilinearMap.integral_apply (hint_iter (k + 1) x) v]
    let u : Vec m := v 0
    let w : Fin k → Vec m := Fin.tail v
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => Vec m) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Vec m) ℝ w
    let γ : ℝ → Vec m := fun t => x + t • u
    have hγ : ∀ t : ℝ, HasDerivAt γ u t := fun t => by
      simpa [γ] using ((hasDerivAt_id t).smul_const u).const_add x
    have hγ0 : γ 0 = x := by simp [γ]
    have hd_lhs : HasDerivAt
        (fun t : ℝ => iteratedFDeriv ℝ k (fun y : Vec m => ∫ a in S, exp (-a * ‖y‖ ^ 2) * a ^ (s / 2 - 1)) (γ t) w)
        (iteratedFDeriv ℝ (k + 1) (fun y : Vec m => ∫ a in S, exp (-a * ‖y‖ ^ 2) * a ^ (s / 2 - 1)) x v) 0 := by
      have hfdI : HasFDerivAt
          (iteratedFDeriv ℝ k (fun y : Vec m => ∫ a in S, exp (-a * ‖y‖ ^ 2) * a ^ (s / 2 - 1)))
          (fderiv ℝ (iteratedFDeriv ℝ k (fun y : Vec m => ∫ a in S, exp (-a * ‖y‖ ^ 2) * a ^ (s / 2 - 1))) x) (γ 0) := by
        rw [hγ0]
        exact (hI_cd.differentiable_iteratedFDeriv (m := k) (WithTop.coe_lt_top _)).differentiableAt.hasFDerivAt
      have h1 := (ev.hasFDerivAt.comp (γ 0) hfdI).comp_hasDerivAt 0 (hγ 0)
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      change fderiv ℝ (iteratedFDeriv ℝ k (fun y : Vec m => ∫ a in S, exp (-a * ‖y‖ ^ 2) * a ^ (s / 2 - 1))) x u w = _
      rw [iteratedFDeriv_succ_eq_comp_left, comp_apply, continuousMultilinearCurryLeftEquiv_symm_apply]
    let μ := volume.restrict S
    let φ : ℝ → ℝ → ℝ := fun t a =>
      (a ^ (s / 2 - 1) • iteratedFDeriv ℝ k (fun z : Vec m => exp (-a * ‖z‖ ^ 2)) (γ t)) w
    let φ' : ℝ → ℝ → ℝ := fun t a =>
      (a ^ (s / 2 - 1) • iteratedFDeriv ℝ (k + 1) (fun z : Vec m => exp (-a * ‖z‖ ^ 2)) (γ t)) v
    obtain ⟨C1, hC1, hbd1⟩ := scaled_gaussian_iteratedFDeriv_bound m (k + 1)
    have hp1 : 0 < (s + ((k + 1 : ℕ) : ℝ)) / 2 := by have : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _; linarith
    have hφ_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (φ t) μ :=
      Eventually.of_forall fun t => ev.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_iteratedFDeriv_gaussian hSm hSB k (γ t))
    have hφ_int : Integrable (φ 0) μ := ev.integrable_comp (hint_iter k (γ 0))
    have hφ'_meas : AEStronglyMeasurable (φ' 0) μ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) => Vec m) ℝ v).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_iteratedFDeriv_gaussian hSm hSB (k + 1) (γ 0))
    let Mv : ℝ := ∏ i : Fin (k + 1), ‖v i‖
    have hbound : ∀ᵐ a ∂μ, ∀ t ∈ (ball (0 : ℝ) 1), ‖φ' t a‖ ≤ (C1 * Mv) * a ^ ((s + ((k + 1 : ℕ) : ℝ)) / 2 - 1) := by
      filter_upwards [ae_restrict_mem hSm] with a ha t _
      have h1 : ‖φ' t a‖ ≤ ‖a ^ (s / 2 - 1) • iteratedFDeriv ℝ (k + 1) (fun z : Vec m => exp (-a * ‖z‖ ^ 2)) (γ t)‖ * Mv :=
        ContinuousMultilinearMap.le_opNorm _ v
      have h2 : ‖a ^ (s / 2 - 1) • iteratedFDeriv ℝ (k + 1) (fun z : Vec m => exp (-a * ‖z‖ ^ 2)) (γ t)‖ ≤
          C1 * a ^ ((s + ((k + 1 : ℕ) : ℝ)) / 2 - 1) := by
        rw [norm_smul, norm_eq_abs, abs_of_nonneg (rpow_nonneg (hSB ha).1.le _)]
        exact rpow_mul_scaled_le hC1 (hSB ha).1 (hbd1 (hSB ha).1 (γ t))
      have hMv_nn : 0 ≤ Mv := Finset.prod_nonneg fun _ _ => norm_nonneg _
      calc ‖φ' t a‖ ≤ (C1 * a ^ ((s + ((k + 1 : ℕ) : ℝ)) / 2 - 1)) * Mv :=
            le_trans h1 (mul_le_mul_of_nonneg_right h2 hMv_nn)
        _ = (C1 * Mv) * a ^ ((s + ((k + 1 : ℕ) : ℝ)) / 2 - 1) := by ring
    have hdiff : ∀ᵐ a ∂μ, ∀ t ∈ (ball (0 : ℝ) 1), HasDerivAt (fun τ => φ τ a) (φ' t a) t := by
      filter_upwards [ae_restrict_mem hSm] with a _ t _
      have hfd_a : HasFDerivAt
          (iteratedFDeriv ℝ k (fun z : Vec m => exp (-a * ‖z‖ ^ 2)))
          (fderiv ℝ (iteratedFDeriv ℝ k (fun z : Vec m => exp (-a * ‖z‖ ^ 2))) (γ t)) (γ t) :=
        ((hga_cd a).differentiable_iteratedFDeriv (m := k) (WithTop.coe_lt_top _)).differentiableAt.hasFDerivAt
      have h1 := (ev.hasFDerivAt.comp (γ t) (hfd_a.const_smul (a ^ (s / 2 - 1)))).comp_hasDerivAt t (hγ t)
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      dsimp only [φ', ev, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
      simp only [smul_apply, smul_eq_mul]
      rw [iteratedFDeriv_succ_eq_comp_left, comp_apply, continuousMultilinearCurryLeftEquiv_symm_apply]
    have hd_rhs := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds 0 zero_lt_one)
      hφ_meas hφ_int hφ'_meas hbound (((integrableOn_rpow_Ioo hp1 hB).mono_set hSB).const_mul (C1 * Mv)) hdiff).2
    have hEq_fn : (fun t : ℝ => iteratedFDeriv ℝ k (fun y : Vec m => ∫ a in S, exp (-a * ‖y‖ ^ 2) * a ^ (s / 2 - 1)) (γ t) w) =
        fun t : ℝ => ∫ a in S, φ t a := by
      ext t; rw [ih (γ t), ContinuousMultilinearMap.integral_apply (hint_iter k (γ t)) w]
    rw [hEq_fn] at hd_lhs
    have hres := hd_lhs.unique hd_rhs
    simpa [φ', hγ0] using hres

private lemma norm_iteratedFDeriv_gaussian_integral_le (m : ℕ) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    ∃ C > 0, ∀ {B : ℝ}, 0 < B → ∀ {S : Set ℝ}, MeasurableSet S → S ⊆ Ioo 0 B →
      ∀ x : Vec m,
        ‖iteratedFDeriv ℝ k
          (fun y : Vec m => (Gamma (s / 2))⁻¹ * ∫ a in S, exp (-a * ‖y‖ ^ 2) * a ^ (s / 2 - 1)) x‖ ≤
          C * ∫ a in S, a ^ ((s + (k : ℝ)) / 2 - 1) * exp (-a * ‖x‖ ^ 2 / 2) := by
  have hG := Gamma_pos_of_pos (half_pos hs)
  obtain ⟨Ck, hCk, hbd⟩ := scaled_gaussian_iteratedFDeriv_bound m k
  refine ⟨(Gamma (s / 2))⁻¹ * Ck, by positivity, fun {B} hB {S} hSm hSB x => ?_⟩
  have h1 : ContDiff ℝ ⊤ (fun y : Vec m =>
      Gamma (s / 2) * ((Gamma (s / 2))⁻¹ * ∫ a in S, exp (-a * ‖y‖ ^ 2) * a ^ (s / 2 - 1))) :=
    contDiff_const.mul ((contDiff_top_laplace_Ioo hs hB hSm hSB).comp (contDiff_norm_sq ℝ))
  have hcd_int : ContDiff ℝ ⊤ (fun y : Vec m => ∫ a in S, exp (-a * ‖y‖ ^ 2) * a ^ (s / 2 - 1)) := by
    have hEq : (fun y : Vec m => Gamma (s / 2) * ((Gamma (s / 2))⁻¹ * ∫ a in S, exp (-a * ‖y‖ ^ 2) * a ^ (s / 2 - 1))) =
        fun y : Vec m => ∫ a in S, exp (-a * ‖y‖ ^ 2) * a ^ (s / 2 - 1) := by
      ext y; exact mul_inv_cancel_left₀ hG.ne' _
    rwa [hEq] at h1
  have hsmul : iteratedFDeriv ℝ k
      (fun y : Vec m => (Gamma (s / 2))⁻¹ * ∫ a in S, exp (-a * ‖y‖ ^ 2) * a ^ (s / 2 - 1)) x =
      (Gamma (s / 2))⁻¹ • iteratedFDeriv ℝ k
        (fun y : Vec m => ∫ a in S, exp (-a * ‖y‖ ^ 2) * a ^ (s / 2 - 1)) x :=
    iteratedFDeriv_const_smul_apply' (a := (Gamma (s / 2))⁻¹)
      (f := fun y : Vec m => ∫ a in S, exp (-a * ‖y‖ ^ 2) * a ^ (s / 2 - 1)) (hcd_int.contDiffAt.of_le le_top)
  rw [hsmul, norm_smul, norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hG.le),
    iteratedFDeriv_gaussian_integral hs hB hSm hSB k x]
  have hp : 0 < (s + (k : ℝ)) / 2 := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hint_rhs : IntegrableOn (fun a : ℝ => a ^ ((s + (k : ℝ)) / 2 - 1) * exp (-a * ‖x‖ ^ 2 / 2)) S volume :=
    (integrableOn_exp_mul_rpow_Ioo hp hB (w := ‖x‖ ^ 2 / 2) (by positivity) hSm hSB).congr
      (ae_restrict_of_forall_mem hSm fun _ _ => by
        dsimp only; rw [show -_ * (‖x‖ ^ 2 / 2) = -_ * ‖x‖ ^ 2 / 2 by ring, mul_comm])
  have hpt : ∀ a ∈ S, ‖a ^ (s / 2 - 1) • iteratedFDeriv ℝ k (fun y => exp (-a * ‖y‖ ^ 2)) x‖ ≤
      Ck * (a ^ ((s + (k : ℝ)) / 2 - 1) * exp (-a * ‖x‖ ^ 2 / 2)) := fun a ha => by
    have haB := hSB ha
    rw [norm_smul, norm_eq_abs, abs_of_nonneg (rpow_nonneg haB.1.le _)]
    have hapow : a ^ (s / 2 - 1) * a ^ ((k : ℝ) / 2) = a ^ ((s + (k : ℝ)) / 2 - 1) := by
      rw [← rpow_add haB.1]; congr 1; ring
    calc a ^ (s / 2 - 1) * ‖iteratedFDeriv ℝ k (fun y => exp (-a * ‖y‖ ^ 2)) x‖
        ≤ a ^ (s / 2 - 1) * (Ck * a ^ ((k : ℝ) / 2) * exp (-a * ‖x‖ ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (hbd haB.1 x) (rpow_nonneg haB.1.le _)
      _ = Ck * ((a ^ (s / 2 - 1) * a ^ ((k : ℝ) / 2)) * exp (-a * ‖x‖ ^ 2 / 2)) := by ring
      _ = Ck * (a ^ ((s + (k : ℝ)) / 2 - 1) * exp (-a * ‖x‖ ^ 2 / 2)) := by rw [hapow]
  have hint_norm : IntegrableOn
      (fun a : ℝ => ‖a ^ (s / 2 - 1) • iteratedFDeriv ℝ k (fun y => exp (-a * ‖y‖ ^ 2)) x‖) S volume :=
    (hint_rhs.const_mul Ck).mono' (aestronglyMeasurable_iteratedFDeriv_gaussian hSm hSB k x).norm
      (ae_restrict_of_forall_mem hSm fun a ha => by rw [norm_norm]; exact hpt a ha)
  calc (Gamma (s / 2))⁻¹ * ‖∫ a in S, a ^ (s / 2 - 1) • iteratedFDeriv ℝ k (fun y => exp (-a * ‖y‖ ^ 2)) x‖
      ≤ (Gamma (s / 2))⁻¹ * ∫ a in S, ‖a ^ (s / 2 - 1) • iteratedFDeriv ℝ k (fun y => exp (-a * ‖y‖ ^ 2)) x‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hG.le)
    _ ≤ (Gamma (s / 2))⁻¹ * ∫ a in S, Ck * (a ^ ((s + (k : ℝ)) / 2 - 1) * exp (-a * ‖x‖ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_norm (hint_rhs.const_mul Ck) hSm hpt) (inv_nonneg.mpr hG.le)
    _ = ((Gamma (s / 2))⁻¹ * Ck) * ∫ a in S, a ^ ((s + (k : ℝ)) / 2 - 1) * exp (-a * ‖x‖ ^ 2 / 2) := by
        rw [integral_const_mul, mul_assoc]

theorem tailKVec_iteratedFDeriv_bound (m : ℕ) (s : ℝ) (k : ℕ) (hs : 0 < s) :
    ∃ C > 0, ∀ L > 0, ∀ x : EuclideanSpace ℝ (Fin m),
      ‖iteratedFDeriv ℝ k (tailKVec m s L) x‖ ≤ C * (L + ‖x‖) ^ (-s - (k : ℝ)) := by
  have hp : 0 < (s + (k : ℝ)) / 2 := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hGp := Gamma_pos_of_pos hp
  obtain ⟨C0, hC0, hbase⟩ := norm_iteratedFDeriv_gaussian_integral_le m hs k
  let M : ℝ := max (2 / (s + (k : ℝ))) (Gamma ((s + (k : ℝ)) / 2) * (2 : ℝ) ^ ((s + (k : ℝ)) / 2))
  let C : ℝ := C0 * ((2 : ℝ) ^ (s + (k : ℝ)) * M)
  have hM : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, by positivity, fun L hL x => ?_⟩
  have hc : 0 < L ^ (-2 : ℝ) := rpow_pos_of_pos hL _
  have hpow_two : ∀ A : ℝ, 0 < A → L + ‖x‖ ≤ 2 * A →
      A ^ (-s - (k : ℝ)) ≤ (2 : ℝ) ^ (s + (k : ℝ)) * (L + ‖x‖) ^ (-s - (k : ℝ)) := fun A hA hle => by
    have h1 := rpow_le_rpow_of_nonpos (by positivity) hle (show -s - (k : ℝ) ≤ 0 by linarith)
    rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hA.le] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (s + (k : ℝ)))
    have hcancel : (2 : ℝ) ^ (s + (k : ℝ)) * (2 : ℝ) ^ (-s - (k : ℝ)) = 1 := by
      rw [← rpow_add (by norm_num : (0 : ℝ) < 2), show s + (k : ℝ) + (-s - (k : ℝ)) = 0 by ring, rpow_zero]
    calc A ^ (-s - (k : ℝ)) = ((2 : ℝ) ^ (s + (k : ℝ)) * (2 : ℝ) ^ (-s - (k : ℝ))) * A ^ (-s - (k : ℝ)) := by
            rw [hcancel, one_mul]
      _ = (2 : ℝ) ^ (s + (k : ℝ)) * ((2 : ℝ) ^ (-s - (k : ℝ)) * A ^ (-s - (k : ℝ))) := by ring
      _ ≤ (2 : ℝ) ^ (s + (k : ℝ)) * (L + ‖x‖) ^ (-s - (k : ℝ)) := hmul
  have hint_lhs : IntegrableOn
      (fun a : ℝ => a ^ ((s + (k : ℝ)) / 2 - 1) * exp (-a * ‖x‖ ^ 2 / 2)) (Ioo 0 (L ^ (-2 : ℝ))) volume :=
    (integrableOn_exp_mul_rpow_Ioo hp hc (w := ‖x‖ ^ 2 / 2) (by positivity) measurableSet_Ioo Subset.rfl).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ => by
        dsimp only; rw [show -_ * (‖x‖ ^ 2 / 2) = -_ * ‖x‖ ^ 2 / 2 by ring, mul_comm])
  have hI_bd : ∫ a in Ioo (0 : ℝ) (L ^ (-2 : ℝ)), a ^ ((s + (k : ℝ)) / 2 - 1) * exp (-a * ‖x‖ ^ 2 / 2) ≤
      ((2 : ℝ) ^ (s + (k : ℝ)) * M) * (L + ‖x‖) ^ (-s - (k : ℝ)) := by
    rcases le_or_gt ‖x‖ L with hxL | hLx
    · have h1 : ∫ a in Ioo (0 : ℝ) (L ^ (-2 : ℝ)), a ^ ((s + (k : ℝ)) / 2 - 1) * exp (-a * ‖x‖ ^ 2 / 2) ≤
          ∫ a in Ioo (0 : ℝ) (L ^ (-2 : ℝ)), a ^ ((s + (k : ℝ)) / 2 - 1) :=
        setIntegral_mono_on hint_lhs (integrableOn_rpow_Ioo hp hc) measurableSet_Ioo fun a ha => by
          have hexp : exp (-a * ‖x‖ ^ 2 / 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [ha.1, sq_nonneg ‖x‖])
          nlinarith [rpow_nonneg ha.1.le ((s + (k : ℝ)) / 2 - 1)]
      have h2 : ∫ a in Ioo (0 : ℝ) (L ^ (-2 : ℝ)), a ^ ((s + (k : ℝ)) / 2 - 1) = (2 / (s + (k : ℝ))) * L ^ (-s - (k : ℝ)) := by
        rw [integral_rpow_Ioo hp hc, ← rpow_mul hL.le, show (-2 : ℝ) * ((s + (k : ℝ)) / 2) = -s - (k : ℝ) by ring]; field_simp
      calc ∫ a in Ioo (0 : ℝ) (L ^ (-2 : ℝ)), a ^ ((s + (k : ℝ)) / 2 - 1) * exp (-a * ‖x‖ ^ 2 / 2)
          ≤ (2 / (s + (k : ℝ))) * L ^ (-s - (k : ℝ)) := by linarith
        _ ≤ M * ((2 : ℝ) ^ (s + (k : ℝ)) * (L + ‖x‖) ^ (-s - (k : ℝ))) :=
            mul_le_mul (le_max_left _ _) (hpow_two L hL (by linarith)) (rpow_nonneg hL.le _) hM.le
        _ = ((2 : ℝ) ^ (s + (k : ℝ)) * M) * (L + ‖x‖) ^ (-s - (k : ℝ)) := by ring
    · have hx_pos : 0 < ‖x‖ := lt_trans hL hLx
      have hw : 0 < ‖x‖ ^ 2 / 2 := by positivity
      have hfull : IntegrableOn (fun a : ℝ => a ^ ((s + (k : ℝ)) / 2 - 1) * exp (-a * ‖x‖ ^ 2 / 2)) (Ioi 0) volume :=
        (integrableOn_exp_mul_rpow_w hp hw).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ => by
          dsimp only; rw [show -_ * (‖x‖ ^ 2 / 2) = -_ * ‖x‖ ^ 2 / 2 by ring, mul_comm])
      have h1 : ∫ a in Ioo (0 : ℝ) (L ^ (-2 : ℝ)), a ^ ((s + (k : ℝ)) / 2 - 1) * exp (-a * ‖x‖ ^ 2 / 2) ≤
          ∫ a in Ioi (0 : ℝ), a ^ ((s + (k : ℝ)) / 2 - 1) * exp (-a * ‖x‖ ^ 2 / 2) :=
        integral_mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with _ ha
              exact mul_nonneg (rpow_nonneg ha.le _) (exp_pos _).le) hfull
      have h2 : ∫ a in Ioi (0 : ℝ), a ^ ((s + (k : ℝ)) / 2 - 1) * exp (-a * ‖x‖ ^ 2 / 2) =
          Gamma ((s + (k : ℝ)) / 2) * (2 : ℝ) ^ ((s + (k : ℝ)) / 2) * ‖x‖ ^ (-s - (k : ℝ)) := by
        rw [show ∫ a in Ioi (0 : ℝ), a ^ ((s + (k : ℝ)) / 2 - 1) * exp (-a * ‖x‖ ^ 2 / 2) =
            ∫ a in Ioi (0 : ℝ), exp (-a * (‖x‖ ^ 2 / 2)) * a ^ ((s + (k : ℝ)) / 2 - 1) from
            setIntegral_congr_fun measurableSet_Ioi fun _ _ => by
              rw [show -_ * (‖x‖ ^ 2 / 2) = -_ * ‖x‖ ^ 2 / 2 by ring, mul_comm],
          integral_exp_mul_rpow_w hp hw, div_rpow (sq_nonneg ‖x‖) (by norm_num : (0 : ℝ) ≤ 2),
          rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
          show (‖x‖ ^ 2) ^ (-((s + (k : ℝ)) / 2)) = ‖x‖ ^ (-s - (k : ℝ)) by
            rw [show ‖x‖ ^ 2 = ‖x‖ ^ (2 : ℝ) by norm_cast, ← rpow_mul hx_pos.le]; congr 1; ring]; ring
      calc ∫ a in Ioo (0 : ℝ) (L ^ (-2 : ℝ)), a ^ ((s + (k : ℝ)) / 2 - 1) * exp (-a * ‖x‖ ^ 2 / 2)
          ≤ Gamma ((s + (k : ℝ)) / 2) * (2 : ℝ) ^ ((s + (k : ℝ)) / 2) * ‖x‖ ^ (-s - (k : ℝ)) := by linarith
        _ ≤ M * ((2 : ℝ) ^ (s + (k : ℝ)) * (L + ‖x‖) ^ (-s - (k : ℝ))) :=
            mul_le_mul (le_max_right _ _) (hpow_two ‖x‖ hx_pos (by linarith)) (rpow_nonneg hx_pos.le _) hM.le
        _ = ((2 : ℝ) ^ (s + (k : ℝ)) * M) * (L + ‖x‖) ^ (-s - (k : ℝ)) := by ring
  calc ‖iteratedFDeriv ℝ k (tailKVec m s L) x‖
      ≤ C0 * ∫ a in Ioo (0 : ℝ) (L ^ (-2 : ℝ)), a ^ ((s + (k : ℝ)) / 2 - 1) * exp (-a * ‖x‖ ^ 2 / 2) :=
        hbase hc measurableSet_Ioo Subset.rfl x
    _ ≤ C0 * (((2 : ℝ) ^ (s + (k : ℝ)) * M) * (L + ‖x‖) ^ (-s - (k : ℝ))) := mul_le_mul_of_nonneg_left hI_bd hC0.le
    _ = C * (L + ‖x‖) ^ (-s - (k : ℝ)) := by dsimp [C]; ring

theorem shellKVec_iteratedFDeriv_bound (m : ℕ) (s : ℝ) (k : ℕ) (hs : 0 < s) :
    ∃ C > 0, ∀ T > 0, ∀ x : EuclideanSpace ℝ (Fin m),
      ‖iteratedFDeriv ℝ k (shellKVec m s ((2 * T) ^ (-2 : ℝ)) (T ^ (-2 : ℝ))) x‖ ≤
        C * T ^ (-s - (k : ℝ)) * Real.exp (-(‖x‖ ^ 2) / (8 * T ^ 2)) := by
  have hp : 0 < (s + (k : ℝ)) / 2 := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  obtain ⟨C0, hC0, hbase⟩ := norm_iteratedFDeriv_gaussian_integral_le m hs k
  let C : ℝ := C0 * (2 / (s + (k : ℝ)))
  refine ⟨C, by positivity, fun T hT x => ?_⟩
  set a := (2 * T) ^ (-2 : ℝ); set b := T ^ (-2 : ℝ)
  have ha : 0 < a := rpow_pos_of_pos (by positivity) _
  have hb : 0 < b := rpow_pos_of_pos hT _
  have hsub : Ioo a b ⊆ Ioo 0 b := fun _ ht => ⟨lt_trans ha ht.1, ht.2⟩
  have hint_lhs : IntegrableOn (fun t : ℝ => t ^ ((s + (k : ℝ)) / 2 - 1) * exp (-t * ‖x‖ ^ 2 / 2)) (Ioo a b) volume :=
    (integrableOn_exp_mul_rpow_Ioo hp hb (w := ‖x‖ ^ 2 / 2) (by positivity) measurableSet_Ioo hsub).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ => by
        dsimp only; rw [show -_ * (‖x‖ ^ 2 / 2) = -_ * ‖x‖ ^ 2 / 2 by ring, mul_comm])
  have hI_bd : ∫ t in Ioo a b, t ^ ((s + (k : ℝ)) / 2 - 1) * exp (-t * ‖x‖ ^ 2 / 2) ≤
      (2 / (s + (k : ℝ))) * T ^ (-s - (k : ℝ)) * exp (-(‖x‖ ^ 2) / (8 * T ^ 2)) := by
    have hexp_pt : ∀ t ∈ Ioo a b, t ^ ((s + (k : ℝ)) / 2 - 1) * exp (-t * ‖x‖ ^ 2 / 2) ≤
        exp (-(‖x‖ ^ 2) / (8 * T ^ 2)) * t ^ ((s + (k : ℝ)) / 2 - 1) := fun t ht => by
      have ha_eq : a = (4 * T ^ 2)⁻¹ := by dsimp [a]; rw [rpow_neg_two_eq_inv_sq (by positivity)]; ring_nf
      have hexp_le : exp (-t * ‖x‖ ^ 2 / 2) ≤ exp (-(‖x‖ ^ 2) / (8 * T ^ 2)) := exp_le_exp.mpr <| by
        have h1 : (4 * T ^ 2)⁻¹ * (‖x‖ ^ 2 / 2) ≤ t * (‖x‖ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (ha_eq ▸ ht.1).le (by positivity)
        have h2 : -(‖x‖ ^ 2) / (8 * T ^ 2) = -((4 * T ^ 2)⁻¹ * (‖x‖ ^ 2 / 2)) := by field_simp; ring
        have h3 : -t * ‖x‖ ^ 2 / 2 = -(t * (‖x‖ ^ 2 / 2)) := by ring
        linarith
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hexp_le (rpow_nonneg (lt_trans ha ht.1).le _)
    calc ∫ t in Ioo a b, t ^ ((s + (k : ℝ)) / 2 - 1) * exp (-t * ‖x‖ ^ 2 / 2)
        ≤ ∫ t in Ioo a b, exp (-(‖x‖ ^ 2) / (8 * T ^ 2)) * t ^ ((s + (k : ℝ)) / 2 - 1) :=
          setIntegral_mono_on hint_lhs (((integrableOn_rpow_Ioo hp hb).mono_set hsub).const_mul _)
            measurableSet_Ioo hexp_pt
      _ = exp (-(‖x‖ ^ 2) / (8 * T ^ 2)) * ∫ t in Ioo a b, t ^ ((s + (k : ℝ)) / 2 - 1) := integral_const_mul _ _
      _ ≤ exp (-(‖x‖ ^ 2) / (8 * T ^ 2)) * ∫ t in Ioo (0 : ℝ) b, t ^ ((s + (k : ℝ)) / 2 - 1) :=
          mul_le_mul_of_nonneg_left (integral_mono_measure (Measure.restrict_mono hsub le_rfl)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with _ ht; exact rpow_nonneg ht.1.le _)
            (integrableOn_rpow_Ioo hp hb)) (exp_pos _).le
      _ = (2 / (s + (k : ℝ))) * T ^ (-s - (k : ℝ)) * exp (-(‖x‖ ^ 2) / (8 * T ^ 2)) := by
          rw [integral_rpow_Ioo hp hb]; dsimp [b]
          rw [← rpow_mul hT.le, show (-2 : ℝ) * ((s + (k : ℝ)) / 2) = -s - (k : ℝ) by ring]; field_simp
  calc ‖iteratedFDeriv ℝ k (shellKVec m s a b) x‖
      ≤ C0 * ∫ t in Ioo a b, t ^ ((s + (k : ℝ)) / 2 - 1) * exp (-t * ‖x‖ ^ 2 / 2) := hbase hb measurableSet_Ioo hsub x
    _ ≤ C0 * ((2 / (s + (k : ℝ))) * T ^ (-s - (k : ℝ)) * exp (-(‖x‖ ^ 2) / (8 * T ^ 2))) :=
        mul_le_mul_of_nonneg_left hI_bd hC0.le
    _ = C * T ^ (-s - (k : ℝ)) * exp (-(‖x‖ ^ 2) / (8 * T ^ 2)) := by dsimp [C]; ring

private lemma hasSum_shellKVec {m : ℕ} {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (x : Vec m) :
    HasSum (fun j : ℕ => shellKVec m s ((2 ^ (j + 1) * L) ^ (-2 : ℝ)) ((2 ^ j * L) ^ (-2 : ℝ)) x)
      (tailKVec m s L x) := by
  let b : ℕ → ℝ := fun j => (2 ^ j * L) ^ (-2 : ℝ)
  let B : ℕ → Set ℝ := fun j => Ico (b (j + 1)) (b j)
  have hb_pos : ∀ j, 0 < b j := fun _ => rpow_pos_of_pos (by positivity) _
  have hb_anti : ∀ j, b (j + 1) < b j := fun j => by
    dsimp [b]; rw [rpow_neg_two_eq_inv_sq (by positivity), rpow_neg_two_eq_inv_sq (by positivity)]
    refine inv_strictAnti₀ (by positivity) (pow_lt_pow_left₀ ?_ (by positivity) (by norm_num))
    exact mul_lt_mul_of_pos_right (by rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]) hL
  have hb_mono_le : ∀ {i j : ℕ}, i ≤ j → b j ≤ b i := by
    intro i j hij; induction hij with
    | refl => exact le_rfl
    | step _ ih => exact le_trans (hb_anti _).le ih
  have hb_zero : b 0 = L ^ (-2 : ℝ) := by simp [b]
  have hb_tendsto : Tendsto b atTop (nhds 0) := by
    rw [show b = fun j : ℕ => ((L ^ 2)⁻¹) * ((1 / 4 : ℝ) ^ j) from funext fun j => by
      dsimp [b]; rw [rpow_neg_two_eq_inv_sq (by positivity), mul_pow, mul_inv,
        show ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
        one_div, inv_pow, mul_comm]]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).const_mul ((L ^ 2)⁻¹)
  have hUnionB : (⋃ j : ℕ, B j) = Ioo (0 : ℝ) (L ^ (-2 : ℝ)) := by
    ext t; simp only [mem_iUnion, mem_Ico, mem_Ioo, B]
    constructor
    · rintro ⟨j, hlo, hhi⟩
      exact ⟨lt_of_lt_of_le (hb_pos (j + 1)) hlo, hb_zero ▸ lt_of_lt_of_le hhi (hb_mono_le (Nat.zero_le j))⟩
    · rintro ⟨ht0, htb0⟩
      rw [← hb_zero] at htb0
      have hex : ∃ n : ℕ, b n ≤ t := by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hb_tendsto) t ht0
        have hdist := hN N le_rfl; rw [Real.dist_eq, sub_zero, abs_of_pos (hb_pos N)] at hdist
        exact ⟨N, hdist.le⟩
      classical
      let k := Nat.find hex
      have hk_le : b k ≤ t := Nat.find_spec hex
      have hk_pos : 0 < k := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hk_le; linarith
      refine ⟨k - 1, by rwa [Nat.sub_add_cancel hk_pos], ?_⟩
      have hlt := Nat.find_min hex (Nat.sub_lt hk_pos zero_lt_one); push Not at hlt; exact hlt
  have hdisj : Pairwise (Disjoint on B) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    exact disjoint_left.mpr fun _ hti htj => by linarith [hti.1, htj.2, hb_mono_le hlt]
  have hf_int : IntegrableOn (fun a : ℝ => exp (-a * ‖x‖ ^ 2) * a ^ (s / 2 - 1)) (⋃ j : ℕ, B j) volume := by
    rw [hUnionB]; exact integrableOn_exp_mul_rpow_Ioo (half_pos hs) (rpow_pos_of_pos hL _)
      (sq_nonneg _) measurableSet_Ioo Subset.rfl
  have hsum := hasSum_integral_iUnion (fun _ => measurableSet_Ico) hdisj hf_int
  rw [hUnionB] at hsum
  refine (hsum.mul_left (Gamma (s / 2))⁻¹).congr_fun fun j => ?_
  unfold shellKVec shellK; dsimp [B, b]; congr 1
  exact (integral_Ico_eq_integral_Ioo (μ := (volume : Measure ℝ))
    (f := fun t : ℝ => exp (-t * ‖x‖ ^ 2) * t ^ (s / 2 - 1))).symm

theorem summable_shellKVec {m : ℕ} {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (x : EuclideanSpace ℝ (Fin m)) :
    Summable (fun j : ℕ =>
      shellKVec m s ((2 ^ (j + 1) * L) ^ (-2 : ℝ)) ((2 ^ j * L) ^ (-2 : ℝ)) x) :=
  (hasSum_shellKVec hs hL x).summable

theorem tailKVec_eq_tsum_shells {m : ℕ} {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (x : EuclideanSpace ℝ (Fin m)) :
    tailKVec m s L x =
      ∑' j : ℕ, shellKVec m s ((2 ^ (j + 1) * L) ^ (-2 : ℝ)) ((2 ^ j * L) ^ (-2 : ℝ)) x :=
  (hasSum_shellKVec hs hL x).tsum_eq.symm

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
