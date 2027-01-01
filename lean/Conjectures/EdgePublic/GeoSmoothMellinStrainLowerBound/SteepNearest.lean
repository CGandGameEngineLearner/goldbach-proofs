import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.LowGaussian
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.Perturb
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.EulerArea

/-!
  Steep-Gaussian nearest-neighbor bound (LB4), following EDGE-Public D1/paper.md section LB4:
  - Exact planar disk-overlap area `ovH t`, with `3 * ovH 1 = π / 3 - b`
  - Spherical cap overlap upper bound via Lambert equal-area projection `≤ ovH r + C / H^2`
  - Connectedness of Delaunay graph inside every spherical cap (LB10)
  - 1D steep-potential inequality (LB11) giving (LB12)
-/

noncomputable section
namespace GeoSmoothMellin

open GeoCD MeasureTheory Set Filter Topology Real
open scoped BigOperators Classical ENNReal

/-! ### 1. Exact planar disk-overlap function `ovH` -/

def Rcap : ℝ := 1 / Real.sqrt 3

lemma Rcap_pos : 0 < Rcap := by unfold Rcap; positivity

lemma Rcap_sq : Rcap ^ 2 = 1 / 3 := by
  unfold Rcap; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

lemma two_Rcap_sq : (2 * Rcap) ^ 2 = 4 / 3 := by rw [mul_pow, Rcap_sq]; norm_num

def ovH (t : ℝ) : ℝ :=
  ∫ u in Set.Ioo (min t (2 * Rcap)) (2 * Rcap), Real.sqrt (4 / 3 - u ^ 2)

lemma ovH_of_ge {t : ℝ} (ht : 2 * Rcap ≤ t) : ovH t = 0 := by
  unfold ovH; rw [min_eq_right ht, Ioo_self, setIntegral_empty]

lemma ovH_nonneg (t : ℝ) : 0 ≤ ovH t :=
  setIntegral_nonneg measurableSet_Ioo fun _ _ => Real.sqrt_nonneg _

lemma ovH_eq_interval {t : ℝ} (_ht : 0 ≤ t) :
    ovH t = ∫ u in (min t (2 * Rcap))..(2 * Rcap), Real.sqrt (4 / 3 - u ^ 2) := by
  unfold ovH
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (min_le_right t (2 * Rcap))]

private lemma ovH_antideriv {u : ℝ} (hu : |u| < 2 * Rcap) :
    HasDerivAt
      (fun x => (x * Real.sqrt (4 / 3 - x ^ 2) + (4 / 3) * Real.arcsin (x / (2 * Rcap))) / 2)
      (Real.sqrt (4 / 3 - u ^ 2)) u := by
  have hR : 0 < 2 * Rcap := by linarith [Rcap_pos]
  have hpos : 0 < 4 / 3 - u ^ 2 := by
    have := abs_lt.mp hu; nlinarith [two_Rcap_sq]
  have hs_pos : 0 < Real.sqrt (4 / 3 - u ^ 2) := Real.sqrt_pos.mpr hpos
  have harg : |u / (2 * Rcap)| < 1 := by
    rw [abs_div, abs_of_pos hR, div_lt_one hR]; exact hu
  have h1 : u / (2 * Rcap) ≠ -1 := fun h => by linarith [(abs_lt.mp harg).1]
  have h2 : u / (2 * Rcap) ≠ 1 := fun h => by linarith [(abs_lt.mp harg).2]
  have hd_sub : HasDerivAt (fun x => 4 / 3 - x ^ 2) (-(2 * u)) u := by
    have := (hasDerivAt_const u (4 / 3 : ℝ)).sub ((hasDerivAt_id u).pow 2)
    exact this.congr_deriv (by simp only [id_eq]; ring)
  have hd_sq : HasDerivAt (fun x => Real.sqrt (4 / 3 - x ^ 2))
      (-u / Real.sqrt (4 / 3 - u ^ 2)) u := by
    have := (Real.hasDerivAt_sqrt hpos.ne').comp u hd_sub
    exact this.congr_deriv (by field_simp [hs_pos.ne'])
  have hd_prod : HasDerivAt (fun x => x * Real.sqrt (4 / 3 - x ^ 2))
      (Real.sqrt (4 / 3 - u ^ 2) - u ^ 2 / Real.sqrt (4 / 3 - u ^ 2)) u := by
    have := (hasDerivAt_id u).mul hd_sq
    exact this.congr_deriv (by simp only [id_eq]; ring)
  have hd_arc : HasDerivAt (fun x => Real.arcsin (x / (2 * Rcap)))
      ((1 / Real.sqrt (1 - (u / (2 * Rcap)) ^ 2)) * (1 / (2 * Rcap))) u := by
    have := (Real.hasDerivAt_arcsin h1 h2).comp u ((hasDerivAt_id u).div_const (2 * Rcap))
    exact this
  have hd_all := (hd_prod.add (hd_arc.const_mul (4 / 3))).div_const 2
  refine hd_all.congr_deriv ?_
  have hsq_rel : (2 * Rcap) * Real.sqrt (1 - (u / (2 * Rcap)) ^ 2) = Real.sqrt (4 / 3 - u ^ 2) := by
    rw [← Real.sqrt_sq hR.le, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; field_simp [hR.ne']
    rw [Real.sq_sqrt (by positivity)]
    have h43 : 4 / 3 = (2 * Rcap) ^ 2 := two_Rcap_sq.symm
    have h2 : (2 : ℝ) ^ 2 * Rcap ^ 2 = (2 * Rcap) ^ 2 := by ring
    rw [h2]
    have hR2 : Rcap ^ 2 = 1 / 3 := Rcap_sq
    field_simp [Rcap_pos.ne']
    nlinarith [hR2]
  have hs2 : Real.sqrt (4 / 3 - u ^ 2) ^ 2 = 4 / 3 - u ^ 2 := Real.sq_sqrt hpos.le
  have h1m_pos : 0 < 1 - (u / (2 * Rcap)) ^ 2 := by
    rw [div_pow, sub_pos, div_lt_one (sq_pos_of_pos hR)]; nlinarith [two_Rcap_sq]
  have hden_eq : (2 * Rcap) * Real.sqrt (1 - (u / (2 * Rcap)) ^ 2) = Real.sqrt (4 / 3 - u ^ 2) := hsq_rel
  calc (Real.sqrt (4 / 3 - u ^ 2) - u ^ 2 / Real.sqrt (4 / 3 - u ^ 2) +
          (4 / 3) * (1 / Real.sqrt (1 - (u / (2 * Rcap)) ^ 2) * (1 / (2 * Rcap)))) / 2
      = (Real.sqrt (4 / 3 - u ^ 2) - u ^ 2 / Real.sqrt (4 / 3 - u ^ 2) +
          (4 / 3) / ((2 * Rcap) * Real.sqrt (1 - (u / (2 * Rcap)) ^ 2))) / 2 := by
          field_simp [hR.ne', (Real.sqrt_pos.mpr h1m_pos).ne']
    _ = (Real.sqrt (4 / 3 - u ^ 2) - u ^ 2 / Real.sqrt (4 / 3 - u ^ 2) +
          (4 / 3) / Real.sqrt (4 / 3 - u ^ 2)) / 2 := by rw [hden_eq]
    _ = (Real.sqrt (4 / 3 - u ^ 2) ^ 2 + (4 / 3 - u ^ 2)) / (2 * Real.sqrt (4 / 3 - u ^ 2)) := by
          field_simp [hs_pos.ne']; ring
    _ = Real.sqrt (4 / 3 - u ^ 2) := by
          rw [hs2]; have : 4 / 3 - u ^ 2 + (4 / 3 - u ^ 2) = 2 * (4 / 3 - u ^ 2) := by ring
          rw [this, mul_div_mul_left _ _ two_ne_zero]
          calc (4 / 3 - u ^ 2) / Real.sqrt (4 / 3 - u ^ 2)
              = Real.sqrt (4 / 3 - u ^ 2) * Real.sqrt (4 / 3 - u ^ 2) / Real.sqrt (4 / 3 - u ^ 2) := by
                rw [Real.mul_self_sqrt hpos.le]
            _ = Real.sqrt (4 / 3 - u ^ 2) := mul_div_cancel_right₀ _ hs_pos.ne'

lemma ovH_eq_closed {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 * Rcap) :
    ovH t = Real.pi / 3 - (t * Real.sqrt (4 / 3 - t ^ 2) + (4 / 3) * Real.arcsin (t / (2 * Rcap))) / 2 := by
  let F : ℝ → ℝ := fun x => (x * Real.sqrt (4 / 3 - x ^ 2) + (4 / 3) * Real.arcsin (x / (2 * Rcap))) / 2
  have hR : 0 < 2 * Rcap := by linarith [Rcap_pos]
  have hF_cont : ContinuousOn F (Icc t (2 * Rcap)) := by
    dsimp only [F]; fun_prop
  have hF_deriv : ∀ u ∈ Ioo t (2 * Rcap), HasDerivAt F (Real.sqrt (4 / 3 - u ^ 2)) u := by
    intro u hu
    exact ovH_antideriv (abs_lt.mpr ⟨by linarith [hu.1, ht0, hR], hu.2⟩)
  rw [ovH_eq_interval ht0, min_eq_left ht1]
  have hint : IntervalIntegrable (fun u => Real.sqrt (4 / 3 - u ^ 2)) volume t (2 * Rcap) :=
    (by fun_prop : Continuous fun u => Real.sqrt (4 / 3 - u ^ 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht1 hF_cont hF_deriv hint]
  have hFR : F (2 * Rcap) = Real.pi / 3 := by
    dsimp only [F]
    rw [two_Rcap_sq, sub_self, Real.sqrt_zero, mul_zero, zero_add, div_self hR.ne', Real.arcsin_one]
    ring
  rw [hFR]

lemma three_mul_ovH_one : 3 * ovH 1 = Real.pi / 3 - b := by
  have h1le : (1 : ℝ) ≤ 2 * Rcap := by
    have hsq : (1 : ℝ) ^ 2 ≤ (2 * Rcap) ^ 2 := by rw [two_Rcap_sq]; norm_num
    nlinarith [Rcap_pos]
  rw [ovH_eq_closed zero_le_one h1le]
  have hsq : Real.sqrt (4 / 3 - (1 : ℝ) ^ 2) = 1 / Real.sqrt 3 := by
    rw [show (4 / 3 - (1 : ℝ) ^ 2 : ℝ) = 1 / 3 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have harc : Real.arcsin (1 / (2 * Rcap)) = Real.pi / 3 := by
    have : 1 / (2 * Rcap) = Real.sqrt 3 / 2 := by unfold Rcap; field_simp
    rw [this, ← Real.sin_pi_div_three, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [hsq, harc]
  have hinv : 1 / Real.sqrt 3 = Real.sqrt 3 / 3 := by
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [h3]; exact (Real.sq_sqrt (by norm_num)).symm
  rw [hinv]; unfold b; ring

lemma ovH_hasDerivAt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 2 * Rcap) :
    HasDerivAt ovH (-Real.sqrt (4 / 3 - t ^ 2)) t := by
  let F : ℝ → ℝ := fun x => (x * Real.sqrt (4 / 3 - x ^ 2) + (4 / 3) * Real.arcsin (x / (2 * Rcap))) / 2
  have hev : ovH =ᶠ[𝓝 t] fun x => Real.pi / 3 - F x := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩] with x hx
    exact ovH_eq_closed hx.1.le hx.2.le
  refine ((hasDerivAt_const t (Real.pi / 3)).sub (ovH_antideriv
    (abs_lt.mpr ⟨by linarith, ht1⟩))).congr_deriv (by ring) |>.congr_of_eventuallyEq hev

lemma ovH_continuousOn : ContinuousOn ovH (Set.Ici 0) := by
  intro t ht
  by_cases h1 : t < 2 * Rcap
  · have hev : ovH =ᶠ[𝓝[Ici 0] t] fun x =>
        Real.pi / 3 - (x * Real.sqrt (4 / 3 - x ^ 2) + (4 / 3) * Real.arcsin (x / (2 * Rcap))) / 2 := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds h1), self_mem_nhdsWithin] with x hx1 hx0
      exact ovH_eq_closed hx0 hx1.le
    exact (Continuous.continuousWithinAt (by fun_prop)).congr_of_eventuallyEq hev
      (ovH_eq_closed ht h1.le)
  · have hge : 2 * Rcap ≤ t := le_of_not_gt h1
    by_cases hgt : 2 * Rcap < t
    · have hev : ovH =ᶠ[𝓝[Ici 0] t] fun _ => (0 : ℝ) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)] with x hx
        exact ovH_of_ge hx.le
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (ovH_of_ge hge)
    · have heq : t = 2 * Rcap := le_antisymm (le_of_not_gt hgt) hge
      subst heq
      have hdom : Continuous fun x : ℝ =>
          Real.pi / 3 - (min x (2 * Rcap) * Real.sqrt (4 / 3 - min x (2 * Rcap) ^ 2)
            + (4 / 3) * Real.arcsin (min x (2 * Rcap) / (2 * Rcap))) / 2 := by fun_prop
      have hval : Real.pi / 3 - (min (2 * Rcap) (2 * Rcap) * Real.sqrt (4 / 3 - min (2 * Rcap) (2 * Rcap) ^ 2)
          + (4 / 3) * Real.arcsin (min (2 * Rcap) (2 * Rcap) / (2 * Rcap))) / 2 = 0 := by
        rw [min_self, two_Rcap_sq, sub_self, Real.sqrt_zero, mul_zero, zero_add,
          div_self (by linarith [Rcap_pos] : 2 * Rcap ≠ 0), Real.arcsin_one]; ring
      refine hdom.continuousWithinAt.congr_of_eventuallyEq ?_ (by rw [ovH_of_ge le_rfl, hval])
      filter_upwards [self_mem_nhdsWithin] with x hx
      by_cases hle : x ≤ 2 * Rcap
      · rw [min_eq_left hle]; exact ovH_eq_closed hx hle
      · rw [ovH_of_ge (le_of_not_ge hle), min_eq_right (le_of_not_ge hle)]
        simpa [min_self] using hval.symm

lemma ovH_antitoneOn : AntitoneOn ovH (Set.Ici 0) := by
  intro a ha c hc hac
  unfold ovH
  have hsub : Ioo (min c (2 * Rcap)) (2 * Rcap) ⊆ Ioo (min a (2 * Rcap)) (2 * Rcap) :=
    fun u hu => ⟨lt_of_le_of_lt (min_le_min_right _ hac) hu.1, hu.2⟩
  have hint : IntegrableOn (fun u => Real.sqrt (4 / 3 - u ^ 2))
      (Ioo (min a (2 * Rcap)) (2 * Rcap)) :=
    (by fun_prop : Continuous _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  exact setIntegral_mono_set hint (ae_of_all _ fun _ => Real.sqrt_nonneg _)
    (Filter.Eventually.of_forall hsub)

lemma ovH_strictAnti_near_one {δ : ℝ} (hδ : 0 < δ) :
    ovH (1 + δ) < ovH 1 := by
  have h1lt : (1 : ℝ) < 2 * Rcap := by
    have : (1 : ℝ) ^ 2 < (2 * Rcap) ^ 2 := by rw [two_Rcap_sq]; norm_num
    nlinarith [Rcap_pos]
  let m := min (1 + δ) (2 * Rcap)
  have hm_gt : 1 < m := lt_min (by linarith) h1lt
  have hm_le : m ≤ 2 * Rcap := min_le_right _ _
  have hdiff : ovH 1 - ovH (1 + δ) = ∫ u in Ioo 1 m, Real.sqrt (4 / 3 - u ^ 2) := by
    rw [ovH_eq_interval zero_le_one, ovH_eq_interval (by linarith),
      min_eq_left h1lt.le, show min (1 + δ) (2 * Rcap) = m from rfl]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous _).intervalIntegrable 1 m)
      ((by fun_prop : Continuous _).intervalIntegrable m (2 * Rcap))]
    rw [add_sub_cancel_right, intervalIntegral.integral_of_le hm_gt.le,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hpos : 0 < ∫ u in Ioo 1 m, Real.sqrt (4 / 3 - u ^ 2) := by
    have hmid : (1 + m) / 2 ∈ Ioo 1 m := ⟨by linarith, by linarith⟩
    have hval : 0 < Real.sqrt (4 / 3 - ((1 + m) / 2) ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [hmid.2, hm_le, two_Rcap_sq])
    have hc : Continuous (fun u => Real.sqrt (4 / 3 - u ^ 2)) := by fun_prop
    exact setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _)
      (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) |>.mpr (by
        have hsub : {u | Real.sqrt (4 / 3 - u ^ 2) ≠ 0} ∩ Ioo 1 m ⊇ Ioo 1 m :=
          fun u hu => ⟨(Real.sqrt_pos.mpr (by nlinarith [hu.1, hu.2, hm_le, two_Rcap_sq])).ne', hu⟩
        exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith))
          (measure_mono hsub))
  linarith

/-! ### 2. 1D steep-potential inequality (LB11) -/

private lemma steep_tail_bound {v η c₀ t Q : ℝ} (hv : 0 < v) (hQ : 1 ≤ Q)
    (hη : 0 < η) (ht0 : 0 ≤ t) (htQ : t ≤ 2 * Q)
    (hηt : η ≤ ovH 1 - ovH t) (hge : 1 / (Real.sqrt 3 * η) ≤ v)
    (hc : c₀ ≤ Real.sqrt 3 * η / (2 * (2 * Q) ^ 2)) :
    c₀ * (t - 1) ^ 2 ≤ (Real.exp (v * (1 - t ^ 2)) - 1) / (2 * v) - Real.sqrt 3 * (ovH t - ovH 1) := by
  have hpos_η : 0 < Real.sqrt 3 * η := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hη
  have hmul : 1 ≤ v * (Real.sqrt 3 * η) := (div_le_iff₀ hpos_η).mp hge
  have h1v : 1 / (2 * v) ≤ Real.sqrt 3 * η / 2 := (div_le_iff₀ (by linarith : 0 < 2 * v)).mpr (by linarith)
  have h1' : -(1 / (2 * v)) ≤ (Real.exp (v * (1 - t ^ 2)) - 1) / (2 * v) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (v * (1 - t ^ 2))]) (by linarith)
  have h3 : Real.sqrt 3 * η ≤ Real.sqrt 3 * (ovH 1 - ovH t) :=
    mul_le_mul_of_nonneg_left hηt (Real.sqrt_nonneg 3)
  have hg_ge : Real.sqrt 3 * η / 2 ≤
      (Real.exp (v * (1 - t ^ 2)) - 1) / (2 * v) - Real.sqrt 3 * (ovH t - ovH 1) := by
    linarith [h1', h1v, h3]
  have htsq : (t - 1) ^ 2 ≤ (2 * Q) ^ 2 := by nlinarith
  calc c₀ * (t - 1) ^ 2 ≤ Real.sqrt 3 * η / (2 * (2 * Q) ^ 2) * (2 * Q) ^ 2 :=
        mul_le_mul hc htsq (sq_nonneg _) (by positivity)
    _ = Real.sqrt 3 * η / 2 := by field_simp [(by linarith : (2 * Q : ℝ) ≠ 0)]
    _ ≤ _ := hg_ge

lemma steep_ineq_1d {Q : ℝ} (hQ : 1 ≤ Q) :
    ∃ (V₀ c₀ : ℝ), 6 ≤ V₀ ∧ 0 < c₀ ∧ ∀ v ≥ V₀, ∀ t : ℝ, 0 ≤ t → t ≤ 2 * Q →
      c₀ * (t - 1) ^ 2 ≤ (Real.exp (v * (1 - t ^ 2)) - 1) / (2 * v) - Real.sqrt 3 * (ovH t - ovH 1) := by
  let g : ℝ → ℝ → ℝ := fun v t =>
    (Real.exp (v * (1 - t ^ 2)) - 1) / (2 * v) - Real.sqrt 3 * (ovH t - ovH 1)
  have hmono : ∀ {v₁ v₂ : ℝ}, 0 < v₁ → v₁ ≤ v₂ → ∀ t : ℝ, g v₁ t ≤ g v₂ t := by
    intro v₁ v₂ hv1 hv12 t
    dsimp only [g]
    have hphi : MonotoneOn (fun v : ℝ => (Real.exp (v * (1 - t ^ 2)) - 1) / v) (Ioi 0) := by
      have hc : ContinuousOn (fun v : ℝ => (Real.exp (v * (1 - t ^ 2)) - 1) / v) (Ioi 0) :=
        ContinuousOn.div ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).sub continuous_const).continuousOn
          continuousOn_id fun v hv => ne_of_gt hv
      have hder : ∀ v : ℝ, 0 < v →
          HasDerivAt (fun v : ℝ => (Real.exp (v * (1 - t ^ 2)) - 1) / v)
            ((Real.exp (v * (1 - t ^ 2)) * (v * (1 - t ^ 2)) - (Real.exp (v * (1 - t ^ 2)) - 1)) / v ^ 2) v := by
        intro v hvp
        have h1 : HasDerivAt (fun v : ℝ => Real.exp (v * (1 - t ^ 2)) - 1)
            (Real.exp (v * (1 - t ^ 2)) * (1 - t ^ 2)) v :=
          (((hasDerivAt_id v).mul_const (1 - t ^ 2)).exp.sub_const 1).congr_deriv (by simp only [id_eq, one_mul])
        exact (h1.div (hasDerivAt_id v) hvp.ne').congr_deriv (by simp only [id_eq]; ring)
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) hc
        (fun v hv => (hder v (by rw [interior_Ioi] at hv; exact hv)).differentiableAt.differentiableWithinAt)
        fun v hv => ?_
      have hvp : 0 < v := by rw [interior_Ioi] at hv; exact hv
      rw [(hder v hvp).deriv]
      apply div_nonneg _ (sq_nonneg v)
      have he : 1 - v * (1 - t ^ 2) ≤ Real.exp (-(v * (1 - t ^ 2))) := by
        linarith [Real.add_one_le_exp (-(v * (1 - t ^ 2)))]
      have hm := mul_le_mul_of_nonneg_left he (Real.exp_pos (v * (1 - t ^ 2))).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
      linarith
    have h12 : (Real.exp (v₁ * (1 - t ^ 2)) - 1) / v₁ ≤ (Real.exp (v₂ * (1 - t ^ 2)) - 1) / v₂ :=
      hphi hv1 (lt_of_lt_of_le hv1 hv12) hv12
    have heq1 : (Real.exp (v₁ * (1 - t ^ 2)) - 1) / (2 * v₁) = ((Real.exp (v₁ * (1 - t ^ 2)) - 1) / v₁) / 2 := by ring
    have heq2 : (Real.exp (v₂ * (1 - t ^ 2)) - 1) / (2 * v₂) = ((Real.exp (v₂ * (1 - t ^ 2)) - 1) / v₂) / 2 := by ring
    rw [heq1, heq2]; linarith
  -- Step 1: near t = 1, g(4, t) ≥ (t - 1)^2 on [1 - δ, 1 + δ]
  have h1lt : (1 : ℝ) < 2 * Rcap := by
    have : (1 : ℝ) ^ 2 < (2 * Rcap) ^ 2 := by rw [two_Rcap_sq]; norm_num
    nlinarith [Rcap_pos]
  let δ : ℝ := min (1 / 64 : ℝ) ((2 * Rcap - 1) / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_lo : 0 < 1 - δ := by linarith [min_le_left (1 / 64 : ℝ) ((2 * Rcap - 1) / 2)]
  have hδ_hi : 1 + δ < 2 * Rcap := by linarith [min_le_right (1 / 64 : ℝ) ((2 * Rcap - 1) / 2)]
  have hg4_deriv : ∀ t ∈ Icc (1 - δ) (1 + δ),
      HasDerivAt (g 4) (-t * Real.exp (4 * (1 - t ^ 2)) + Real.sqrt 3 * Real.sqrt (4 / 3 - t ^ 2)) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : t < 2 * Rcap := by linarith [ht.2]
    have h1 : HasDerivAt (fun x : ℝ => (Real.exp (4 * (1 - x ^ 2)) - 1) / (2 * 4))
        (-t * Real.exp (4 * (1 - t ^ 2))) t := by
      have ha : HasDerivAt (fun x : ℝ => 4 * (1 - x ^ 2)) (-8 * t) t := by
        have := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2)).const_mul 4
        exact this.congr_deriv (by simp only [id_eq]; ring)
      exact (((Real.hasDerivAt_exp _).comp t ha).sub_const 1 |>.div_const (2 * 4)).congr_deriv (by
        change Real.exp (4 * (1 - t ^ 2)) * (-8 * t) / (2 * 4) = -t * Real.exp (4 * (1 - t ^ 2)); ring)
    have h1' : HasDerivAt (fun x : ℝ => (Real.exp (4 * (1 - x ^ 2)) - 1) / (2 * 4))
        (-t * Real.exp (4 * (1 - t ^ 2))) t := h1
    have h2' : HasDerivAt (fun x : ℝ => Real.sqrt 3 * (ovH x - ovH 1))
        (-(Real.sqrt 3 * Real.sqrt (4 / 3 - t ^ 2))) t :=
      (((ovH_hasDerivAt ht0 ht1).sub_const (ovH 1)).const_mul (Real.sqrt 3)).congr_deriv (by ring)
    exact (h1'.sub h2').congr_deriv (by ring)
  have hdg4_deriv : ∀ t ∈ Ioo (1 - δ) (1 + δ),
      HasDerivAt (fun x => -x * Real.exp (4 * (1 - x ^ 2)) + Real.sqrt 3 * Real.sqrt (4 / 3 - x ^ 2))
        ((8 * t ^ 2 - 1) * Real.exp (4 * (1 - t ^ 2)) - Real.sqrt 3 * t / Real.sqrt (4 / 3 - t ^ 2)) t := by
    intro t ht
    have hpos : 0 < 4 / 3 - t ^ 2 := by
      have : t < 2 * Rcap := by linarith [ht.2]
      have : 0 < t := by linarith [ht.1]
      nlinarith [two_Rcap_sq]
    have hs_pos : 0 < Real.sqrt (4 / 3 - t ^ 2) := Real.sqrt_pos.mpr hpos
    have ha : HasDerivAt (fun x : ℝ => 4 * (1 - x ^ 2)) (-8 * t) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2)).const_mul 4).congr_deriv (by dsimp only [id]; ring)
    have h1 : HasDerivAt (fun x : ℝ => -x * Real.exp (4 * (1 - x ^ 2)))
        ((8 * t ^ 2 - 1) * Real.exp (4 * (1 - t ^ 2))) t :=
      ((hasDerivAt_id t).neg.mul ((Real.hasDerivAt_exp _).comp t ha)).congr_deriv
        (by simp only [Function.comp_apply, Pi.neg_apply, id_eq]; ring)
    have hsub2 : HasDerivAt (fun x : ℝ => 4 / 3 - x ^ 2) (-2 * t) t :=
      ((hasDerivAt_const t (4 / 3 : ℝ)).sub ((hasDerivAt_id t).pow 2)).congr_deriv (by dsimp only [id]; ring)
    have hsq2 : HasDerivAt (fun x : ℝ => Real.sqrt (4 / 3 - x ^ 2)) (-t / Real.sqrt (4 / 3 - t ^ 2)) t :=
      ((Real.hasDerivAt_sqrt hpos.ne').comp t hsub2).congr_deriv (by field_simp [hs_pos.ne'])
    have h2 : HasDerivAt (fun x : ℝ => Real.sqrt 3 * Real.sqrt (4 / 3 - x ^ 2))
        (-(Real.sqrt 3 * t / Real.sqrt (4 / 3 - t ^ 2))) t :=
      (hsq2.const_mul (Real.sqrt 3)).congr_deriv (by field_simp [hs_pos.ne'])
    exact (h1.add h2).congr_deriv (by ring)
  -- For |t - 1| ≤ δ ≤ 1/64, g''(4, t) ≥ 1!
  have hdd_ge : ∀ t ∈ Ioo (1 - δ) (1 + δ),
      1 ≤ (8 * t ^ 2 - 1) * Real.exp (4 * (1 - t ^ 2)) - Real.sqrt 3 * t / Real.sqrt (4 / 3 - t ^ 2) := by
    intro t ht
    have h64 : δ ≤ 1 / 64 := min_le_left _ _
    have ht_lo : 63 / 64 ≤ t := by linarith [ht.1]
    have ht_hi : t ≤ 65 / 64 := by linarith [ht.2]
    have hpos_e : 6 / 7 ≤ Real.exp (4 * (1 - t ^ 2)) := by
      have : -1 / 7 ≤ 4 * (1 - t ^ 2) := by nlinarith
      linarith [Real.add_one_le_exp (4 * (1 - t ^ 2))]
    have hterm1 : (8 * t ^ 2 - 1) * Real.exp (4 * (1 - t ^ 2)) ≥ 5 := by
      have h8 : 8 * t ^ 2 - 1 ≥ 6 := by nlinarith
      nlinarith
    have hterm2 : Real.sqrt 3 * t / Real.sqrt (4 / 3 - t ^ 2) ≤ 4 := by
      have hsq : 4 / 3 - t ^ 2 ≥ 3 / 10 := by nlinarith
      have hsr : Real.sqrt (4 / 3 - t ^ 2) ≥ Real.sqrt (3 / 10) := Real.sqrt_le_sqrt hsq
      have hs_pos : 0 < Real.sqrt (4 / 3 - t ^ 2) := lt_of_lt_of_le (by positivity) hsr
      rw [div_le_iff₀ hs_pos]
      have hsq_lhs : (Real.sqrt 3 * t) ^ 2 ≤ (4 * Real.sqrt (3 / 10)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        nlinarith
      have : Real.sqrt 3 * t ≤ 4 * Real.sqrt (3 / 10) := by nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg (3 / 10)]
      linarith
    linarith
  have hnear : ∀ t ∈ Icc (1 - δ) (1 + δ), (1 / 2 : ℝ) * (t - 1) ^ 2 ≤ g 4 t := by
    let φ : ℝ → ℝ := fun t => g 4 t - (1 / 2) * (t - 1) ^ 2
    let φ' : ℝ → ℝ := fun t => -t * Real.exp (4 * (1 - t ^ 2)) + Real.sqrt 3 * Real.sqrt (4 / 3 - t ^ 2) - (t - 1)
    have hφ_d : ∀ t ∈ Icc (1 - δ) (1 + δ), HasDerivAt φ (φ' t) t := fun t ht =>
      (hg4_deriv t ht).sub ((((hasDerivAt_id t).sub_const 1).pow 2).const_mul (1 / 2) |>.congr_deriv (by simp only [id_eq]; ring))
    have hφ'_mono : MonotoneOn φ' (Icc (1 - δ) (1 + δ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by
        dsimp only [φ']; fun_prop)
        (fun t ht => ((hdg4_deriv t (by simpa [interior_Icc] using ht)).sub
          ((hasDerivAt_id t).sub_const 1)).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      have hd : HasDerivAt φ' ((8 * t ^ 2 - 1) * Real.exp (4 * (1 - t ^ 2)) - Real.sqrt 3 * t / Real.sqrt (4 / 3 - t ^ 2) - 1) t :=
        (hdg4_deriv t (by simpa [interior_Icc] using ht)).sub ((hasDerivAt_id t).sub_const 1)
      rw [hd.deriv]; linarith [hdd_ge t (by simpa [interior_Icc] using ht)]
    have hφ'1 : φ' 1 = 0 := by
      dsimp only [φ']
      have hsq : Real.sqrt (4 / 3 - (1 : ℝ) ^ 2) = 1 / Real.sqrt 3 := by
        rw [show (4 / 3 - (1 : ℝ) ^ 2 : ℝ) = 1 / 3 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one]
      rw [hsq]; field_simp [(by positivity : Real.sqrt 3 ≠ 0)]; simp
    have hφ1 : φ 1 = 0 := by simp [φ, g]
    intro t ht
    have hnn : 0 ≤ φ t := by
      by_cases hle : 1 ≤ t
      · have hinc : MonotoneOn φ (Icc 1 (1 + δ)) :=
          monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            (fun x hx => (hφ_d x ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt)
            (fun x hx => (hφ_d x ⟨by linarith [(interior_subset hx).1], (interior_subset hx).2⟩).differentiableAt.differentiableWithinAt)
            fun x hx => by
              have hx' := interior_subset hx
              rw [(hφ_d x ⟨by linarith [hx'.1], hx'.2⟩).deriv, ← hφ'1]
              exact hφ'_mono ⟨by linarith, by linarith⟩ ⟨by linarith [hx'.1], hx'.2⟩ hx'.1
        rw [← hφ1]; exact hinc ⟨le_rfl, by linarith⟩ ⟨hle, ht.2⟩ hle
      · have hdec : AntitoneOn φ (Icc (1 - δ) 1) :=
          antitoneOn_of_deriv_nonpos (convex_Icc _ _)
            (fun x hx => (hφ_d x ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
            (fun x hx => (hφ_d x ⟨(interior_subset hx).1, by linarith [(interior_subset hx).2]⟩).differentiableAt.differentiableWithinAt)
            fun x hx => by
              have hx' := interior_subset hx
              rw [(hφ_d x ⟨hx'.1, by linarith [hx'.2]⟩).deriv, ← hφ'1]
              exact hφ'_mono ⟨hx'.1, by linarith [hx'.2]⟩ ⟨by linarith, by linarith⟩ hx'.2
        rw [← hφ1]; exact hdec ⟨ht.1, le_of_not_ge hle⟩ ⟨by linarith, le_rfl⟩ (le_of_not_ge hle)
    dsimp only [φ] at hnn; linarith
  -- Step 2: for t ∈ [0, 1 - δ], exp(V₀ δ) / (2 V₀) dominates √3 * ovH 0 + 1
  have hlow_big : ∀ V : ℝ, 4 ≤ V → 2 * (Real.sqrt 3 * ovH 0 + 1) ≤ V * δ ^ 2 / 2 →
      ∀ t ∈ Icc (0 : ℝ) (1 - δ), 1 ≤ g V t := by
    intro V hV hbig t ht
    have h1t2 : δ ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hδ_pos]
    have hpos : 0 ≤ V * (1 - t ^ 2) := by nlinarith
    have hexp : 1 + V * (1 - t ^ 2) + (V * (1 - t ^ 2)) ^ 2 / 2 ≤ Real.exp (V * (1 - t ^ 2)) := by
      have := Real.sum_le_exp_of_nonneg hpos 3
      simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
    have hterm1 : Real.sqrt 3 * ovH 0 + 1 ≤ (Real.exp (V * (1 - t ^ 2)) - 1) / (2 * V) := by
      have hvd : V * δ ≤ V * (1 - t ^ 2) := by nlinarith
      have h1 : (V * δ) ^ 2 / 2 ≤ Real.exp (V * (1 - t ^ 2)) - 1 := by
        nlinarith [sq_nonneg (V * (1 - t ^ 2) - V * δ), hpos, mul_nonneg (by linarith : 0 ≤ V) hδ_pos.le]
      rw [le_div_iff₀ (by linarith)]
      have h2 : (Real.sqrt 3 * ovH 0 + 1) * (2 * V) ≤ (V * δ) ^ 2 / 2 := by nlinarith [hbig]
      linarith
    have hov : ovH t - ovH 1 ≤ ovH 0 := by
      linarith [ovH_antitoneOn (Set.mem_Ici.mpr le_rfl) ht.1 ht.1, ovH_nonneg 1]
    dsimp only [g]; nlinarith [Real.sqrt_nonneg 3]
  -- Step 3: for t ∈ [1 + δ, 2 Q], ovH 1 - ovH t ≥ η > 0
  let η : ℝ := ovH 1 - ovH (1 + δ)
  have hη : 0 < η := sub_pos.mpr (ovH_strictAnti_near_one hδ_pos)
  set V₀ : ℝ := max 6 (max (4 * (Real.sqrt 3 * ovH 0 + 1) / δ ^ 2) (1 / (Real.sqrt 3 * η))) with hV₀_def
  set c₀ : ℝ := min (1 / 2) (min 1 (Real.sqrt 3 * η / (2 * (2 * Q) ^ 2))) with hc₀_def
  have hη_copy := hη
  have hδ_pos_copy := hδ_pos
  have hV₀_ge6 : 6 ≤ V₀ := le_trans (by norm_num) (le_max_left _ _)
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (lt_min one_pos (by positivity))
  have hc₀_le1 : c₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hc₀_lehalf : c₀ ≤ 1 / 2 := min_le_left _ _
  have hc₀_le_tail : c₀ ≤ Real.sqrt 3 * η / (2 * (2 * Q) ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  have hV₀_ge_low : 4 * (Real.sqrt 3 * ovH 0 + 1) / δ ^ 2 ≤ V₀ := (le_max_left _ _).trans (le_max_right 6 _)
  have hV₀_ge_tail : 1 / (Real.sqrt 3 * η) ≤ V₀ := (le_max_right _ _).trans (le_max_right 6 _)
  have hη_def : η = ovH 1 - ovH (1 + δ) := rfl
  clear_value η V₀ c₀
  refine ⟨V₀, c₀, hV₀_ge6, hc₀_pos, fun v hv t ht0 htQ => ?_⟩
  have hV4 : 4 ≤ v := by linarith
  by_cases h1 : t < 1 - δ
  · have hVbig : 2 * (Real.sqrt 3 * ovH 0 + 1) ≤ v * δ ^ 2 / 2 := by
      have hge := hV₀_ge_low.trans hv
      rw [div_le_iff₀ (sq_pos_of_pos hδ_pos_copy)] at hge; linarith
    have hg1 := hlow_big v hV4 hVbig t ⟨ht0, h1.le⟩
    have ht1 : (t - 1) ^ 2 ≤ 1 := by nlinarith
    exact le_trans (mul_le_of_le_one_left (sq_nonneg _) hc₀_le1) (le_trans ht1 hg1)
  · by_cases h2 : t ≤ 1 + δ
    · have hgn := hnear t ⟨le_of_not_gt h1, h2⟩
      have hm := hmono (by norm_num : (0 : ℝ) < 4) hV4 t
      calc c₀ * (t - 1) ^ 2 ≤ (1 / 2 : ℝ) * (t - 1) ^ 2 := mul_le_mul_of_nonneg_right hc₀_lehalf (sq_nonneg _)
        _ ≤ g 4 t := hgn
        _ ≤ g v t := hm
    · have htgt : 1 + δ < t := lt_of_not_ge h2
      have hηt : η ≤ ovH 1 - ovH t := by
        have hanti := ovH_antitoneOn (Set.mem_Ici.mpr (by linarith : 0 ≤ 1 + δ)) (Set.mem_Ici.mpr ht0) htgt.le
        rw [hη_def]; linarith
      have hv_pos : 0 < v := by linarith
      change c₀ * (t - 1) ^ 2 ≤ (Real.exp (v * (1 - t ^ 2)) - 1) / (2 * v) - Real.sqrt 3 * (ovH t - ovH 1)
      exact steep_tail_bound hv_pos hQ hη_copy ht0 htQ hηt (hV₀_ge_tail.trans hv) hc₀_le_tail

/-! ### 3. Connectedness of the Delaunay graph in every spherical cap (LB10) -/

/-- The geodesic-closest vertices to `z` along a great-circle arc from `x i ∈ cap` to `z`
    all remain inside the same cap. -/
private lemma cap_arc_stays_in_cap {z a c : X} (hz : sphere z) (ha : sphere a) (hc : sphere c)
    {r₀ : ℝ} (hza : chord z a ≤ r₀) (hr₀ : r₀ < 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {w : X} (hw : w = (Real.sqrt (dot ((1 - t) • a + t • z) ((1 - t) • a + t • z)))⁻¹ •
      ((1 - t) • a + t • z))
    (hge : dot w a ≤ dot w c) :
    chord z c ≤ r₀ := by
  have ha_dot : 1 / 2 < dot z a := by
    have := chord_sq_sphere hz ha; nlinarith [chord_nonneg z a, sq_nonneg r₀]
  have hza_gt : -1 < dot z a := by linarith
  have hnorm_pos : 0 < dot ((1 - t) • a + t • z) ((1 - t) • a + t • z) := by
    have h1 : dot ((1 - t) • a + t • z) ((1 - t) • a + t • z) =
        (1 - t) ^ 2 + t ^ 2 + 2 * t * (1 - t) * dot z a := by
      have ha' : dot a a = 1 := ha; have hz' : dot z z = 1 := hz
      simp only [dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha' hz' ⊢
      linear_combination (1 - t) ^ 2 * ha' + t ^ 2 * hz'
    rw [h1]
    have hsq1 : (1 - t) ^ 2 + t ^ 2 = (1 - 2 * t) ^ 2 / 2 + 1 / 2 := by ring
    have hprod_nn : 0 ≤ 2 * t * (1 - t) := by nlinarith [ht0, ht1]
    nlinarith [sq_nonneg (1 - 2 * t)]
  have hw_sph : sphere w := by
    rw [hw]; unfold sphere
    set D : ℝ := dot ((1 - t) • a + t • z) ((1 - t) • a + t • z)
    have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hnorm_pos.le
    have hD_def : D = ((1 - t) • a + t • z) 0 * ((1 - t) • a + t • z) 0 +
        ((1 - t) • a + t • z) 1 * ((1 - t) • a + t • z) 1 +
        ((1 - t) • a + t • z) 2 * ((1 - t) • a + t • z) 2 := by
      change dot _ _ = _; unfold dot; rw [Fin.sum_univ_three]
    rw [dot, Fin.sum_univ_three]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hsr : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hnorm_pos).ne'
    have hmul : (Real.sqrt D)⁻¹ * ((1 - t) • a + t • z) 0 * ((Real.sqrt D)⁻¹ * ((1 - t) • a + t • z) 0) +
        (Real.sqrt D)⁻¹ * ((1 - t) • a + t • z) 1 * ((Real.sqrt D)⁻¹ * ((1 - t) • a + t • z) 1) +
        (Real.sqrt D)⁻¹ * ((1 - t) • a + t • z) 2 * ((Real.sqrt D)⁻¹ * ((1 - t) • a + t • z) 2) =
        (Real.sqrt D ^ 2)⁻¹ * D := by rw [hD_def]; ring
    rw [hmul, hsq, inv_mul_cancel₀ hnorm_pos.ne']
  have hd_bd : ∀ u v : X, sphere u → sphere v → dot u v ∈ Icc (-1 : ℝ) 1 := by
    intro u v hu hv
    rw [← inner_toE3 u v]
    have hnu : ‖toE3 u‖ = 1 := by have := norm_sq_toE3 u; rw [hu] at this; nlinarith [norm_nonneg (toE3 u)]
    have hnv : ‖toE3 v‖ = 1 := by have := norm_sq_toE3 v; rw [hv] at this; nlinarith [norm_nonneg (toE3 v)]
    exact abs_le.mp (by simpa [hnu, hnv] using abs_real_inner_le_norm (toE3 u) (toE3 v))
  -- Geodesic triangle inequality directly from InnerProductGeometry.angle_le_angle_add_angle
  have hang_tri : ∀ u v p : X, sphere u → sphere v → sphere p →
      Real.arccos (dot u p) ≤ Real.arccos (dot u v) + Real.arccos (dot v p) := by
    intro u v p hu hv hp
    have h1 := InnerProductGeometry.angle_le_angle_add_angle (toE3 u) (toE3 v) (toE3 p)
    have hangle : ∀ x y : X, sphere x → sphere y →
        InnerProductGeometry.angle (toE3 x) (toE3 y) = Real.arccos (dot x y) := by
      intro x y hx hy
      rw [InnerProductGeometry.angle, inner_toE3]
      have hnx : ‖toE3 x‖ = 1 := by have := norm_sq_toE3 x; rw [hx] at this; nlinarith [norm_nonneg (toE3 x)]
      have hny : ‖toE3 y‖ = 1 := by have := norm_sq_toE3 y; rw [hy] at this; nlinarith [norm_nonneg (toE3 y)]
      simp [hnx, hny]
    rwa [hangle u p hu hp, hangle u v hu hv, hangle v p hv hp] at h1
  have hnorm_le_one : Real.sqrt (dot ((1 - t) • a + t • z) ((1 - t) • a + t • z)) ≤ 1 := by
    apply Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
    have h1 : dot ((1 - t) • a + t • z) ((1 - t) • a + t • z) =
        (1 - t) ^ 2 + t ^ 2 + 2 * t * (1 - t) * dot z a := by
      have ha' : dot a a = 1 := ha; have hz' : dot z z = 1 := hz
      simp only [dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha' hz' ⊢
      linear_combination (1 - t) ^ 2 * ha' + t ^ 2 * hz'
    have hprod_nn : 0 ≤ 2 * t * (1 - t) := by nlinarith [ht0, ht1]
    have hle1 : dot z a ≤ 1 := (hd_bd z a hz ha).2
    rw [h1]; nlinarith
  set N0 : ℝ := Real.sqrt (dot ((1 - t) • a + t • z) ((1 - t) • a + t • z))
  have hdzw_eq : dot z w = ((1 - t) * dot z a + t) / N0 := by
    rw [hw]
    have hz' : dot z z = 1 := hz
    simp only [dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz' ⊢
    rw [div_eq_inv_mul]; change _ = N0⁻¹ * _; linear_combination N0⁻¹ * t * hz'
  have hdwa_eq : dot w a = ((1 - t) + t * dot z a) / N0 := by
    rw [hw]
    have ha' : dot a a = 1 := ha
    simp only [dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha' ⊢
    rw [div_eq_inv_mul]; change _ = N0⁻¹ * _; linear_combination N0⁻¹ * (1 - t) * ha'
  have hdzw_pos : 0 < dot z w := by
    rw [hdzw_eq]; exact div_pos (by nlinarith) (Real.sqrt_pos.mpr hnorm_pos)
  have hdwa_pos : 0 < dot w a := by
    rw [hdwa_eq]; exact div_pos (by nlinarith) (Real.sqrt_pos.mpr hnorm_pos)
  have hang_eq : Real.arccos (dot z w) + Real.arccos (dot w a) = Real.arccos (dot z a) := by
    let α := Real.arccos (dot z w); let β := Real.arccos (dot w a)
    have hα0 : 0 ≤ α := Real.arccos_nonneg _
    have hβ0 : 0 ≤ β := Real.arccos_nonneg _
    have hα_lt : α < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hdzw_pos
    have hβ_lt : β < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hdwa_pos
    have hsum_le : α + β ≤ Real.pi := by linarith
    have hcos_eq : Real.cos (α + β) = dot z a := by
      have hsα : Real.cos α = dot z w := Real.cos_arccos (hd_bd z w hz hw_sph).1 (hd_bd z w hz hw_sph).2
      have hsβ : Real.cos β = dot w a := Real.cos_arccos (hd_bd w a hw_sph ha).1 (hd_bd w a hw_sph ha).2
      rw [Real.cos_add, hsα, hsβ, Real.sin_arccos, Real.sin_arccos]
      have hN : 0 < N0 := Real.sqrt_pos.mpr hnorm_pos
      have hN2 : N0 ^ 2 = (1 - t) ^ 2 + t ^ 2 + 2 * t * (1 - t) * dot z a := by
        dsimp only [N0]; rw [Real.sq_sqrt hnorm_pos.le]
        have ha' : dot a a = 1 := ha; have hz' : dot z z = 1 := hz
        simp only [dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha' hz' ⊢
        linear_combination (1 - t) ^ 2 * ha' + t ^ 2 * hz'
      have hzw : dot z w = ((1 - t) * dot z a + t) / N0 := hdzw_eq
      have hwa : dot w a = ((1 - t) + t * dot z a) / N0 := hdwa_eq
      have hsq_nn : 0 ≤ 1 - dot z a ^ 2 := by nlinarith [(hd_bd z a hz ha).1, (hd_bd z a hz ha).2]
      have h1 : 1 - dot z w ^ 2 = ((1 - t) * Real.sqrt (1 - dot z a ^ 2) / N0) ^ 2 := by
        rw [hzw, div_pow, div_pow, mul_pow, Real.sq_sqrt hsq_nn]
        field_simp [hN.ne']; linear_combination hN2
      have h2 : 1 - dot w a ^ 2 = (t * Real.sqrt (1 - dot z a ^ 2) / N0) ^ 2 := by
        rw [hwa, div_pow, div_pow, mul_pow, Real.sq_sqrt hsq_nn]
        field_simp [hN.ne']; linear_combination hN2
      rw [h1, h2, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
      rw [hzw, hwa]; field_simp [hN.ne']
      rw [Real.sq_sqrt hsq_nn]
      linear_combination -(dot z a) * hN2
    rw [← hcos_eq, Real.arccos_cos (by linarith) hsum_le]
  have hle_wc : Real.arccos (dot w c) ≤ Real.arccos (dot w a) := Real.arccos_le_arccos hge
  have hle_zc : Real.arccos (dot z c) ≤ Real.arccos (dot z a) := by
    linarith [hang_tri z w c hz hw_sph hc]
  have hdot_ge : dot z a ≤ dot z c := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _) hle_zc
    rwa [Real.cos_arccos (hd_bd z a hz ha).1 (hd_bd z a hz ha).2,
      Real.cos_arccos (hd_bd z c hz hc).1 (hd_bd z c hz hc).2] at this
  have hsq_le : chord z c ^ 2 ≤ chord z a ^ 2 := by
    rw [chord_sq_sphere hz hc, chord_sq_sphere hz ha]; linarith
  nlinarith [chord_nonneg z c, chord_nonneg z a]

lemma cap_delaunay_card_ge {n : ℕ} {x : Fin n → X} {q Q : ℝ}
    (hx : net q Q n x) (hQ : Q < H n) (hH1 : 1 ≤ H n) (h4 : noFour x)
    {z : X} (hz : sphere z) :
    let V := Finset.univ.filter (fun i : Fin n => H n * chord z (x i) ≤ Rcap)
    let E := (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 ∈ V ∧ p.2 ∈ V ∧ edge x p.1 p.2)
    2 * (V.card : ℝ) - 2 ≤ (E.card : ℝ) := by
  intro V E
  by_cases hVempty : V = ∅
  · simp [hVempty]; linarith [Nat.cast_nonneg (α := ℝ) E.card]
  have hVne : V.Nonempty := Finset.nonempty_iff_ne_empty.mpr hVempty
  have hHp : 0 < H n := lt_of_lt_of_le one_pos hH1
  have hr₀_lt : Rcap / H n < 1 := by
    rw [div_lt_one hHp]
    have : Rcap < 1 := by
      have : Rcap ^ 2 < 1 ^ 2 := by rw [Rcap_sq]; norm_num
      nlinarith [Rcap_pos]
    linarith
  -- Connectivity of V under E
  let adj : Fin n → Fin n → Prop := fun a c => a ∈ V ∧ c ∈ V ∧ edge x a c
  let reach : Fin n → Fin n → Prop := Relation.ReflTransGen adj
  have hmax_pair : ∀ w : X, sphere w → ∀ a c : Fin n,
      a ≠ c → (∀ k, dot w (x k) ≤ dot w (x a)) → (∀ k, dot w (x k) ≤ dot w (x c)) →
      edge x a c := by
    intro w hw a c hac hma hmc
    let M := Finset.univ.filter (fun k : Fin n => ∀ j, dot w (x j) ≤ dot w (x k))
    have haM : a ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hma⟩
    have hcM : c ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmc⟩
    have hMle : M.card ≤ 3 := h4 w hw
    have hMge : 2 ≤ M.card := by
      have hsub : ({a, c} : Finset (Fin n)) ⊆ M := fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      calc 2 = ({a, c} : Finset (Fin n)).card := by simp [hac]
        _ ≤ M.card := Finset.card_le_card hsub
    have heq_ac : dot w (x a) = dot w (x c) := le_antisymm (hmc a) (hma c)
    by_cases hM2 : M.card = 2
    · have hMeq : M = {a, c} := (Finset.eq_of_subset_of_card_le
        (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
        (by simp [hac, hM2])).symm
      refine ⟨hac, w, hw, heq_ac, fun k hka hkc => ?_⟩
      refine lt_of_le_of_ne (hma k) fun heq => ?_
      have hkM : k ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by linarith [hma j]⟩
      rw [hMeq] at hkM
      simp only [Finset.mem_insert, Finset.mem_singleton] at hkM
      rcases hkM with rfl | rfl <;> contradiction
    · have hM3 : M.card = 3 := by omega
      have hdiff : (M \ ({a, c} : Finset (Fin n))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hem
        have hsub : M ⊆ {a, c} := Finset.sdiff_eq_empty_iff_subset.mp hem
        have := Finset.card_le_card hsub; simp [hac] at this; omega
      obtain ⟨d, hd⟩ := hdiff
      have hdM : d ∈ M := (Finset.mem_sdiff.mp hd).1
      have hda : d ≠ a := fun h => (Finset.mem_sdiff.mp hd).2 (by simp [h])
      have hdc : d ≠ c := fun h => (Finset.mem_sdiff.mp hd).2 (by simp [h])
      have hface : face x a c d :=
        ⟨hac, hda.symm, hdc.symm, w, hw, heq_ac,
          le_antisymm ((Finset.mem_filter.mp hdM).2 a) (hma d), hma⟩
      exact hface.edge hx hQ h4
  obtain ⟨i₀, hi₀V, hi₀max⟩ := Finset.exists_max_image V (fun i => dot z (x i)) hVne
  have hi₀_all : ∀ k : Fin n, dot z (x k) ≤ dot z (x i₀) := by
    intro k
    by_cases hk : k ∈ V
    · exact hi₀max k hk
    · have hk_gt : Rcap < H n * chord z (x k) := by
        exact lt_of_not_ge (fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have hi₀_le : H n * chord z (x i₀) ≤ Rcap := (Finset.mem_filter.mp hi₀V).2
      have hsq : chord z (x i₀) ^ 2 < chord z (x k) ^ 2 := by
        have h1 : chord z (x i₀) ≤ Rcap / H n := (le_div_iff₀' hHp).mpr hi₀_le
        have h2 : Rcap / H n < chord z (x k) := (div_lt_iff₀' hHp).mpr hk_gt
        nlinarith [chord_nonneg z (x i₀)]
      rw [chord_sq_sphere hz (hx.1.1 i₀), chord_sq_sphere hz (hx.1.1 k)] at hsq
      linarith
  have hconn : ∀ i ∈ V, reach i i₀ := by
    intro i hi
    have hza : chord z (x i) ≤ Rcap / H n :=
      (le_div_iff₀' hHp).mpr (Finset.mem_filter.mp hi).2
    let γ : ℝ → X := fun t =>
      (Real.sqrt (dot ((1 - t) • x i + t • z) ((1 - t) • x i + t • z)))⁻¹ • ((1 - t) • x i + t • z)
    have hγ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < dot ((1 - t) • x i + t • z) ((1 - t) • x i + t • z) := by
      intro t ht
      have ha_dot : -1 < dot z (x i) := by
        have := chord_sq_sphere hz (hx.1.1 i); nlinarith [chord_nonneg z (x i), hr₀_lt]
      have h1 : dot ((1 - t) • x i + t • z) ((1 - t) • x i + t • z) =
          (1 - t) ^ 2 + t ^ 2 + 2 * t * (1 - t) * dot z (x i) := by
        have hsi := hx.1.1 i
        unfold sphere at hsi hz
        simp only [dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsi hz ⊢
        nlinarith
      rw [h1]
      by_cases hmid : t = 1 / 2
      · subst hmid; linarith
      · have h2 : 0 ≤ 2 * t * (1 - t) := by nlinarith [ht.1, ht.2]
        nlinarith [sq_pos_of_ne_zero (show 1 - 2 * t ≠ 0 by intro h; exact hmid (by linarith))]
    have hγ_sph : ∀ t ∈ Icc (0 : ℝ) 1, sphere (γ t) := by
      intro t ht
      have hp := hγ_pos t ht
      set D : ℝ := dot ((1 - t) • x i + t • z) ((1 - t) • x i + t • z)
      have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hp.le
      have hD_def : D = ((1 - t) • x i + t • z) 0 * ((1 - t) • x i + t • z) 0 +
          ((1 - t) • x i + t • z) 1 * ((1 - t) • x i + t • z) 1 +
          ((1 - t) • x i + t • z) 2 * ((1 - t) • x i + t • z) 2 := by
        change dot _ _ = _; unfold dot; rw [Fin.sum_univ_three]
      unfold sphere γ; rw [dot, Fin.sum_univ_three]; simp only [Pi.smul_apply, smul_eq_mul]
      have hmul : (Real.sqrt D)⁻¹ * ((1 - t) • x i + t • z) 0 * ((Real.sqrt D)⁻¹ * ((1 - t) • x i + t • z) 0) +
          (Real.sqrt D)⁻¹ * ((1 - t) • x i + t • z) 1 * ((Real.sqrt D)⁻¹ * ((1 - t) • x i + t • z) 1) +
          (Real.sqrt D)⁻¹ * ((1 - t) • x i + t • z) 2 * ((Real.sqrt D)⁻¹ * ((1 - t) • x i + t • z) 2) =
          (Real.sqrt D ^ 2)⁻¹ * D := by rw [hD_def]; ring
      change (Real.sqrt D)⁻¹ * ((1 - t) • x i + t • z) 0 * ((Real.sqrt D)⁻¹ * ((1 - t) • x i + t • z) 0) +
          (Real.sqrt D)⁻¹ * ((1 - t) • x i + t • z) 1 * ((Real.sqrt D)⁻¹ * ((1 - t) • x i + t • z) 1) +
          (Real.sqrt D)⁻¹ * ((1 - t) • x i + t • z) 2 * ((Real.sqrt D)⁻¹ * ((1 - t) • x i + t • z) 2) = 1
      rw [hmul, hsq, inv_mul_cancel₀ hp.ne']
    have hγ_cont : ContinuousOn γ (Icc 0 1) := by
      intro t ht
      have hp := hγ_pos t ht
      have hnum : Continuous (fun s : ℝ => (1 - s) • x i + s • z) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
      have hden : Continuous (fun s : ℝ => Real.sqrt (dot ((1 - s) • x i + s • z) ((1 - s) • x i + s • z))) :=
        Real.continuous_sqrt.comp (by
          have : (fun s : ℝ => dot ((1 - s) • x i + s • z) ((1 - s) • x i + s • z)) =
              fun s => ((1 - s) * x i 0 + s * z 0) * ((1 - s) * x i 0 + s * z 0) +
                ((1 - s) * x i 1 + s * z 1) * ((1 - s) * x i 1 + s * z 1) +
                ((1 - s) * x i 2 + s * z 2) * ((1 - s) * x i 2 + s * z 2) := by
            ext s; simp [dot, Fin.sum_univ_three]
          rw [this]; fun_prop)
      exact (hden.continuousWithinAt.inv₀ (Real.sqrt_pos.mpr hp).ne').smul hnum.continuousWithinAt
    let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ∃ j : Fin n, (∀ k, dot (γ t) (x k) ≤ dot (γ t) (x j)) ∧ reach i j}
    have hS_closed : IsClosed (Subtype.val ⁻¹' S : Set (Icc (0 : ℝ) 1)) := by
      have hfin : (Subtype.val ⁻¹' S : Set (Icc (0 : ℝ) 1)) =
          ⋃ j ∈ (Finset.univ.filter fun j => reach i j),
            {t : Icc (0 : ℝ) 1 | ∀ k : Fin n, dot (γ t.1) (x k) ≤ dot (γ t.1) (x j)} := by
        ext ⟨t, ht⟩; simp only [mem_preimage, mem_iUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, mem_ofPred_eq, S, ht]
        constructor
        · rintro ⟨j, hm, hr⟩; exact ⟨j, hr, hm⟩
        · rintro ⟨j, hr, hm⟩; exact ⟨j, hm, hr⟩
      rw [hfin]
      refine isClosed_biUnion_finset fun j _ => ?_
      rw [show {t : Icc (0 : ℝ) 1 | ∀ k, dot (γ t.1) (x k) ≤ dot (γ t.1) (x j)} =
          ⋂ k : Fin n, {t : Icc (0 : ℝ) 1 | dot (γ t.1) (x k) ≤ dot (γ t.1) (x j)} by ext; simp]
      refine isClosed_iInter fun k => isClosed_le ?_ ?_
      · exact (by unfold dot; fun_prop : Continuous fun w : X => dot w (x k)).comp
          hγ_cont.domRestrict
      · exact (by unfold dot; fun_prop : Continuous fun w : X => dot w (x j)).comp
          hγ_cont.domRestrict
    have hS_open : IsOpen (Subtype.val ⁻¹' S : Set (Icc (0 : ℝ) 1)) := by
      rw [isOpen_iff_mem_nhds]
      intro ⟨t, ht⟩ ⟨_, j, hjmax, hjr⟩
      have hjV : j ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (le_div_iff₀' hHp).mp (cap_arc_stays_in_cap hz (hx.1.1 i) (hx.1.1 j) hza hr₀_lt ht.1 ht.2 rfl (hjmax i))⟩
      let bad := Finset.univ.filter (fun k : Fin n => dot (γ t) (x k) < dot (γ t) (x j))
      have hev : ∀ᶠ s : Icc (0 : ℝ) 1 in 𝓝 ⟨t, ht⟩,
          ∀ k ∈ bad, dot (γ s.1) (x k) < dot (γ s.1) (x j) := by
        refine (Filter.eventually_all_finset bad).mpr fun k hk => ?_
        have hlt : dot (γ t) (x k) < dot (γ t) (x j) := (Finset.mem_filter.mp hk).2
        have hc1 : Continuous (fun s : Icc (0 : ℝ) 1 => dot (γ s.1) (x k)) :=
          (by unfold dot; fun_prop : Continuous fun w : X => dot w (x k)).comp hγ_cont.domRestrict
        have hc2 : Continuous (fun s : Icc (0 : ℝ) 1 => dot (γ s.1) (x j)) :=
          (by unfold dot; fun_prop : Continuous fun w : X => dot w (x j)).comp hγ_cont.domRestrict
        exact (isOpen_lt hc1 hc2).mem_nhds hlt
      filter_upwards [hev] with ⟨s, hs⟩ hbad
      refine ⟨hs, ?_⟩
      obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image Finset.univ (fun k => dot (γ s) (x k))
        ⟨j, Finset.mem_univ j⟩
      have hk_eq : dot (γ t) (x k) = dot (γ t) (x j) := by
        refine le_antisymm (hjmax k) ?_
        by_contra hlt; push Not at hlt
        have := hbad k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        linarith [hkmax j (Finset.mem_univ j)]
      have hkmax_t : ∀ m, dot (γ t) (x m) ≤ dot (γ t) (x k) := fun m => (hjmax m).trans_eq hk_eq.symm
      have hkV : k ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (le_div_iff₀' hHp).mp (cap_arc_stays_in_cap hz (hx.1.1 i) (hx.1.1 k) hza hr₀_lt ht.1 ht.2 rfl (hkmax_t i))⟩
      refine ⟨k, fun m => hkmax m (Finset.mem_univ m), ?_⟩
      by_cases hkj : j = k
      · subst hkj; exact hjr
      · exact hjr.tail ⟨hjV, hkV, hmax_pair (γ t) (hγ_sph t ht) j k hkj hjmax hkmax_t⟩
    have h0 : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Icc (0 : ℝ) 1) ∈ Subtype.val ⁻¹' S := by
      refine ⟨⟨le_rfl, zero_le_one⟩, i, ?_, Relation.ReflTransGen.refl⟩
      intro k
      have hγ0 : γ 0 = x i := by
        have hsi : dot (x i) (x i) = 1 := hx.1.1 i
        dsimp only [γ]; simp [hsi]
      rw [hγ0]
      have hsq : chord (x i) (x k) ^ 2 ≥ 0 := sq_nonneg _
      have := chord_sq_sphere (hx.1.1 i) (hx.1.1 k)
      have hsi := hx.1.1 i; unfold sphere at hsi; linarith
    have huniv : (Subtype.val ⁻¹' S : Set (Icc (0 : ℝ) 1)) = Set.univ :=
      (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨_, h0⟩)
    have h1 : (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : Icc (0 : ℝ) 1) ∈ Subtype.val ⁻¹' S := by
      rw [huniv]; trivial
    obtain ⟨_, j, hjmax, hjr⟩ := h1
    have hzd : dot z z = 1 := hz
    have hγ1 : γ 1 = z := by dsimp only [γ]; simp [hzd]
    rw [hγ1] at hjmax
    have hjV : j ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (le_div_iff₀' hHp).mp (cap_arc_stays_in_cap hz (hx.1.1 i) (hx.1.1 j) hza hr₀_lt zero_le_one le_rfl rfl (by
        have hγ1' : (Real.sqrt (dot ((1 - (1 : ℝ)) • x i + (1 : ℝ) • z) ((1 - (1 : ℝ)) • x i + (1 : ℝ) • z)))⁻¹ •
            ((1 - (1 : ℝ)) • x i + (1 : ℝ) • z) = z := by simp [hzd]
        rw [hγ1']; exact hjmax i))⟩
    by_cases hje : j = i₀
    · subst hje; exact hjr
    · exact hjr.tail ⟨hjV, hi₀V, hmax_pair z hz j i₀ hje hjmax hi₀_all⟩
  -- Grow from {i₀} by induction on V.card - R.card!
  have hstep : ∀ d : ℕ, ∀ R : Finset (Fin n), R ⊆ V → i₀ ∈ R →
      V.card - R.card = d →
      2 * (V.card - R.card) ≤ (E.filter fun p => ¬(p.1 ∈ R ∧ p.2 ∈ R)).card := by
    intro d
    induction d with
    | zero => intro R _ _ hd; simp [hd]
    | succ d ih =>
      intro R hRV hi0 hd
      have hlt : R.card < V.card := by omega
      have hdiff : (V \ R).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h); omega
      obtain ⟨u, hu⟩ := hdiff
      have huV : u ∈ V := (Finset.mem_sdiff.mp hu).1
      have huR : u ∉ R := (Finset.mem_sdiff.mp hu).2
      have hex : ∃ a c : Fin n, a ∈ V ∧ c ∈ R ∧ a ∉ R ∧ edge x a c := by
        have hwalk : ∀ p, reach p i₀ → p ∉ R → ∃ a c, a ∈ V ∧ c ∈ R ∧ a ∉ R ∧ edge x a c := by
          intro p hr
          induction hr using Relation.ReflTransGen.head_induction_on with
          | refl => intro h; exact absurd hi0 h
          | @head a c hadj _ ih' =>
            intro haR
            by_cases hcR : c ∈ R
            · exact ⟨a, c, hadj.1, hcR, haR, hadj.2.2⟩
            · exact ih' hcR
        exact hwalk u (hconn u huV) huR
      obtain ⟨a, c, haV, hcR, haR, hage⟩ := hex
      let R' := insert a R
      have hR'V : R' ⊆ V := Finset.insert_subset haV hRV
      have hR'card : R'.card = R.card + 1 := Finset.card_insert_of_notMem haR
      have hih := ih R' hR'V (Finset.mem_insert_of_mem hi0) (by omega)
      have hsub : E.filter (fun p => ¬(p.1 ∈ R' ∧ p.2 ∈ R')) ⊆
          E.filter (fun p => ¬(p.1 ∈ R ∧ p.2 ∈ R)) := by
        intro p hp; simp only [Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, fun h => hp.2 ⟨Finset.mem_insert_of_mem h.1, Finset.mem_insert_of_mem h.2⟩⟩
      have hmem1 : (a, c) ∈ E.filter (fun p => ¬(p.1 ∈ R ∧ p.2 ∈ R)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, haV, hRV hcR, hage⟩, fun h => haR h.1⟩
      have hmem2 : (c, a) ∈ E.filter (fun p => ¬(p.1 ∈ R ∧ p.2 ∈ R)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRV hcR, haV, hage.symm⟩, fun h => haR h.2⟩
      have hnot1 : (a, c) ∉ E.filter (fun p => ¬(p.1 ∈ R' ∧ p.2 ∈ R')) :=
        fun h => (Finset.mem_filter.mp h).2 ⟨Finset.mem_insert_self a R, Finset.mem_insert_of_mem hcR⟩
      have hnot2 : (c, a) ∉ E.filter (fun p => ¬(p.1 ∈ R' ∧ p.2 ∈ R')) :=
        fun h => (Finset.mem_filter.mp h).2 ⟨Finset.mem_insert_of_mem hcR, Finset.mem_insert_self a R⟩
      have hne_pair : (a, c) ≠ (c, a) := fun h => hage.1 (congrArg Prod.fst h)
      have hsub2 : insert (a, c) (insert (c, a) (E.filter fun p => ¬(p.1 ∈ R' ∧ p.2 ∈ R'))) ⊆
          E.filter (fun p => ¬(p.1 ∈ R ∧ p.2 ∈ R)) :=
        Finset.insert_subset hmem1 (Finset.insert_subset hmem2 hsub)
      have hc2 := Finset.card_le_card hsub2
      rw [Finset.card_insert_of_notMem (by
            rw [Finset.mem_insert]; rintro (h | h); exact hne_pair h; exact hnot1 h),
        Finset.card_insert_of_notMem hnot2] at hc2
      omega
  have hfinal_nat : 2 * (V.card - 1) ≤ E.card := by
    have hs0 := hstep (V.card - 1) {i₀}
      (Finset.singleton_subset_iff.mpr hi₀V) (Finset.mem_singleton_self i₀) (by simp)
    simp only [Finset.card_singleton] at hs0
    exact le_trans hs0 (Finset.card_le_card (Finset.filter_subset _ _))
  have h1le : 1 ≤ V.card := Finset.one_le_card.mpr hVne
  have hnat : (2 : ℝ) * (V.card : ℝ) - 2 ≤ (E.card : ℝ) := by
    have hZ : (2 * (V.card : ℤ) - 2) ≤ (E.card : ℤ) := by omega
    exact_mod_cast hZ
  exact hnat

/-! ### 4. Lambert equal-area cap overlap bound and LB12 -/

lemma s2Prob_cap_area {z : X} (hz : sphere z) {n : ℕ} (hn : 0 < n) {R : ℝ}
    (hR0 : 0 < R) (hRH : R ≤ 2 * H n) :
    4 * Real.pi * H n ^ 2 * (s2Prob {y : X | H n * chord z y ≤ R}).toReal = Real.pi * R ^ 2 := by
  have hHp : 0 < H n := H_pos hn
  have hI : ∀ᵐ y ∂s2Prob,
      ({y : X | H n * chord z y ≤ R}).indicator (fun _ => (1 : ℝ)) y =
        (Set.Ici (1 - R ^ 2 / (2 * H n ^ 2))).indicator (fun _ => (1 : ℝ)) (dot z y) := by
    filter_upwards [s2Prob_ae_sphere] with y hy
    have hiff : H n * chord z y ≤ R ↔ 1 - R ^ 2 / (2 * H n ^ 2) ≤ dot z y := by
      have hsq : H n * chord z y ≤ R ↔ (H n * chord z y) ^ 2 ≤ R ^ 2 := by
        constructor
        · intro h; exact pow_le_pow_left₀ (mul_nonneg hHp.le (chord_nonneg z y)) h 2
        · intro h; nlinarith [chord_nonneg z y, mul_nonneg hHp.le (chord_nonneg z y)]
      rw [hsq, mul_pow, chord_sq_sphere hz hy]
      constructor
      · intro h; have : R ^ 2 / (2 * H n ^ 2) ≥ 1 - dot z y := by
          rw [ge_iff_le, le_div_iff₀ (mul_pos two_pos (sq_pos_of_pos hHp))]; linarith
        linarith
      · intro h; have : 1 - dot z y ≤ R ^ 2 / (2 * H n ^ 2) := by linarith
        rw [le_div_iff₀ (mul_pos two_pos (sq_pos_of_pos hHp))] at this; linarith
    simp [indicator, hiff]
  have hm : MeasurableSet {y : X | H n * chord z y ≤ R} :=
    measurableSet_le (by unfold chord; fun_prop) measurable_const
  have h1 : (s2Prob {y : X | H n * chord z y ≤ R}).toReal =
      ∫ y, ({y : X | H n * chord z y ≤ R}).indicator (fun _ => (1 : ℝ)) y ∂s2Prob := by
    rw [show ({y : X | H n * chord z y ≤ R}).indicator (fun _ => (1 : ℝ)) =
        {y : X | H n * chord z y ≤ R}.indicator 1 from rfl, integral_indicator_one hm, Measure.real]
  rw [h1, integral_congr_ae hI]
  rw [integral_s2Prob_dot hz (f := (Set.Ici (1 - R ^ 2 / (2 * H n ^ 2))).indicator (fun _ => (1 : ℝ)))
    (measurable_const.indicator measurableSet_Ici)
    ⟨1, fun t _ => by by_cases h : 1 - R ^ 2 / (2 * H n ^ 2) ≤ t <;> simp [h]⟩]
  have hlo : -1 ≤ 1 - R ^ 2 / (2 * H n ^ 2) := by
    have : R ^ 2 / (2 * H n ^ 2) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hhi : 1 - R ^ 2 / (2 * H n ^ 2) ≤ 1 := by linarith [show 0 ≤ R ^ 2 / (2 * H n ^ 2) by positivity]
  have hvol : ∫ t in Ioo (-1 : ℝ) 1, (Set.Ici (1 - R ^ 2 / (2 * H n ^ 2))).indicator (fun _ => (1 : ℝ)) t =
      R ^ 2 / (2 * H n ^ 2) := by
    rw [setIntegral_indicator measurableSet_Ici, setIntegral_const, Measure.real]
    have hIeq : Ioo (-1 : ℝ) 1 ∩ Ici (1 - R ^ 2 / (2 * H n ^ 2)) =ᵐ[volume]
        Ico (1 - R ^ 2 / (2 * H n ^ 2)) 1 := by
      refine Filter.eventuallyEqSet_iff.mpr ?_
      refine measure_mono_null (t := {-1}) (fun t ht => ?_) Real.volume_singleton
      simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico, mem_singleton_iff] at ht ⊢
      by_contra hne
      apply ht
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_le_of_ne (by linarith) (Ne.symm hne), h2⟩, h1⟩
    have hIeq' : volume (Ioo (-1 : ℝ) 1 ∩ Ici (1 - R ^ 2 / (2 * H n ^ 2))) =
        volume (Ico (1 - R ^ 2 / (2 * H n ^ 2)) 1) := measure_congr hIeq
    rw [hIeq', Real.volume_Ico, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - (1 - R ^ 2 / (2 * H n ^ 2))),
      smul_eq_mul, mul_one]; ring
  rw [hvol]; field_simp [hHp.ne']; ring

/-- Exact Lambert equal-area projection `cyl(t, θ) ↦ H √(2(1-t)) (cos θ, sin θ)` around the north pole. -/
def lambertCyl (H0 : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (H0 * Real.sqrt (2 * (1 - p.1)) * Real.cos p.2, H0 * Real.sqrt (2 * (1 - p.1)) * Real.sin p.2)

/-- Exact planar distance identity for the Lambert equal-area projection centered at `e3`. -/
lemma lambert_dist_sq_exact {H0 : ℝ} (hH0 : 0 < H0) {x y : X}
    (hx : sphere x) (hy : sphere y) (hpx : -1 < x 2) (hpy : -1 < y 2) :
    let s1 := Real.sqrt ((1 + x 2) / 2)
    let s2 := Real.sqrt ((1 + y 2) / 2)
    let u1 : ℝ × ℝ := (H0 * (x 0 / s1), H0 * (x 1 / s1))
    let u2 : ℝ × ℝ := (H0 * (y 0 / s2), H0 * (y 1 / s2))
    (u1.1 - u2.1) ^ 2 + (u1.2 - u2.2) ^ 2 =
      (H0 * chord x y) ^ 2 / (s1 * s2) -
        4 * H0 ^ 2 * (s1 - s2) ^ 2 * (1 + s1 * s2) / (s1 * s2) := by
  intro s1 s2 u1 u2
  have hs1p : 0 < s1 := Real.sqrt_pos.mpr (by linarith)
  have hs2p : 0 < s2 := Real.sqrt_pos.mpr (by linarith)
  have hs1_2 : s1 ^ 2 = (1 + x 2) / 2 := Real.sq_sqrt (by linarith)
  have hs2_2 : s2 ^ 2 = (1 + y 2) / 2 := Real.sq_sqrt (by linarith)
  have hx_xy : x 0 ^ 2 + x 1 ^ 2 = 4 * s1 ^ 2 * (1 - s1 ^ 2) := by
    have hs : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := by simpa [sphere, dot, Fin.sum_univ_three] using hx
    nlinarith [hs1_2]
  have hy_xy : y 0 ^ 2 + y 1 ^ 2 = 4 * s2 ^ 2 * (1 - s2 ^ 2) := by
    have hs : y 0 * y 0 + y 1 * y 1 + y 2 * y 2 = 1 := by simpa [sphere, dot, Fin.sum_univ_three] using hy
    nlinarith [hs2_2]
  have hch : chord x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
    rw [chord_sq]; simp [dotProduct, Fin.sum_univ_three, sq]
  have hxz : x 2 = 2 * s1 ^ 2 - 1 := by linarith
  have hyz : y 2 = 2 * s2 ^ 2 - 1 := by linarith
  dsimp only [u1, u2]
  rw [mul_pow, hch, hxz, hyz]
  field_simp [hs1p.ne', hs2p.ne']
  nlinarith [hx_xy, hy_xy]

/-- Planar disk-overlap area `volume (B(0, R) ∩ B((r, 0), R)) = ovH r` for `R = Rcap`. -/
lemma planar_disk_overlap_area {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 2 * Rcap) :
    (volume {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ Rcap ^ 2 ∧ (p.1 - r) ^ 2 + p.2 ^ 2 ≤ Rcap ^ 2}).toReal =
      ovH r := by
  let S : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ Rcap ^ 2 ∧ (p.1 - r) ^ 2 + p.2 ^ 2 ≤ Rcap ^ 2}
  have hSm : MeasurableSet S :=
    (measurableSet_le (measurable_fst.pow_const 2 |>.add (measurable_snd.pow_const 2)) measurable_const).inter
      (measurableSet_le ((measurable_fst.sub measurable_const).pow_const 2 |>.add (measurable_snd.pow_const 2)) measurable_const)
  have hfin : volume S ≠ ⊤ := by
    have hsub : S ⊆ Icc (-Rcap) Rcap ×ˢ Icc (-Rcap) Rcap := fun p hp =>
      ⟨abs_le.mp (abs_le_of_sq_le_sq (by linarith [hp.1, sq_nonneg p.2]) Rcap_pos.le),
       abs_le.mp (abs_le_of_sq_le_sq (by linarith [hp.1, sq_nonneg p.1]) Rcap_pos.le)⟩
    exact ne_top_of_le_ne_top (by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (measure_mono hsub)
  have h1 : (volume S).toReal = ∫ p : ℝ × ℝ, S.indicator (fun _ => (1 : ℝ)) p := by
    rw [show S.indicator (fun _ => (1 : ℝ)) = S.indicator 1 from rfl, integral_indicator_one hSm, Measure.real]
  rw [h1, Measure.volume_eq_prod,
    MeasureTheory.integral_prod _ ((integrable_indicator_iff hSm).mpr
      (integrableOn_const (by rw [← Measure.volume_eq_prod]; exact hfin)))]
  have hslice : ∀ x : ℝ, (∫ y : ℝ, S.indicator (fun _ => (1 : ℝ)) (x, y)) =
      if x ∈ Icc (r - Rcap) Rcap then 2 * Real.sqrt (Rcap ^ 2 - (max x (r - x)) ^ 2) else 0 := by
    intro x
    split_ifs with hx
    · set m : ℝ := max x (r - x)
      have hm_le : m ≤ Rcap := max_le hx.2 (by linarith [hx.1])
      have hm_nn : 0 ≤ m := by
        by_contra h; push Not at h
        have h1 : x < 0 := lt_of_le_of_lt (le_max_left _ _) h
        have h2 : r - x < 0 := lt_of_le_of_lt (le_max_right _ _) h
        linarith
      have hset : (fun y : ℝ => S.indicator (fun _ => (1 : ℝ)) (x, y)) =
          (Icc (-Real.sqrt (Rcap ^ 2 - m ^ 2)) (Real.sqrt (Rcap ^ 2 - m ^ 2))).indicator (fun _ => (1 : ℝ)) := by
        ext y
        have hiff : (x ^ 2 + y ^ 2 ≤ Rcap ^ 2 ∧ (x - r) ^ 2 + y ^ 2 ≤ Rcap ^ 2) ↔
            |y| ≤ Real.sqrt (Rcap ^ 2 - m ^ 2) := by
          have hm2 : m ^ 2 = max (x ^ 2) ((x - r) ^ 2) := by
            by_cases hxr : r / 2 ≤ x
            · have hm' : m = x := max_eq_left (by linarith)
              rw [hm', max_eq_left (by nlinarith)]
            · have hm' : m = r - x := max_eq_right (by linarith)
              rw [hm', max_eq_right (by nlinarith)]; ring
          rw [show (x ^ 2 + y ^ 2 ≤ Rcap ^ 2 ∧ (x - r) ^ 2 + y ^ 2 ≤ Rcap ^ 2) ↔
              y ^ 2 ≤ Rcap ^ 2 - max (x ^ 2) ((x - r) ^ 2) by
            constructor
            · rintro ⟨a, c⟩
              rw [le_sub_comm]; exact max_le (by linarith) (by linarith)
            · intro h; exact ⟨by linarith [le_max_left (x ^ 2) ((x - r) ^ 2)],
                by linarith [le_max_right (x ^ 2) ((x - r) ^ 2)]⟩]
          rw [← hm2, ← sq_abs y]
          constructor
          · intro h; exact Real.le_sqrt_of_sq_le h
          · intro h; exact (Real.le_sqrt (abs_nonneg y) (by nlinarith)).mp h
        simp only [S, indicator, mem_ofPred_eq, mem_Icc, ← abs_le, hiff]
      rw [hset, show (Icc (-Real.sqrt (Rcap ^ 2 - m ^ 2)) (Real.sqrt (Rcap ^ 2 - m ^ 2))).indicator (fun _ => (1 : ℝ)) =
          (Icc (-Real.sqrt (Rcap ^ 2 - m ^ 2)) (Real.sqrt (Rcap ^ 2 - m ^ 2))).indicator 1 from rfl,
        integral_indicator_one measurableSet_Icc, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg (Rcap ^ 2 - m ^ 2)])]
      ring
    · have h0 : ∀ y : ℝ, S.indicator (fun _ => (1 : ℝ)) (x, y) = 0 := by
        intro y; simp only [S, indicator, mem_ofPred_eq, ite_eq_right_iff, one_ne_zero, imp_false]
        rintro ⟨a, c⟩; apply hx; exact ⟨by nlinarith [sq_nonneg y, Rcap_pos], by nlinarith [sq_nonneg y, Rcap_pos]⟩
      simp [h0]
  simp_rw [hslice]
  have hrw_int : (∫ x : ℝ, if x ∈ Icc (r - Rcap) Rcap then 2 * Real.sqrt (Rcap ^ 2 - (max x (r - x)) ^ 2) else 0) =
      ∫ x in Icc (r - Rcap) Rcap, 2 * Real.sqrt (Rcap ^ 2 - (max x (r - x)) ^ 2) := by
    rw [← integral_indicator measurableSet_Icc]; congr 1; ext x; simp [indicator]
  rw [hrw_int, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by linarith : r - Rcap ≤ Rcap)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((by fun_prop : Continuous _).intervalIntegrable (r - Rcap) (r / 2))
    ((by fun_prop : Continuous _).intervalIntegrable (r / 2) Rcap)]
  have hright : ∫ x in (r / 2)..Rcap, 2 * Real.sqrt (Rcap ^ 2 - (max x (r - x)) ^ 2) =
      ∫ x in (r / 2)..Rcap, 2 * Real.sqrt (Rcap ^ 2 - x ^ 2) :=
    intervalIntegral.integral_congr fun x hx => by
      have : r / 2 ≤ x := by rw [Set.uIcc_of_le (by linarith)] at hx; exact hx.1
      rw [max_eq_left (by linarith)]
  have hleft : ∫ x in (r - Rcap)..(r / 2), 2 * Real.sqrt (Rcap ^ 2 - (max x (r - x)) ^ 2) =
      ∫ x in (r / 2)..Rcap, 2 * Real.sqrt (Rcap ^ 2 - x ^ 2) := by
    have h1' : ∫ x in (r - Rcap)..(r / 2), 2 * Real.sqrt (Rcap ^ 2 - (max x (r - x)) ^ 2) =
        ∫ x in (r - Rcap)..(r / 2), 2 * Real.sqrt (Rcap ^ 2 - (r - x) ^ 2) :=
      intervalIntegral.integral_congr fun x hx => by
        have : x ≤ r / 2 := by rw [Set.uIcc_of_le (by linarith)] at hx; exact hx.2
        rw [max_eq_right (by linarith)]
    rw [h1']
    have := intervalIntegral.integral_comp_sub_left (fun u => 2 * Real.sqrt (Rcap ^ 2 - u ^ 2)) r
      (a := r - Rcap) (b := r / 2)
    simpa [show r - (r - Rcap) = Rcap by ring, show r - r / 2 = r / 2 by ring] using this
  rw [hleft, hright, ← two_mul, ovH_eq_interval hr0, min_eq_left hr1]
  have hsub : ∫ u in r..(2 * Rcap), Real.sqrt (4 / 3 - u ^ 2) =
      2 * ∫ x in (r / 2)..Rcap, 2 * Real.sqrt (Rcap ^ 2 - x ^ 2) := by
    have hmul := intervalIntegral.integral_comp_mul_left (fun u => Real.sqrt (4 / 3 - u ^ 2))
      (by norm_num : (2 : ℝ) ≠ 0) (a := r / 2) (b := Rcap)
    simp only [smul_eq_mul, show (2 : ℝ) * (r / 2) = r by ring] at hmul
    have hpt : ∫ x in (r / 2)..Rcap, Real.sqrt (4 / 3 - (2 * x) ^ 2) =
        ∫ x in (r / 2)..Rcap, 2 * Real.sqrt (Rcap ^ 2 - x ^ 2) :=
      intervalIntegral.integral_congr fun x _ => by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
        congr 1; linarith [Rcap_sq]
    linarith [hmul, hpt]
  linarith

/-- Measure of a planar annulus `B(c, R + ε) \ B(c, R)` is `π * (2 R ε + ε^2)`. -/
lemma planar_disk_area {c : ℝ × ℝ} {R : ℝ} (hR : 0 ≤ R) :
    (volume {p : ℝ × ℝ | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ R ^ 2}).toReal = Real.pi * R ^ 2 := by
  let D : Set (ℝ × ℝ) := {p | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ R ^ 2}
  let D0 : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2}
  have htr : volume D = volume D0 := by
    have hpre : (fun p : ℝ × ℝ => (p.1 - c.1, p.2 - c.2)) ⁻¹' D0 = D := rfl
    rw [← hpre]
    have hmp : MeasurePreserving (fun p : ℝ × ℝ => p - c) volume volume :=
      MeasureTheory.measurePreserving_sub_right volume c
    exact hmp.measure_preimage (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet
  rw [htr]
  have hD0m : MeasurableSet D0 := measurableSet_le (by fun_prop) measurable_const
  have hfin : volume D0 ≠ ⊤ := ne_top_of_le_ne_top (by
    have hbox : volume (Icc (-R) R ×ˢ Icc (-R) R) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    exact hbox) (measure_mono (s := D0) (t := Icc (-R) R ×ˢ Icc (-R) R) fun p hp => by
      change p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 at hp
      exact ⟨abs_le.mp (abs_le_of_sq_le_sq (by linarith [hp, sq_nonneg p.2]) hR),
        abs_le.mp (abs_le_of_sq_le_sq (by linarith [hp, sq_nonneg p.1]) hR)⟩)
  rw [show (volume D0).toReal = ∫ p : ℝ × ℝ, D0.indicator (fun _ => (1 : ℝ)) p by
    rw [show D0.indicator (fun _ => (1 : ℝ)) = D0.indicator 1 from rfl, integral_indicator_one hD0m, Measure.real],
    Measure.volume_eq_prod,
    MeasureTheory.integral_prod _ ((integrable_indicator_iff hD0m).mpr
      (integrableOn_const (by rw [← Measure.volume_eq_prod]; exact hfin)))]
  have hsl : ∀ x : ℝ, (∫ y : ℝ, D0.indicator (fun _ => (1 : ℝ)) (x, y)) =
      (Icc (-R) R).indicator (fun x => 2 * Real.sqrt (R ^ 2 - x ^ 2)) x := by
    intro x
    by_cases hx : x ∈ Icc (-R) R
    · rw [indicator_of_mem hx]
      have hset : (fun y : ℝ => D0.indicator (fun _ => (1 : ℝ)) (x, y)) =
          (Icc (-Real.sqrt (R ^ 2 - x ^ 2)) (Real.sqrt (R ^ 2 - x ^ 2))).indicator (fun _ => (1 : ℝ)) := by
        ext y
        have hiff : x ^ 2 + y ^ 2 ≤ R ^ 2 ↔ |y| ≤ Real.sqrt (R ^ 2 - x ^ 2) := by
          rw [show x ^ 2 + y ^ 2 ≤ R ^ 2 ↔ y ^ 2 ≤ R ^ 2 - x ^ 2 by constructor <;> intro h <;> linarith,
            ← sq_abs y]
          exact ⟨Real.le_sqrt_of_sq_le, (Real.le_sqrt (abs_nonneg y) (by nlinarith [hx.1, hx.2])).mp⟩
        simp [D0, indicator, ← abs_le, hiff]
      rw [hset, show (Icc (-Real.sqrt (R ^ 2 - x ^ 2)) (Real.sqrt (R ^ 2 - x ^ 2))).indicator (fun _ => (1 : ℝ)) =
          (Icc (-Real.sqrt (R ^ 2 - x ^ 2)) (Real.sqrt (R ^ 2 - x ^ 2))).indicator 1 from rfl,
        integral_indicator_one measurableSet_Icc, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg (R ^ 2 - x ^ 2)])]; ring
    · rw [indicator_of_notMem hx]
      have : ∀ y : ℝ, D0.indicator (fun _ => (1 : ℝ)) (x, y) = 0 := fun y => by
        simp only [D0, indicator, mem_ofPred_eq, ite_eq_right_iff, one_ne_zero, imp_false]
        intro h; apply hx; exact abs_le.mp (by nlinarith [sq_nonneg y, sq_abs x])
      simp [this]
  simp_rw [hsl]
  rw [integral_indicator measurableSet_Icc, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  -- Compute 2 ∫_{-R}^R √(R² - x²) dx = π R² via exact antiderivative!
  by_cases hR0 : R = 0
  · subst hR0; simp
  have hRp : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
  let F : ℝ → ℝ := fun x => x * Real.sqrt (R ^ 2 - x ^ 2) + R ^ 2 * Real.arcsin (x / R)
  have hF_c : ContinuousOn F (Icc (-R) R) := by dsimp only [F]; fun_prop
  have hF_d : ∀ x ∈ Ioo (-R) R, HasDerivAt F (2 * Real.sqrt (R ^ 2 - x ^ 2)) x := by
    intro x hx
    have hpos : 0 < R ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hs := Real.sqrt_pos.mpr hpos
    have h1 : x / R ≠ -1 := fun h => by rw [div_eq_iff hRp.ne'] at h; linarith [hx.1]
    have h2 : x / R ≠ 1 := fun h => by rw [div_eq_iff hRp.ne'] at h; linarith [hx.2]
    have hd1 : HasDerivAt (fun x : ℝ => x * Real.sqrt (R ^ 2 - x ^ 2))
        (Real.sqrt (R ^ 2 - x ^ 2) - x ^ 2 / Real.sqrt (R ^ 2 - x ^ 2)) x := by
      have hsub : HasDerivAt (fun u : ℝ => R ^ 2 - u ^ 2) (-2 * x) x :=
        ((hasDerivAt_const x (R ^ 2)).sub ((hasDerivAt_id x).pow 2)).congr_deriv (by simp only [id_eq]; ring)
      have hsq : HasDerivAt (fun u : ℝ => Real.sqrt (R ^ 2 - u ^ 2)) (-x / Real.sqrt (R ^ 2 - x ^ 2)) x :=
        ((Real.hasDerivAt_sqrt hpos.ne').comp x hsub).congr_deriv (by field_simp [hs.ne'])
      exact ((hasDerivAt_id x).mul hsq).congr_deriv (by simp only [id_eq]; ring)
    have hd2 : HasDerivAt (fun x : ℝ => R ^ 2 * Real.arcsin (x / R))
        (R ^ 2 * ((1 / Real.sqrt (1 - (x / R) ^ 2)) * (1 / R))) x :=
      ((Real.hasDerivAt_arcsin h1 h2).comp x ((hasDerivAt_id x).div_const R)).const_mul (R ^ 2)
    refine (hd1.add hd2).congr_deriv ?_
    have h1m_pos : 0 < 1 - (x / R) ^ 2 := by
      rw [div_pow, sub_pos, div_lt_one (sq_pos_of_pos hRp)]; nlinarith
    have hs' : 0 < Real.sqrt (1 - (x / R) ^ 2) := Real.sqrt_pos.mpr h1m_pos
    have hsq_r : R * Real.sqrt (1 - (x / R) ^ 2) = Real.sqrt (R ^ 2 - x ^ 2) := by
      rw [← Real.sqrt_sq hRp.le, ← Real.sqrt_mul (sq_nonneg R)]; congr 1; field_simp [hRp.ne']
      rw [Real.sq_sqrt (sq_nonneg R)]
    have hs2 : Real.sqrt (R ^ 2 - x ^ 2) ^ 2 = R ^ 2 - x ^ 2 := Real.sq_sqrt hpos.le
    calc Real.sqrt (R ^ 2 - x ^ 2) - x ^ 2 / Real.sqrt (R ^ 2 - x ^ 2) +
            R ^ 2 * (1 / Real.sqrt (1 - (x / R) ^ 2) * (1 / R))
        = Real.sqrt (R ^ 2 - x ^ 2) - x ^ 2 / Real.sqrt (R ^ 2 - x ^ 2) +
            R ^ 2 / (R * Real.sqrt (1 - (x / R) ^ 2)) := by field_simp [hRp.ne', hs'.ne']
      _ = Real.sqrt (R ^ 2 - x ^ 2) - x ^ 2 / Real.sqrt (R ^ 2 - x ^ 2) +
            R ^ 2 / Real.sqrt (R ^ 2 - x ^ 2) := by rw [hsq_r]
      _ = (Real.sqrt (R ^ 2 - x ^ 2) ^ 2 + (R ^ 2 - x ^ 2)) / Real.sqrt (R ^ 2 - x ^ 2) := by
            field_simp [hs.ne']; ring
      _ = 2 * Real.sqrt (R ^ 2 - x ^ 2) := by
            rw [hs2, show R ^ 2 - x ^ 2 + (R ^ 2 - x ^ 2) = 2 * (R ^ 2 - x ^ 2) by ring, mul_div_assoc]
            congr 1
            calc (R ^ 2 - x ^ 2) / Real.sqrt (R ^ 2 - x ^ 2)
                = Real.sqrt (R ^ 2 - x ^ 2) * Real.sqrt (R ^ 2 - x ^ 2) / Real.sqrt (R ^ 2 - x ^ 2) := by
                  rw [Real.mul_self_sqrt hpos.le]
              _ = Real.sqrt (R ^ 2 - x ^ 2) := mul_div_cancel_right₀ _ hs.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hF_c hF_d
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp [F, div_self hRp.ne', show -R / R = -1 by field_simp [hRp.ne'], Real.arcsin_one]
  ring

/-- Spherical cap overlap upper bound via Lambert equal-area projection. -/
private lemma lambert_cap_dist_le {H0 r t₀ s₀ t θ : ℝ}
    (hH2 : 2 ≤ H0) (hr_lt : r < 2 * Rcap) (habs_lt : |t₀| < 1)
    (hr_def : r = H0 * Real.sqrt (2 * (1 - t₀))) (hs₀_def : s₀ = Real.sqrt (1 - t₀ ^ 2))
    (ht : t ∈ Ioo (-1 : ℝ) 1)
    (h1 : H0 * chord e3 (cyl (t, θ)) ≤ Rcap)
    (h2 : H0 * chord (![s₀, 0, t₀] : X) (cyl (t, θ)) ≤ Rcap) :
    (lambertCyl H0 (t, θ)).1 ^ 2 + (lambertCyl H0 (t, θ)).2 ^ 2 ≤ Rcap ^ 2 ∧
      ((lambertCyl H0 (t, θ)).1 - r) ^ 2 + (lambertCyl H0 (t, θ)).2 ^ 2 ≤ (Rcap + 1 / H0 ^ 2) ^ 2 := by
  have hHp : 0 < H0 := by linarith
  have hε_pos : 0 < 1 / H0 ^ 2 := by positivity
  have hρ2 : (lambertCyl H0 (t, θ)).1 ^ 2 + (lambertCyl H0 (t, θ)).2 ^ 2 = H0 ^ 2 * (2 * (1 - t)) := by
    dsimp only [lambertCyl]
    have hcs := Real.cos_sq_add_sin_sq θ
    have hs := Real.sq_sqrt (by linarith [ht.2] : 0 ≤ 2 * (1 - t))
    linear_combination (H0 * Real.sqrt (2 * (1 - t))) ^ 2 * hcs + H0 ^ 2 * hs
  have hch1 : chord e3 (cyl (t, θ)) ^ 2 = 2 * (1 - t) := by
    rw [chord_sq_sphere sphere_e3 (cyl_sphere (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))]
    simp only [dot, e3, cyl, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  let c0 : X := ![s₀, 0, t₀]
  have hc0_sph : sphere c0 := by
    have hsq : s₀ ^ 2 = 1 - t₀ ^ 2 := by rw [hs₀_def]; exact Real.sq_sqrt (by have := abs_lt.mp habs_lt; nlinarith)
    unfold sphere c0; simp [dot, Fin.sum_univ_three]; linarith
  refine ⟨?_, ?_⟩
  · have hsq : (H0 * chord e3 (cyl (t, θ))) ^ 2 ≤ Rcap ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hHp.le (chord_nonneg _ _)) h1 2
    rw [hρ2, ← hch1, ← mul_pow]; exact hsq
  · have ht_lo : 1 - 1 / (6 * H0 ^ 2) ≤ t := by
      have hsq1 : (H0 * chord e3 (cyl (t, θ))) ^ 2 ≤ Rcap ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hHp.le (chord_nonneg _ _)) h1 2
      have hsq : H0 ^ 2 * (2 * (1 - t)) ≤ 1 / 3 := by rw [mul_pow, hch1] at hsq1; linarith [Rcap_sq]
      have hdiv : 1 - t ≤ 1 / (6 * H0 ^ 2) := (le_div_iff₀ (by positivity : 0 < 6 * H0 ^ 2)).mpr (by linarith)
      linarith
    have hr_nn : 0 ≤ r := by rw [hr_def]; positivity
    have ht0_lo : 1 - 2 / (3 * H0 ^ 2) ≤ t₀ := by
      have hsq0 : r ^ 2 ≤ (2 * Rcap) ^ 2 := pow_le_pow_left₀ hr_nn hr_lt.le 2
      have hsq : H0 ^ 2 * (2 * (1 - t₀)) ≤ 4 / 3 := by
        rw [hr_def, mul_pow, Real.sq_sqrt (by have := abs_lt.mp habs_lt; linarith)] at hsq0
        linarith [two_Rcap_sq]
      have hdiv : 1 - t₀ ≤ 2 / (3 * H0 ^ 2) := (le_div_iff₀ (by positivity : 0 < 3 * H0 ^ 2)).mpr (by linarith)
      linarith
    have hs1_def : Real.sqrt ((1 + (cyl (t, θ)) 2) / 2) = Real.sqrt ((1 + t) / 2) := rfl
    have hs2_def : Real.sqrt ((1 + c0 2) / 2) = Real.sqrt ((1 + t₀) / 2) := rfl
    set s1 := Real.sqrt ((1 + t) / 2)
    set s2 := Real.sqrt ((1 + t₀) / 2)
    have hss1 : s1 ^ 2 = (1 + t) / 2 := Real.sq_sqrt (by linarith [ht.1])
    have hss2 : s2 ^ 2 = (1 + t₀) / 2 := Real.sq_sqrt (by have := abs_lt.mp habs_lt; linarith)
    have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr (by linarith [ht.1])
    have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by have := abs_lt.mp habs_lt; linarith)
    have hu1 : (H0 * ((cyl (t, θ)) 0 / s1), H0 * ((cyl (t, θ)) 1 / s1)) = lambertCyl H0 (t, θ) := by
      have hrel : Real.sqrt (1 - t ^ 2) / s1 = Real.sqrt (2 * (1 - t)) := by
        rw [div_eq_iff hs1_pos.ne', ← Real.sqrt_mul (by linarith [ht.2])]; congr 1; ring
      apply Prod.ext
      · dsimp only [lambertCyl, cyl]; simp only [Matrix.cons_val_zero]
        rw [show Real.sqrt (1 - t ^ 2) * Real.cos θ / s1 = (Real.sqrt (1 - t ^ 2) / s1) * Real.cos θ by ring, hrel]; ring
      · dsimp only [lambertCyl, cyl]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [show Real.sqrt (1 - t ^ 2) * Real.sin θ / s1 = (Real.sqrt (1 - t ^ 2) / s1) * Real.sin θ by ring, hrel]; ring
    have hu2 : (H0 * (c0 0 / s2), H0 * (c0 1 / s2)) = (r, 0) := by
      have hrel : s₀ / s2 = Real.sqrt (2 * (1 - t₀)) := by
        rw [div_eq_iff hs2_pos.ne', hs₀_def, ← Real.sqrt_mul (by have := abs_lt.mp habs_lt; linarith)]; congr 1; ring
      apply Prod.ext
      · dsimp only [c0]; simp only [Matrix.cons_val_zero]; rw [hrel, hr_def]
      · dsimp only [c0]; simp
    have hex := lambert_dist_sq_exact hHp (x := cyl (t, θ)) (y := c0)
      (cyl_sphere (p := (t, θ)) (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))
      hc0_sph ht.1 (abs_lt.mp habs_lt).1
    dsimp only at hex
    have hu1_0 : H0 * (cyl (t, θ) 0 / s1) = (lambertCyl H0 (t, θ)).1 := congrArg Prod.fst hu1
    have hu1_1 : H0 * (cyl (t, θ) 1 / s1) = (lambertCyl H0 (t, θ)).2 := congrArg Prod.snd hu1
    have hu2_0 : H0 * (c0 0 / s2) = r := congrArg Prod.fst hu2
    have hu2_1 : H0 * (c0 1 / s2) = 0 := congrArg Prod.snd hu2
    rw [hs1_def, hs2_def, hu1_0, hu1_1, hu2_0, hu2_1] at hex
    have hdrop : (lambertCyl H0 (t, θ)).1 ^ 2 - 2 * (lambertCyl H0 (t, θ)).1 * r + r ^ 2 +
        (lambertCyl H0 (t, θ)).2 ^ 2 ≤ (H0 * chord (cyl (t, θ)) c0) ^ 2 / (s1 * s2) := by
      have hnn : 0 ≤ 4 * H0 ^ 2 * (s1 - s2) ^ 2 * (1 + s1 * s2) / (s1 * s2) := by positivity
      linarith
    have hH2ge4 : 4 ≤ H0 ^ 2 := by nlinarith
    have h3H_le12 : 1 / (3 * H0 ^ 2) ≤ 1 / 12 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
    have hp_pos : 0 < 1 - 1 / (3 * H0 ^ 2) := by linarith
    have hprod_ge : 1 - 1 / (3 * H0 ^ 2) ≤ s1 * s2 := by
      have h12_le3 : 1 / (12 * H0 ^ 2) ≤ 1 / (3 * H0 ^ 2) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
      have h1s : 1 - 1 / (3 * H0 ^ 2) ≤ s1 ^ 2 := by
        rw [hss1]
        have heq1 : (1 + (1 - 1 / (6 * H0 ^ 2))) / 2 = 1 - 1 / (12 * H0 ^ 2) := by ring
        linarith
      have h2s : 1 - 1 / (3 * H0 ^ 2) ≤ s2 ^ 2 := by
        rw [hss2]
        have heq2 : (1 + (1 - 2 / (3 * H0 ^ 2))) / 2 = 1 - 1 / (3 * H0 ^ 2) := by ring
        linarith
      have hsq_ge : (1 - 1 / (3 * H0 ^ 2)) ^ 2 ≤ (s1 * s2) ^ 2 := by
        rw [mul_pow, sq]; exact mul_le_mul h1s h2s hp_pos.le (sq_nonneg s1)
      exact le_of_sq_le_sq hsq_ge (mul_pos hs1_pos hs2_pos).le
    have hr2_le : (H0 * chord (cyl (t, θ)) c0) ^ 2 ≤ Rcap ^ 2 := by
      rw [chord_symm]; exact pow_le_pow_left₀ (mul_nonneg hHp.le (chord_nonneg _ _)) h2 2
    have hfinal_bd : Rcap ^ 2 / (s1 * s2) ≤ (Rcap + 1 / H0 ^ 2) ^ 2 := by
      calc Rcap ^ 2 / (s1 * s2) ≤ Rcap ^ 2 / (1 - 1 / (3 * H0 ^ 2)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hp_pos hprod_ge
        _ ≤ (Rcap + 1 / H0 ^ 2) ^ 2 := by
            rw [div_le_iff₀ hp_pos, Rcap_sq]
            have hRp_ge : 1 / 2 ≤ Rcap := le_of_sq_le_sq (by rw [Rcap_sq]; norm_num) Rcap_pos.le
            have hRε : 1 / H0 ^ 2 ≤ 2 * Rcap * (1 / H0 ^ 2) :=
              le_mul_of_one_le_left (by positivity) (by linarith only [hRp_ge])
            have h1 : 1 / 3 + 1 / H0 ^ 2 ≤ Rcap ^ 2 + 2 * Rcap * (1 / H0 ^ 2) + (1 / H0 ^ 2) ^ 2 := by
              linarith only [hRε, Rcap_sq, sq_nonneg (1 / H0 ^ 2)]
            have h2 := mul_le_mul_of_nonneg_right h1 hp_pos.le
            have h4 : 1 / 3 ≤ (1 / 3 + 1 / H0 ^ 2) * (1 - 1 / (3 * H0 ^ 2)) := by
              have h' : (1 / 3 + 1 / H0 ^ 2) * (1 - 1 / (3 * H0 ^ 2)) =
                  1 / 3 + (8 / 9 - 1 / (3 * H0 ^ 2)) * (1 / H0 ^ 2) := by ring
              have hpos_f : 0 ≤ 8 / 9 - 1 / (3 * H0 ^ 2) := by linarith only [h3H_le12]
              rw [h']; exact le_add_of_nonneg_right (mul_nonneg hpos_f (by positivity))
            rw [show (Rcap + 1 / H0 ^ 2) ^ 2 = Rcap ^ 2 + 2 * Rcap * (1 / H0 ^ 2) + (1 / H0 ^ 2) ^ 2 by ring]
            linarith only [h2, h4]
    calc ((lambertCyl H0 (t, θ)).1 - r) ^ 2 + (lambertCyl H0 (t, θ)).2 ^ 2
        = (lambertCyl H0 (t, θ)).1 ^ 2 - 2 * (lambertCyl H0 (t, θ)).1 * r + r ^ 2 +
            (lambertCyl H0 (t, θ)).2 ^ 2 := by ring
      _ ≤ (H0 * chord (cyl (t, θ)) c0) ^ 2 / (s1 * s2) := hdrop
      _ ≤ Rcap ^ 2 / (s1 * s2) := div_le_div_of_nonneg_right hr2_le (by positivity)
      _ ≤ (Rcap + 1 / H0 ^ 2) ^ 2 := hfinal_bd

private lemma lambert_cap_area_eq {H0 : ℝ} (hH0 : 0 < H0) {capCyl : Set (ℝ × ℝ)}
    (hsub : capCyl ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi)
    (hL_meas : MeasurableSet capCyl)
    (hL_inj : InjOn (lambertCyl H0) (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi)) :
    H0 ^ 2 * (volume capCyl).toReal = (volume (lambertCyl H0 '' capCyl)).toReal := by
  let L : ℝ × ℝ → ℝ × ℝ := lambertCyl H0
  let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.funUnique (Fin 1) ℝ))
  have hmp2 : MeasurePreserving e2 volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
      ((MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ))
  let LF : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun q => e2.symm (L (e2 q))
  let S : Set (Fin 2 → ℝ) := e2 ⁻¹' capCyl
  have hSm : MeasurableSet S := e2.measurable hL_meas
  have hLF_inj : InjOn LF S := fun q1 h1 q2 h2 heq =>
    e2.injective (hL_inj (hsub h1) (hsub h2) (e2.symm.injective heq))
  let JM : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun q =>
    ![![-H0 / Real.sqrt (2 * (1 - q 0)) * Real.cos (q 1),
        -H0 * Real.sqrt (2 * (1 - q 0)) * Real.sin (q 1)],
      ![-H0 / Real.sqrt (2 * (1 - q 0)) * Real.sin (q 1),
         H0 * Real.sqrt (2 * (1 - q 0)) * Real.cos (q 1)]]
  have hLF_fderiv : ∀ q ∈ S, HasFDerivAt LF (Matrix.toLin' (JM q)).toContinuousLinearMap q := by
    intro q hq
    have ht_lt : q 0 < 1 := (hsub hq).1.2
    have hpos : 0 < 2 * (1 - q 0) := by linarith
    have hs_pos : 0 < Real.sqrt (2 * (1 - q 0)) := Real.sqrt_pos.mpr hpos
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
    have hρ : HasFDerivAt (fun x : Fin 2 → ℝ => H0 * Real.sqrt (2 * (1 - x 0)))
        ((-H0 / Real.sqrt (2 * (1 - q 0))) • p0) q := by
      have hsub' : HasFDerivAt (fun x : Fin 2 → ℝ => 2 * (1 - x 0)) ((-2 : ℝ) • p0) q :=
        (((hasFDerivAt_const (1 : ℝ) q).sub (p0.hasFDerivAt (x := q))).const_mul 2).congr_fderiv
          (by ext v; simp [p0])
      exact (((Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt q hsub').const_mul H0).congr_fderiv
        (by ext v; simp [p0]; field_simp [hs_pos.ne'])
    have hcos : HasFDerivAt (Real.cos ∘ ⇑p1) ((-Real.sin (q 1)) • p1) q :=
      (Real.hasDerivAt_cos (q 1)).comp_hasFDerivAt q (p1.hasFDerivAt (x := q))
    have hsin : HasFDerivAt (Real.sin ∘ ⇑p1) (Real.cos (q 1) • p1) q :=
      (Real.hasDerivAt_sin (q 1)).comp_hasFDerivAt q (p1.hasFDerivAt (x := q))
    have hpi : HasFDerivAt LF
        (ContinuousLinearMap.pi fun i : Fin 2 =>
          (ContinuousLinearMap.proj i).comp (Matrix.toLin' (JM q)).toContinuousLinearMap) q := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · exact (hρ.mul hcos).congr_fderiv (by
          ext v
          change (H0 * Real.sqrt (2 * (1 - q 0))) * (-Real.sin (q 1) * v 1) +
              Real.cos (q 1) * (-H0 / Real.sqrt (2 * (1 - q 0)) * v 0) =
            (Matrix.toLin' (JM q) v) 0
          rw [Matrix.toLin'_apply]
          simp only [JM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring)
      · exact (hρ.mul hsin).congr_fderiv (by
          ext v
          change (H0 * Real.sqrt (2 * (1 - q 0))) * (Real.cos (q 1) * v 1) +
              Real.sin (q 1) * (-H0 / Real.sqrt (2 * (1 - q 0)) * v 0) =
            (Matrix.toLin' (JM q) v) 1
          rw [Matrix.toLin'_apply]
          simp only [JM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring)
    exact hpi.congr_fderiv (by ext v i; simp)
  have hvol_img : volume (L '' capCyl) = volume (LF '' S) := by
    have hpre : e2 ⁻¹' (L '' capCyl) = LF '' S := by
      ext q; simp only [mem_preimage, mem_image, LF, S]
      constructor
      · rintro ⟨p, hp, heq⟩; exact ⟨e2.symm p, by simpa using hp, by simp [heq]⟩
      · rintro ⟨q', hq', heq⟩; exact ⟨e2 q', hq', by rw [← heq]; simp⟩
    have hm_img : MeasurableSet (L '' capCyl) := by
      have h : MeasurableSet (LF '' S) :=
        hSm.image_of_continuousOn_injOn
          (fun q hq => (hLF_fderiv q hq).continuousAt.continuousWithinAt) hLF_inj
      have heq : e2.symm ⁻¹' (LF '' S) = L '' capCyl := by ext p; rw [← hpre]; simp
      exact heq ▸ e2.symm.measurable h
    rw [← hmp2.measure_preimage hm_img.nullMeasurableSet, hpre]
  have hlint := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSm
    (fun q hq => (hLF_fderiv q hq).hasFDerivWithinAt) hLF_inj (fun _ => (1 : ℝ≥0∞))
  simp only [mul_one, lintegral_const, Measure.restrict_apply_univ, one_mul] at hlint
  have hdet_eq : ∀ q ∈ S,
      ENNReal.ofReal |(Matrix.toLin' (JM q)).toContinuousLinearMap.det| = ENNReal.ofReal (H0 ^ 2) := by
    intro q hq
    have ht_lt : q 0 < 1 := (hsub hq).1.2
    set s : ℝ := Real.sqrt (2 * (1 - q 0))
    have hs : s ≠ 0 := (Real.sqrt_pos.mpr (by linarith : 0 < 2 * (1 - q 0))).ne'
    have habs : |(Matrix.toLin' (JM q)).toContinuousLinearMap.det| = H0 ^ 2 := by
      change |LinearMap.det (Matrix.toLin' (JM q))| = H0 ^ 2
      rw [LinearMap.det_toLin', Matrix.det_fin_two]
      simp only [JM, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcs := Real.cos_sq_add_sin_sq (q 1)
      have h1 : -H0 / s * Real.cos (q 1) * (H0 * s * Real.cos (q 1)) -
          -H0 * s * Real.sin (q 1) * (-H0 / s * Real.sin (q 1)) =
          -(H0 ^ 2 * (Real.cos (q 1) ^ 2 + Real.sin (q 1) ^ 2)) := by field_simp [hs]; ring
      change |-H0 / s * Real.cos (q 1) * (H0 * s * Real.cos (q 1)) -
          -H0 * s * Real.sin (q 1) * (-H0 / s * Real.sin (q 1))| = H0 ^ 2
      rw [h1, hcs, mul_one, abs_neg, abs_of_nonneg (sq_nonneg _)]
    rw [habs]
  have hlint2 : volume (LF '' S) = ENNReal.ofReal (H0 ^ 2) * volume S := by
    rw [hlint]
    calc _ = ∫⁻ _ in S, ENNReal.ofReal (H0 ^ 2) := setLIntegral_congr_fun hSm hdet_eq
      _ = ENNReal.ofReal (H0 ^ 2) * volume S := by rw [lintegral_const, Measure.restrict_apply_univ]
  have hS_vol : volume S = volume capCyl := hmp2.measure_preimage hL_meas.nullMeasurableSet
  rw [hvol_img, hlint2, hS_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]

private lemma lambertCyl_injOn {H0 : ℝ} (hHp : 0 < H0) :
    InjOn (lambertCyl H0) (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
  rintro ⟨t1, θ1⟩ h1 ⟨t2, θ2⟩ h2 heq
  have hsq1 : (lambertCyl H0 (t1, θ1)).1 ^ 2 + (lambertCyl H0 (t1, θ1)).2 ^ 2 = H0 ^ 2 * (2 * (1 - t1)) := by
    dsimp only [lambertCyl]
    have hcs := Real.cos_sq_add_sin_sq θ1
    have hs := Real.sq_sqrt (by linarith [h1.1.2] : 0 ≤ 2 * (1 - t1))
    linear_combination (H0 * Real.sqrt (2 * (1 - t1))) ^ 2 * hcs + H0 ^ 2 * hs
  have hsq2 : (lambertCyl H0 (t2, θ2)).1 ^ 2 + (lambertCyl H0 (t2, θ2)).2 ^ 2 = H0 ^ 2 * (2 * (1 - t2)) := by
    dsimp only [lambertCyl]
    have hcs := Real.cos_sq_add_sin_sq θ2
    have hs := Real.sq_sqrt (by linarith [h2.1.2] : 0 ≤ 2 * (1 - t2))
    linear_combination (H0 * Real.sqrt (2 * (1 - t2))) ^ 2 * hcs + H0 ^ 2 * hs
  have ht : t1 = t2 := by
    have : H0 ^ 2 * (2 * (1 - t1)) = H0 ^ 2 * (2 * (1 - t2)) := by rw [← hsq1, heq, hsq2]
    have h2 := mul_left_cancel₀ (pow_pos hHp 2).ne' this
    linarith
  subst ht
  have hρ : 0 < H0 * Real.sqrt (2 * (1 - t1)) := mul_pos hHp (Real.sqrt_pos.mpr (by linarith [h1.1.2]))
  have hc' : Real.cos θ1 = Real.cos θ2 := mul_left_cancel₀ hρ.ne' (congrArg Prod.fst heq)
  have hs' : Real.sin θ1 = Real.sin θ2 := mul_left_cancel₀ hρ.ne' (congrArg Prod.snd heq)
  have hexp : Complex.exp ((θ1 : ℂ) * Complex.I) = Complex.exp ((θ2 : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_sin, hc', hs']
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hk; simp [Complex.mul_im] at him
  have hk0 : k = 0 := by
    by_contra hne
    have h1' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h2' : |θ1 - θ2| < 2 * Real.pi := abs_lt.mpr ⟨by linarith [h1.2.1, h2.2.2], by linarith [h1.2.2, h2.2.1]⟩
    have : |θ1 - θ2| = |(k : ℝ)| * (2 * Real.pi) := by
      rw [show θ1 - θ2 = (k : ℝ) * (2 * Real.pi) by linarith, abs_mul,
        abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  subst hk0; simp at him; exact Prod.ext rfl (by linarith)

private lemma s2Prob_cap_overlap_disjoint {H0 : ℝ} (hHp : 0 < H0) {a c : X}
    (ha : sphere a) (_hc : sphere c) (hfar : 2 * Rcap ≤ H0 * chord a c) :
    s2Prob {y : X | H0 * chord a y ≤ Rcap ∧ H0 * chord c y ≤ Rcap} = 0 := by
  have hae : ∀ᵐ y ∂s2Prob, y ∉ {y : X | H0 * chord a y ≤ Rcap ∧ H0 * chord c y ≤ Rcap} ∨
      dot a y = 1 - Rcap ^ 2 / (2 * H0 ^ 2) := by
    filter_upwards [s2Prob_ae_sphere] with y hy
    by_cases hm : H0 * chord a y ≤ Rcap ∧ H0 * chord c y ≤ Rcap
    · right
      have htri := chord_triangle a y c; rw [chord_symm y c] at htri
      have heq1 : H0 * chord a y = Rcap := by nlinarith
      have hsq : H0 ^ 2 * (2 - 2 * dot a y) = Rcap ^ 2 := by
        rw [← chord_sq_sphere ha hy, ← mul_pow, heq1]
      field_simp [hHp.ne']; linarith
    · left; exact hm
  have hgc : s2Prob {y : X | dot a y = 1 - Rcap ^ 2 / (2 * H0 ^ 2)} = 0 := by
    set t₀ := 1 - Rcap ^ 2 / (2 * H0 ^ 2)
    have h1 : (s2Prob {y : X | dot a y = t₀}).toReal =
        ∫ y, ({t₀} : Set ℝ).indicator (fun _ => (1 : ℝ)) (dot a y) ∂s2Prob := by
      have : (fun y => ({t₀} : Set ℝ).indicator (fun _ => (1 : ℝ)) (dot a y)) =
          {y : X | dot a y = t₀}.indicator 1 := by ext y; simp [indicator]
      have hdm : Measurable (fun y : X => dot a y) := by
        have : (fun y : X => dot a y) = fun y => a 0 * y 0 + a 1 * y 1 + a 2 * y 2 := by
          ext y; simp [dot, Fin.sum_univ_three]
        rw [this]; fun_prop
      rw [this, integral_indicator_one (measurableSet_eq_fun hdm measurable_const), Measure.real]
    have h2 := integral_s2Prob_dot ha (f := ({t₀} : Set ℝ).indicator (fun _ => (1 : ℝ)))
      (measurable_const.indicator (measurableSet_singleton t₀))
      ⟨1, fun t _ => by by_cases h : t = t₀ <;> simp [h]⟩
    have h0 : ∫ t in Ioo (-1 : ℝ) 1, ({t₀} : Set ℝ).indicator (fun _ => (1 : ℝ)) t = 0 := by
      rw [setIntegral_indicator (measurableSet_singleton t₀), setIntegral_const, Measure.real]
      simp [measure_mono_null Set.inter_subset_right Real.volume_singleton]
    rw [h0, mul_zero] at h2
    have : IsProbabilityMeasure s2Prob := isProbabilityMeasure_s2Prob
    exact (ENNReal.toReal_eq_zero_iff _).mp (h1.trans h2) |>.resolve_right (measure_ne_top _ _)
  refine measure_mono_null (s := {y | H0 * chord a y ≤ Rcap ∧ H0 * chord c y ≤ Rcap})
    (t := {y | ¬(y ∉ {y | H0 * chord a y ≤ Rcap ∧ H0 * chord c y ≤ Rcap} ∨ dot a y = 1 - Rcap ^ 2 / (2 * H0 ^ 2))} ∪
      {y | dot a y = 1 - Rcap ^ 2 / (2 * H0 ^ 2)}) ?_ ?_
  · intro y hy; by_cases ht : dot a y = 1 - Rcap ^ 2 / (2 * H0 ^ 2)
    · exact Or.inr ht
    · exact Or.inl (by push Not; exact ⟨hy, ht⟩)
  · exact measure_union_null (by rwa [ae_iff] at hae) hgc

private lemma planar_cap_perturb_le {H0 r : ℝ} (hH : 2 ≤ H0) (hr0 : 0 ≤ r) (hr_lt : r < 2 * Rcap)
    {S : Set (ℝ × ℝ)}
    (hsub_img : S ⊆ {u | u.1 ^ 2 + u.2 ^ 2 ≤ Rcap ^ 2} ∩
      {u | (u.1 - r) ^ 2 + u.2 ^ 2 ≤ (Rcap + 1 / H0 ^ 2) ^ 2}) :
    (volume S).toReal ≤ ovH r + 12 / H0 ^ 2 := by
  set ε : ℝ := 1 / H0 ^ 2
  have hε_pos : 0 < ε := by positivity
  let pC : ℝ × ℝ := (r, 0)
  let D1 : Set (ℝ × ℝ) := {u | u.1 ^ 2 + u.2 ^ 2 ≤ Rcap ^ 2}
  let D2 : Set (ℝ × ℝ) := {u | (u.1 - r) ^ 2 + u.2 ^ 2 ≤ Rcap ^ 2}
  let D2e : Set (ℝ × ℝ) := {u | (u.1 - r) ^ 2 + u.2 ^ 2 ≤ (Rcap + ε) ^ 2}
  have hD2_m : MeasurableSet D2 :=
    measurableSet_le ((measurable_fst.sub measurable_const).pow_const 2 |>.add (measurable_snd.pow_const 2)) measurable_const
  have hD2_sub : D2 ⊆ D2e := fun u hu =>
    le_trans hu (pow_le_pow_left₀ Rcap_pos.le (by linarith [hε_pos]) 2)
  have hD2e_fin : volume D2e ≠ ⊤ := ne_top_of_le_ne_top (by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (measure_mono (s := D2e) (t := Icc (r - (Rcap + ε)) (r + (Rcap + ε)) ×ˢ Icc (-(Rcap + ε)) (Rcap + ε)) fun u hu => by
      change (u.1 - r) ^ 2 + u.2 ^ 2 ≤ (Rcap + ε) ^ 2 at hu
      have h1 := abs_le.mp (abs_le_of_sq_le_sq (a := u.1 - r) (b := Rcap + ε)
        (by linarith only [hu, sq_nonneg u.2]) (by linarith only [Rcap_pos, hε_pos]))
      have h2 := abs_le.mp (abs_le_of_sq_le_sq (a := u.2) (b := Rcap + ε)
        (by linarith only [hu, sq_nonneg (u.1 - r)]) (by linarith only [Rcap_pos, hε_pos]))
      exact ⟨⟨by linarith only [h1.1], by linarith only [h1.2]⟩, h2⟩)
  have hann : (volume (D2e \ D2)).toReal = Real.pi * (2 * Rcap * ε + ε ^ 2) := by
    have hA1 : (volume D2e).toReal = Real.pi * (Rcap + ε) ^ 2 := by
      simpa [D2e, pC] using planar_disk_area (c := pC) (by linarith only [Rcap_pos, hε_pos])
    have hA2 : (volume D2).toReal = Real.pi * Rcap ^ 2 := by
      simpa [D2, pC] using planar_disk_area (c := pC) Rcap_pos.le
    rw [measure_sdiff hD2_sub hD2_m.nullMeasurableSet (ne_top_of_le_ne_top hD2e_fin (measure_mono hD2_sub)),
      ENNReal.toReal_sub_of_le (measure_mono hD2_sub) hD2e_fin, hA1, hA2]
    ring
  have h12_fin : volume (D1 ∩ D2) ≠ ⊤ :=
    ne_top_of_le_ne_top hD2e_fin (measure_mono (Set.inter_subset_right.trans hD2_sub))
  have hdiff_fin : volume (D2e \ D2) ≠ ⊤ :=
    ne_top_of_le_ne_top hD2e_fin (measure_mono Set.sdiff_subset)
  have hsum_fin : volume (D1 ∩ D2) + volume (D2e \ D2) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨h12_fin, hdiff_fin⟩
  have hsub2 : S ⊆ (D1 ∩ D2) ∪ (D2e \ D2) := fun u hu => by
    have ⟨h1, h2⟩ := hsub_img hu
    by_cases h : u ∈ D2 <;> [exact Or.inl ⟨h1, h⟩; exact Or.inr ⟨h2, h⟩]
  have hcap_le : (volume S).toReal ≤ (volume (D1 ∩ D2)).toReal + (volume (D2e \ D2)).toReal := by
    rw [← ENNReal.toReal_add h12_fin hdiff_fin]
    exact ENNReal.toReal_mono hsum_fin ((measure_mono hsub2).trans (measure_union_le _ _))
  have hov := planar_disk_overlap_area hr0 hr_lt.le
  change (volume (D1 ∩ D2)).toReal = ovH r at hov
  have htail : Real.pi * (2 * Rcap * ε + ε ^ 2) ≤ 12 / H0 ^ 2 := by
    have hRle1 : Rcap ≤ 1 := by
      have : Rcap ^ 2 ≤ 1 := by rw [Rcap_sq]; norm_num
      nlinarith [Rcap_pos]
    have hεle1 : ε ≤ 1 / 4 := by
      dsimp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    calc Real.pi * (2 * Rcap * ε + ε ^ 2)
        ≤ 4 * (2 * 1 * ε + (1 / 4) * ε) :=
          mul_le_mul hpi4 (by nlinarith only [hRle1, hεle1, hε_pos])
            (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) Rcap_pos.le) hε_pos.le) (sq_nonneg ε)) (by norm_num)
      _ = 9 * ε := by ring
      _ ≤ 12 / H0 ^ 2 := by dsimp only [ε]; rw [mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  linarith

private lemma s2Prob_cap_overlap_eq_std {H0 : ℝ} {a c : X}
    (ha : sphere a) (hc : sphere c) (habs_lt : |dot a c| < 1) :
    s2Prob {y : X | H0 * chord a y ≤ Rcap ∧ H0 * chord c y ≤ Rcap} =
      s2Prob {y : X | H0 * chord e3 y ≤ Rcap ∧ H0 * chord ![Real.sqrt (1 - dot a c ^ 2), 0, dot a c] y ≤ Rcap} := by
  obtain ⟨U, hU1, hU2⟩ := exists_pair_orth_map ha hc habs_lt
  let perm : E3 ≃ₗᵢ[ℝ] E3 :=
    { toFun := fun v => toE3 ![v 2, v 0, v 1]
      invFun := fun v => toE3 ![v 1, v 2, v 0]
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl
      map_add' := fun v w => by ext i; fin_cases i <;> simp [toE3]
      map_smul' := fun r v => by ext i; fin_cases i <;> simp [toE3]
      norm_map' := fun v => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq]
        simp only [toE3, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          star_trivial]
        change v 2 * v 2 + v 0 * v 0 + v 1 * v 1 = v 0 * v 0 + v 1 * v 1 + v 2 * v 2
        ring }
  let V : E3 ≃ₗᵢ[ℝ] E3 := perm.trans U
  let g : X → X := fun y => ofE3 (V (toE3 y))
  have hVa : V (toE3 e3) = toE3 a := by
    have : perm (toE3 e3) = toE3 ![1, 0, 0] := by
      ext i; fin_cases i <;> simp [perm, toE3, e3]
    change U (perm (toE3 e3)) = toE3 a; rw [this, hU1]
  set t₀ : ℝ := dot a c
  set s₀ : ℝ := Real.sqrt (1 - t₀ ^ 2)
  let c0 : X := ![s₀, 0, t₀]
  have hVc : V (toE3 c0) = toE3 c := by
    have : perm (toE3 c0) = toE3 ![t₀, s₀, 0] := by
      ext i; fin_cases i <;> simp [perm, toE3, c0]
    change U (perm (toE3 c0)) = toE3 c; rw [this, hU2]
  let eLp : X ≃ᵐ E3 := MeasurableEquiv.toLp 2 X
  have hgm : Measurable g := eLp.symm.measurable.comp (V.continuous.measurable.comp eLp.measurable)
  have hch_m : ∀ u : X, Measurable (fun y : X => H0 * chord u y) := fun u => by
    have hc' : Continuous (fun y : X => H0 * Real.sqrt ((u 0 - y 0) ^ 2 + (u 1 - y 1) ^ 2 + (u 2 - y 2) ^ 2)) := by
      fun_prop
    exact (hc'.congr fun y => by simp [chord, Fin.sum_univ_three]).measurable
  have hAm : MeasurableSet {y : X | H0 * chord a y ≤ Rcap ∧ H0 * chord c y ≤ Rcap} :=
    (measurableSet_le (hch_m a) measurable_const).inter (measurableSet_le (hch_m c) measurable_const)
  conv_lhs => rw [← s2Prob_map_orth V]
  rw [Measure.map_apply hgm hAm]
  congr 1; ext y; simp only [mem_preimage, mem_ofPred_eq]
  have h1 : chord a (g y) = chord e3 y := by
    rw [chord_eq_norm_toE3, chord_eq_norm_toE3, ← hVa, show toE3 (g y) = V (toE3 y) from rfl,
      ← map_sub, V.norm_map]
  have h2 : chord c (g y) = chord c0 y := by
    rw [chord_eq_norm_toE3, chord_eq_norm_toE3, ← hVc, show toE3 (g y) = V (toE3 y) from rfl,
      ← map_sub, V.norm_map]
  rw [h1, h2]

lemma s2Prob_cap_overlap_le {n : ℕ} (hn : 0 < n) (hH : 2 ≤ H n) {a c : X}
    (ha : sphere a) (hc : sphere c) :
    4 * Real.pi * H n ^ 2 *
        (s2Prob {y : X | H n * chord a y ≤ Rcap ∧ H n * chord c y ≤ Rcap}).toReal ≤
      ovH (H n * chord a c) + 12 / H n ^ 2 := by
  have hHp : 0 < H n := by linarith
  set r : ℝ := H n * chord a c
  by_cases hfar : 2 * Rcap ≤ r
  · rw [ovH_of_ge hfar, s2Prob_cap_overlap_disjoint hHp ha hc hfar]; simp; positivity
  have hr_lt : r < 2 * Rcap := lt_of_not_ge hfar
  by_cases hac : a = c
  · subst hac
    have hRle : Rcap ≤ 2 * H n := by
      have : Rcap ≤ 1 := by
        have : Rcap ^ 2 ≤ 1 := by rw [Rcap_sq]; norm_num
        nlinarith [Rcap_pos]
      linarith
    have hA := s2Prob_cap_area ha hn Rcap_pos hRle
    have heq : {y : X | H n * chord a y ≤ Rcap ∧ H n * chord a y ≤ Rcap} =
        {y : X | H n * chord a y ≤ Rcap} := by ext; simp
    have h0 : r = 0 := by dsimp only [r]; unfold chord; simp
    have hov0 : ovH 0 = Real.pi * Rcap ^ 2 := by
      have := planar_disk_overlap_area (r := 0) le_rfl (by linarith [Rcap_pos])
      rw [← this]; simpa [sub_zero] using planar_disk_area (c := (0, 0)) Rcap_pos.le
    rw [heq, hA, h0, hov0]; linarith [show 0 ≤ 12 / H n ^ 2 by positivity]
  have habs_lt : |dot a c| < 1 := by
    have hle : |dot a c| ≤ 1 := by
      rw [← inner_toE3 a c]
      have hna : ‖toE3 a‖ = 1 := by have := norm_sq_toE3 a; rw [ha] at this; nlinarith [norm_nonneg (toE3 a)]
      have hnc : ‖toE3 c‖ = 1 := by have := norm_sq_toE3 c; rw [hc] at this; nlinarith [norm_nonneg (toE3 c)]
      simpa [hna, hnc] using abs_real_inner_le_norm (toE3 a) (toE3 c)
    have hgt : 0 < dot a c := by
      have := chord_sq_sphere ha hc
      have h1 : r ^ 2 < 4 / 3 := by
        have hsq_lt : r ^ 2 < (2 * Rcap) ^ 2 := by
          have hr_nn : 0 ≤ r := mul_nonneg hHp.le (chord_nonneg a c)
          nlinarith
        linarith [two_Rcap_sq]
      have h2 : chord a c ^ 2 < 1 / 3 := by
        have : r ^ 2 = H n ^ 2 * chord a c ^ 2 := mul_pow _ _ _
        nlinarith
      linarith
    refine lt_of_le_of_ne hle fun heq => ?_
    have h1 : dot a c = 1 := by rwa [abs_of_pos hgt] at heq
    have : chord a c ^ 2 = 0 := by rw [chord_sq_sphere ha hc, h1]; ring
    exact hac (eq_of_chord_eq_zero (sq_eq_zero_iff.mp this))
  rw [s2Prob_cap_overlap_eq_std ha hc habs_lt]
  set t₀ : ℝ := dot a c
  set s₀ : ℝ := Real.sqrt (1 - t₀ ^ 2)
  let c0 : X := ![s₀, 0, t₀]
  let L : ℝ × ℝ → ℝ × ℝ := lambertCyl (H n)
  let dom : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
  let capCyl : Set (ℝ × ℝ) := {p ∈ dom | H n * chord e3 (cyl p) ≤ Rcap ∧ H n * chord c0 (cyl p) ≤ Rcap}
  have hch_cyl_m : ∀ u : X, Measurable (fun p : ℝ × ℝ => H n * chord u (cyl p)) := fun u => by
    have hc' : Continuous (fun y : X => H n * Real.sqrt ((u 0 - y 0) ^ 2 + (u 1 - y 1) ^ 2 + (u 2 - y 2) ^ 2)) := by
      fun_prop
    have heq : (fun y : X => H n * chord u y) =
        fun y => H n * Real.sqrt ((u 0 - y 0) ^ 2 + (u 1 - y 1) ^ 2 + (u 2 - y 2) ^ 2) := by
      funext y; simp [chord, Fin.sum_univ_three]
    rw [show (fun p : ℝ × ℝ => H n * chord u (cyl p)) = (fun y => H n * chord u y) ∘ cyl from rfl, heq]
    exact hc'.measurable.comp cyl_measurable
  have hs2_eq : 4 * Real.pi * H n ^ 2 *
      (s2Prob {y : X | H n * chord e3 y ≤ Rcap ∧ H n * chord c0 y ≤ Rcap}).toReal =
      H n ^ 2 * (volume capCyl).toReal := by
    unfold s2Prob
    have hch_m : ∀ u : X, Measurable (fun y : X => H n * chord u y) := fun u => by
      have hc' : Continuous (fun y : X => H n * Real.sqrt ((u 0 - y 0) ^ 2 + (u 1 - y 1) ^ 2 + (u 2 - y 2) ^ 2)) := by
        fun_prop
      exact (hc'.congr fun y => by simp [chord, Fin.sum_univ_three]).measurable
    have hBm : MeasurableSet {y : X | H n * chord e3 y ≤ Rcap ∧ H n * chord c0 y ≤ Rcap} :=
      (measurableSet_le (hch_m e3) measurable_const).inter (measurableSet_le (hch_m c0) measurable_const)
    rw [smul_apply, smul_eq_mul, Measure.map_apply cyl_measurable hBm,
      Measure.restrict_apply (cyl_measurable hBm), ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity)]
    have hset_eq : cyl ⁻¹' {y | H n * chord e3 y ≤ Rcap ∧ H n * chord c0 y ≤ Rcap} ∩
        Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi = capCyl := by
      ext p; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, capCyl, dom, and_comm]
    rw [hset_eq]
    field_simp [Real.pi_ne_zero]
  have hL_meas : MeasurableSet capCyl :=
    (measurableSet_Ioo.prod measurableSet_Ioo).inter
      ((measurableSet_le (hch_cyl_m e3) measurable_const).inter
        (measurableSet_le (hch_cyl_m c0) measurable_const))
  have harea_eq : H n ^ 2 * (volume capCyl).toReal = (volume (L '' capCyl)).toReal :=
    lambert_cap_area_eq hHp (fun _ hp => hp.1) hL_meas (lambertCyl_injOn hHp)
  rw [hs2_eq, harea_eq]
  have hsub_img : L '' capCyl ⊆ {u | u.1 ^ 2 + u.2 ^ 2 ≤ Rcap ^ 2} ∩
      {u | (u.1 - r) ^ 2 + u.2 ^ 2 ≤ (Rcap + 1 / H n ^ 2) ^ 2} := by
    rintro _ ⟨⟨t, θ⟩, ⟨hdom, h1, h2⟩, rfl⟩
    have hr_def : r = H n * Real.sqrt (2 * (1 - t₀)) := by
      dsimp only [r]; congr 1
      rw [← Real.sqrt_sq (chord_nonneg a c), chord_sq_sphere ha hc]; congr 1; ring
    exact lambert_cap_dist_le hH hr_lt habs_lt hr_def rfl hdom.1 h1 h2
  exact planar_cap_perturb_le hH (mul_nonneg hHp.le (chord_nonneg a c)) hr_lt hsub_img

/-- Steep-Gaussian nearest-neighbor lower bound (LB12). -/
lemma steep_nearest_bound {q Q : ℝ} (_hq : 0 < q) (hQ : 1 ≤ Q) :
    ∃ (V₀ c₀ C : ℝ), 6 ≤ V₀ ∧ 0 < c₀ ∧ 0 < C ∧
      ∀ n : ℕ, 3 ≤ n → Q < H n → 2 ≤ H n →
      ∀ x : Fin n → X, net q Q n x → noFour x →
      ∀ v ≥ V₀,
        6 * (n : ℝ) + 2 * c₀ * v * (∑ i, ∑ j, if edge x i j then (H n * chord (x i) (x j) - 1) ^ 2 else 0) - C * v ≤
          ∑ i, ∑ j, if edge x i j then Real.exp (v * (1 - (H n * chord (x i) (x j)) ^ 2)) else 0 := by
  obtain ⟨V₀, c₀, hV6, hc₀, h1d⟩ := steep_ineq_1d hQ
  let C : ℝ := 12 * (4 * Real.pi / b) * (Real.sqrt 3 * (12 / 1) + 1) + 12 * Real.sqrt 3 * (4 * Real.pi / b) + 4
  refine ⟨V₀, c₀, C, hV6, hc₀, by positivity, fun n hn3 hQH hH2 x hx h4 v hv => ?_⟩
  have hn : 0 < n := by omega
  have hHp : 0 < H n := by linarith
  have hH1 : 1 ≤ H n := by linarith
  have : IsProbabilityMeasure s2Prob := isProbabilityMeasure_s2Prob
  -- Integrate cap_delaunay_card_ge over z ∈ S^2!
  have hE_le : (∑ i : Fin n, ∑ j : Fin n, if edge x i j then (1 : ℝ) else 0) ≤ 6 * (n : ℝ) :=
    delaunay_edge_card_le hx hn3 hQH h4
  let capV : X → ℝ := fun z =>
    ∑ i : Fin n, ({z : X | H n * chord z (x i) ≤ Rcap}).indicator (fun _ => (1 : ℝ)) z
  let capE : X → ℝ := fun z =>
    ∑ i : Fin n, ∑ j : Fin n,
      if edge x i j then ({z : X | H n * chord z (x i) ≤ Rcap ∧ H n * chord z (x j) ≤ Rcap}).indicator (fun _ => (1 : ℝ)) z else 0
  have hpw : ∀ᵐ z ∂s2Prob, 2 * capV z - 2 ≤ capE z := by
    filter_upwards [s2Prob_ae_sphere] with z hz
    have hcd := cap_delaunay_card_ge hx hQH hH1 h4 hz
    dsimp only at hcd
    have hVeq : capV z = ((Finset.univ.filter fun i : Fin n => H n * chord z (x i) ≤ Rcap).card : ℝ) := by
      simp [capV, indicator, Finset.sum_boole]
    have hEeq : capE z = (((Finset.univ : Finset (Fin n × Fin n)).filter
        fun p => p.1 ∈ Finset.univ.filter (fun i => H n * chord z (x i) ≤ Rcap) ∧
          p.2 ∈ Finset.univ.filter (fun i => H n * chord z (x i) ≤ Rcap) ∧ edge x p.1 p.2).card : ℝ) := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      push_cast; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [indicator]; by_cases h1 : edge x i j <;> by_cases h2 : H n * chord z (x i) ≤ Rcap <;>
        by_cases h3 : H n * chord z (x j) ≤ Rcap <;> simp [h1, h2, h3]
    rw [hVeq, hEeq]; exact hcd
  have hVm : ∀ i : Fin n, MeasurableSet {z : X | H n * chord z (x i) ≤ Rcap} := fun i =>
    measurableSet_le (by unfold chord; fun_prop) measurable_const
  have hEm : ∀ i j : Fin n, MeasurableSet {z : X | H n * chord z (x i) ≤ Rcap ∧ H n * chord z (x j) ≤ Rcap} :=
    fun i j => (hVm i).inter (hVm j)
  have hint_V : Integrable capV s2Prob :=
    integrable_finsetSum _ fun i _ => (integrable_const (1 : ℝ)).indicator (hVm i)
  have hint_E : Integrable capE s2Prob :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => by
      split_ifs <;> [exact (integrable_const (1 : ℝ)).indicator (hEm i j); exact integrable_zero _ _ _]
  have hint_le : (∫ z, 2 * capV z - 2 ∂s2Prob) ≤ ∫ z, capE z ∂s2Prob :=
    integral_mono_ae ((hint_V.const_mul 2).sub (integrable_const 2)) hint_E hpw
  rw [integral_sub (hint_V.const_mul 2) (integrable_const 2), integral_const_mul, integral_const] at hint_le
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hint_le
  have hV_int : 4 * Real.pi * H n ^ 2 * ∫ z, capV z ∂s2Prob = (n : ℝ) * (Real.pi / 3) := by
    have h1 : ∫ z, capV z ∂s2Prob = ∑ i : Fin n, (s2Prob {z : X | H n * chord z (x i) ≤ Rcap}).toReal := by
      rw [integral_finsetSum _ fun i _ => (integrable_const (1 : ℝ)).indicator (hVm i)]
      exact Finset.sum_congr rfl fun i _ => by
        rw [show {z : X | H n * chord z (x i) ≤ Rcap}.indicator (fun _ => (1 : ℝ)) =
            {z : X | H n * chord z (x i) ≤ Rcap}.indicator 1 from rfl, integral_indicator_one (hVm i), Measure.real]
    rw [h1, Finset.mul_sum]
    have hRle : Rcap ≤ 2 * H n := by
      have hR1 : Rcap ≤ 1 := by
        have : Rcap ^ 2 ≤ 1 := by rw [Rcap_sq]; norm_num
        nlinarith [Rcap_pos]
      linarith
    have hi : ∀ i : Fin n, 4 * Real.pi * H n ^ 2 * (s2Prob {z : X | H n * chord z (x i) ≤ Rcap}).toReal = Real.pi / 3 := by
      intro i
      have hsym : {z : X | H n * chord z (x i) ≤ Rcap} = {z : X | H n * chord (x i) z ≤ Rcap} := by
        ext z; simp [chord_symm]
      rw [hsym, s2Prob_cap_area (hx.1.1 i) hn Rcap_pos hRle, Rcap_sq]; ring
    simp_rw [hi]; simp
  have hE_int : 4 * Real.pi * H n ^ 2 * ∫ z, capE z ∂s2Prob ≤
      (∑ i : Fin n, ∑ j : Fin n, if edge x i j then ovH (H n * chord (x i) (x j)) else 0) +
        (12 / H n ^ 2) * (6 * (n : ℝ)) := by
    have h1 : ∫ z, capE z ∂s2Prob =
        ∑ i : Fin n, ∑ j : Fin n, if edge x i j then
          (s2Prob {z : X | H n * chord z (x i) ≤ Rcap ∧ H n * chord z (x j) ≤ Rcap}).toReal else 0 := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => by
        split_ifs <;> [exact (integrable_const (1 : ℝ)).indicator (hEm i j); exact integrable_zero _ _ _]]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => by
        split_ifs <;> [exact (integrable_const (1 : ℝ)).indicator (hEm i j); exact integrable_zero _ _ _]]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [show {z : X | H n * chord z (x i) ≤ Rcap ∧ H n * chord z (x j) ≤ Rcap}.indicator (fun _ => (1 : ℝ)) =
            {z : X | H n * chord z (x i) ≤ Rcap ∧ H n * chord z (x j) ≤ Rcap}.indicator 1 from rfl,
          integral_indicator_one (hEm i j), Measure.real]
      · simp
    rw [h1, Finset.mul_sum]
    calc ∑ i : Fin n, 4 * Real.pi * H n ^ 2 * ∑ j : Fin n, _
        = ∑ i : Fin n, ∑ j : Fin n, if edge x i j then
            4 * Real.pi * H n ^ 2 * (s2Prob {z : X | H n * chord z (x i) ≤ Rcap ∧ H n * chord z (x j) ≤ Rcap}).toReal else 0 :=
          Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, if edge x i j then (ovH (H n * chord (x i) (x j)) + 12 / H n ^ 2) else 0 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            split_ifs
            · have hsym : {z : X | H n * chord z (x i) ≤ Rcap ∧ H n * chord z (x j) ≤ Rcap} =
                  {z : X | H n * chord (x i) z ≤ Rcap ∧ H n * chord (x j) z ≤ Rcap} := by
                ext z; simp [chord_symm]
              rw [hsym]; exact s2Prob_cap_overlap_le hn hH2 (hx.1.1 i) (hx.1.1 j)
            · exact le_rfl
      _ = (∑ i : Fin n, ∑ j : Fin n, if edge x i j then ovH (H n * chord (x i) (x j)) else 0) +
            (12 / H n ^ 2) * (∑ i : Fin n, ∑ j : Fin n, if edge x i j then (1 : ℝ) else 0) := by
          have : ∀ i j : Fin n, (if edge x i j then ovH (H n * chord (x i) (x j)) + 12 / H n ^ 2 else 0) =
              (if edge x i j then ovH (H n * chord (x i) (x j)) else 0) +
                (12 / H n ^ 2) * (if edge x i j then (1 : ℝ) else 0) := by
            intro i j; split_ifs <;> ring
          simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hE_le (by positivity : 0 ≤ 12 / H n ^ 2)]
  -- Combine to get LB10: ∑_{i,j: edge} ovH(r_{ij}) ≥ 6 * n * ovH 1 - 72 * (4π/b)
  have hmul_int := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 4 * Real.pi * H n ^ 2)
  have hconst_n : (12 / H n ^ 2) * (6 * (n : ℝ)) = 72 * (4 * Real.pi / b) := by
    have h4 := four_pi_H_sq n
    have hb_ne : b ≠ 0 := b_pos.ne'
    calc (12 / H n ^ 2) * (6 * (n : ℝ)) = 72 * ((n : ℝ) * b) / (b * H n ^ 2) := by
          field_simp [hHp.ne', hb_ne]; ring
      _ = 72 * (4 * Real.pi * H n ^ 2) / (b * H n ^ 2) := by rw [show (n : ℝ) * b = 4 * Real.pi * H n ^ 2 by linarith]
      _ = 72 * (4 * Real.pi / b) := by field_simp [hHp.ne', hb_ne]
  have h4pi : 4 * Real.pi * H n ^ 2 * 2 = 2 * b * (n : ℝ) := by linarith [four_pi_H_sq n]
  have hLB10 : 6 * (n : ℝ) * ovH 1 - 72 * (4 * Real.pi / b) ≤
      ∑ i : Fin n, ∑ j : Fin n, if edge x i j then ovH (H n * chord (x i) (x j)) else 0 := by
    have h3 := three_mul_ovH_one
    nlinarith [hV_int, hE_int, hmul_int, hconst_n, h4pi]
  -- Sum LB11 over all directed edges!
  have hsum_1d : c₀ * (∑ i, ∑ j, if edge x i j then (H n * chord (x i) (x j) - 1) ^ 2 else 0) ≤
      (∑ i, ∑ j, if edge x i j then (Real.exp (v * (1 - (H n * chord (x i) (x j)) ^ 2)) - 1) / (2 * v) else 0) -
        Real.sqrt 3 * (∑ i, ∑ j, if edge x i j then (ovH (H n * chord (x i) (x j)) - ovH 1) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [show (∑ i : Fin n, ∑ j : Fin n, if edge x i j then _ else 0) -
        (∑ i : Fin n, Real.sqrt 3 * ∑ j : Fin n, if edge x i j then _ else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if edge x i j then
          ((Real.exp (v * (1 - (H n * chord (x i) (x j)) ^ 2)) - 1) / (2 * v) -
            Real.sqrt 3 * (ovH (H n * chord (x i) (x j)) - ovH 1)) else 0 by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring]
    refine Finset.sum_le_sum fun i _ => by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with he
      · exact h1d v hv (H n * chord (x i) (x j)) (mul_nonneg hHp.le (chord_nonneg _ _)) (he.bounds hx).2
      · simp
  have hov_diff : -(72 * (4 * Real.pi / b)) ≤
      ∑ i : Fin n, ∑ j : Fin n, if edge x i j then (ovH (H n * chord (x i) (x j)) - ovH 1) else 0 := by
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, if edge x i j then (ovH (H n * chord (x i) (x j)) - ovH 1) else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if edge x i j then ovH (H n * chord (x i) (x j)) else 0) -
          ovH 1 * (∑ i : Fin n, ∑ j : Fin n, if edge x i j then (1 : ℝ) else 0) := by
      have : ∀ i j : Fin n, (if edge x i j then ovH (H n * chord (x i) (x j)) - ovH 1 else 0) =
          (if edge x i j then ovH (H n * chord (x i) (x j)) else 0) -
            ovH 1 * (if edge x i j then (1 : ℝ) else 0) := by intro i j; split_ifs <;> ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have hmul_E := mul_le_mul_of_nonneg_left hE_le (ovH_nonneg 1)
    linarith [hLB10]
  have hE_ge : 6 * (n : ℝ) - 12 ≤ ∑ i : Fin n, ∑ j : Fin n, if edge x i j then (1 : ℝ) else 0 := by
    linarith [delaunay_edge_card_eq hx hn3 hQH h4]
  have hsplit_W : (∑ i : Fin n, ∑ j : Fin n, if edge x i j then (Real.exp (v * (1 - (H n * chord (x i) (x j)) ^ 2)) - 1) / (2 * v) else 0) =
      ((∑ i : Fin n, ∑ j : Fin n, if edge x i j then Real.exp (v * (1 - (H n * chord (x i) (x j)) ^ 2)) else 0) -
        (∑ i : Fin n, ∑ j : Fin n, if edge x i j then (1 : ℝ) else 0)) / (2 * v) := by
    have : ∀ i j : Fin n, (if edge x i j then (Real.exp (v * (1 - (H n * chord (x i) (x j)) ^ 2)) - 1) / (2 * v) else 0) =
        ((if edge x i j then Real.exp (v * (1 - (H n * chord (x i) (x j)) ^ 2)) else 0) -
          (if edge x i j then (1 : ℝ) else 0)) / (2 * v) := by intro i j; split_ifs <;> ring
    simp_rw [this, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [hsplit_W] at hsum_1d
  have h2v : 0 < 2 * v := by linarith
  have hmul2 := mul_le_mul_of_nonneg_left hsum_1d h2v.le
  rw [mul_sub, mul_div_cancel₀ _ h2v.ne'] at hmul2
  have hC_ge : 2 * 72 * Real.sqrt 3 * (4 * Real.pi / b) + 12 / v ≤ C := by
    dsimp only [C]
    have h12v : 12 / v ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hpb : 0 ≤ 4 * Real.pi / b := by positivity
    nlinarith
  have hCv : 2 * 72 * Real.sqrt 3 * (4 * Real.pi / b) * v + 12 ≤ C * v := by
    have := mul_le_mul_of_nonneg_right hC_ge (by linarith : 0 ≤ v)
    rw [add_mul, div_mul_cancel₀ _ (by linarith : v ≠ 0)] at this; exact this
  have hmul_hov : -(2 * v * Real.sqrt 3 * (72 * (4 * Real.pi / b))) ≤
      2 * v * (Real.sqrt 3 * ∑ i, ∑ j, if edge x i j then (ovH (H n * chord (x i) (x j)) - ovH 1) else 0) := by
    have h1 := mul_le_mul_of_nonneg_left hov_diff (by positivity : 0 ≤ 2 * v * Real.sqrt 3)
    linarith
  linarith [hmul2, hmul_hov, hE_ge, hCv]

end GeoSmoothMellin
