import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.LowGaussian
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.MidAux
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.MidGaussian
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.MidLambertGeom
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.MidLambertAvg

/-!
  Intermediate Gaussian parameter bound (LB5, LB8): sphere packing,
  signed convolution lower bound, and final integral over `[1/log H, V]`.
  Follows EDGE-Public D1/paper.md section LB3.
-/

noncomputable section
namespace GeoSmoothMellin

open GeoCD MeasureTheory Set Filter Topology Real
open scoped BigOperators Classical ENNReal RealInnerProductSpace Matrix

/-- Sphere-packing exponential sum: for any `q`-separated set on `S^2` (at scale `H n`),
    `∑ j ≠ i, exp (-v * (H n * chord (x i) (x j))^2 / 4) ≤ C_q / v` for all `0 < v ≤ V`. -/
private lemma continuous_chord_right (z : X) : Continuous (chord z) := by
  have heq : chord z = fun y : X => Real.sqrt ((z 0 - y 0) ^ 2 + (z 1 - y 1) ^ 2 + (z 2 - y 2) ^ 2) := by
    funext y; simp [chord, Fin.sum_univ_three]
  rw [heq]; fun_prop

lemma sphere_packing_exp_sum {q V : ℝ} (hq : 0 < q) (hV : 0 < V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {x : Fin n → X},
      (∀ i, sphere (x i)) →
      (∀ i j, i ≠ j → q ≤ H n * chord (x i) (x j)) →
      ∀ {v : ℝ}, 0 < v → v ≤ V → ∀ i : Fin n,
        (∑ j : Fin n, if j = i then (0 : ℝ) else
          Real.exp (-v * (H n * chord (x i) (x j)) ^ 2 / 4)) ≤ C / v := by
  let R0 : ℝ := 1 + q / 3
  let C0 : ℝ := 18 / q ^ 2
  refine ⟨C0 * (4 + R0 ^ 2 * V), by positivity, fun {n x} hsph hsep {v} hv hvV i => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0; exact i.elim0
  by_cases hn1 : n ≤ 1
  · have : ∀ j : Fin n, j = i := fun j => Fin.ext (by omega)
    simp [this]; positivity
  have hn2 : 2 ≤ n := Nat.lt_of_not_ge hn1
  have hHn : 0 < H n := H_pos (Nat.pos_of_ne_zero hn0)
  have hcap_val : ∀ z : X, sphere z → ∀ R : ℝ, 0 < R → R ≤ 2 * H n →
      (s2Prob {y : X | H n * chord z y ≤ R}).toReal = R ^ 2 / (4 * H n ^ 2) := fun z hz R hR0 hRH => by
    have hI : ∀ᵐ y ∂s2Prob,
        ({y : X | H n * chord z y ≤ R}).indicator (fun _ => (1 : ℝ)) y =
          (Ici (1 - R ^ 2 / (2 * H n ^ 2))).indicator (fun _ => (1 : ℝ)) (dot z y) := by
      filter_upwards [s2Prob_ae_sphere] with y hy
      have hiff : H n * chord z y ≤ R ↔ 1 - R ^ 2 / (2 * H n ^ 2) ≤ dot z y := by
        constructor
        · intro h; have h1 : (H n * chord z y) ^ 2 ≤ R ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hHn.le (chord_nonneg z y)) h 2
          rw [mul_pow, chord_sq_sphere hz hy] at h1
          have h2 : 2 * (1 - dot z y) ≤ R ^ 2 / H n ^ 2 := by
            rw [le_div_iff₀ (pow_pos hHn 2)]; linarith
          have h3 : R ^ 2 / (2 * H n ^ 2) = (R ^ 2 / H n ^ 2) / 2 := by ring
          linarith
        · intro h
          have h1 : (H n * chord z y) ^ 2 ≤ R ^ 2 := by
            rw [mul_pow, chord_sq_sphere hz hy]
            have h3 : R ^ 2 / (2 * H n ^ 2) = (R ^ 2 / H n ^ 2) / 2 := by ring
            have h2 : 2 * (1 - dot z y) ≤ R ^ 2 / H n ^ 2 := by linarith
            rw [le_div_iff₀ (pow_pos hHn 2)] at h2; linarith
          nlinarith [chord_nonneg z y]
      by_cases h : H n * chord z y ≤ R
      · rw [indicator_of_mem h, indicator_of_mem (hiff.mp h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.mpr h)]
    have hint : (s2Prob {y : X | H n * chord z y ≤ R}).toReal =
        ∫ y : X, (Ici (1 - R ^ 2 / (2 * H n ^ 2))).indicator (fun _ => (1 : ℝ)) (dot z y) ∂s2Prob := by
      have hm : MeasurableSet {y : X | H n * chord z y ≤ R} :=
        (isClosed_le (continuous_const.mul (continuous_chord_right z)) continuous_const).measurableSet
      have heq1 : (s2Prob {y : X | H n * chord z y ≤ R}).toReal =
          ∫ y : X, ({y : X | H n * chord z y ≤ R}).indicator (fun _ => (1 : ℝ)) y ∂s2Prob := by
        rw [show ({y : X | H n * chord z y ≤ R}).indicator (fun _ => (1 : ℝ)) =
            {y : X | H n * chord z y ≤ R}.indicator 1 from rfl, integral_indicator_one hm, Measure.real]
      exact heq1.trans (integral_congr_ae hI)
    rw [hint, integral_s2Prob_dot hz (measurable_const.indicator measurableSet_Ici)
      ⟨1, fun t _ => by by_cases h : 1 - R ^ 2 / (2 * H n ^ 2) ≤ t <;> simp [h]⟩]
    have hlo : -1 ≤ 1 - R ^ 2 / (2 * H n ^ 2) := by
      have h1 : R ^ 2 ≤ 4 * H n ^ 2 := by nlinarith
      have h2 : R ^ 2 / (2 * H n ^ 2) ≤ 2 := (div_le_iff₀ (by positivity : 0 < 2 * H n ^ 2)).mpr (by linarith)
      linarith
    have hhi : 1 - R ^ 2 / (2 * H n ^ 2) ≤ 1 := by
      have h1 : 0 ≤ R ^ 2 / (2 * H n ^ 2) := by positivity
      linarith
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, setIntegral_indicator measurableSet_Ici]
    have hset : (Ioc (-1 : ℝ) 1 ∩ Ici (1 - R ^ 2 / (2 * H n ^ 2))) =ᵐ[volume]
        Ioc (1 - R ^ 2 / (2 * H n ^ 2)) 1 := by
      rw [MeasureTheory.ae_eq_set]; constructor
      · refine measure_mono_null (fun t ht => ?_) (Real.volume_singleton (a := 1 - R ^ 2 / (2 * H n ^ 2)))
        simp only [Set.mem_sdiff, mem_inter_iff, mem_Ioc, mem_Ici, not_and] at ht
        exact le_antisymm (le_of_not_gt fun hlt => ht.2 hlt ht.1.1.2) ht.1.2
      · refine measure_mono_null (fun t ht => ?_) measure_empty
        simp only [Set.mem_sdiff, mem_Ioc, mem_inter_iff, mem_Ici, not_and, not_le] at ht
        exact absurd ht.1.1.le (not_le_of_gt (ht.2 ⟨by linarith, ht.1.2⟩))
    rw [setIntegral_congr_set hset, setIntegral_const, Measure.real, Real.volume_Ioc,
      show 1 - (1 - R ^ 2 / (2 * H n ^ 2)) = R ^ 2 / (2 * H n ^ 2) by ring,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ R ^ 2 / (2 * H n ^ 2)), smul_eq_mul, mul_one]
    ring
  -- For every t ≥ 0, |{j : (H n * chord (x i) (x j))^2 ≤ t}| ≤ C0 * (t + R0^2)!
  have hcount : ∀ t : ℝ, 0 ≤ t →
      (((Finset.univ : Finset (Fin n)).filter
        (fun j => (H n * chord (x i) (x j)) ^ 2 ≤ t)).card : ℝ) ≤ C0 * (t + R0 ^ 2) := by
    intro t ht
    let S := (Finset.univ : Finset (Fin n)).filter (fun j => (H n * chord (x i) (x j)) ^ 2 ≤ t)
    let rmax := Real.sqrt t + q / 3
    have hrmax_p : 0 < rmax := by positivity
    let cap : Fin n → Set X := fun j => {y : X | H n * chord (x j) y ≤ q / 3}
    have hdisj : Set.PairwiseDisjoint (S : Set (Fin n)) cap := by
      intro a _ c _ hac
      change Disjoint (cap a) (cap c)
      rw [Set.disjoint_left]; intro y ha hc
      change H n * chord (x a) y ≤ q / 3 at ha
      change H n * chord (x c) y ≤ q / 3 at hc
      have htri := chord_triangle (x a) y (x c)
      rw [chord_symm y (x c)] at htri
      linarith [mul_le_mul_of_nonneg_left htri hHn.le, hsep a c hac, ha, hc]
    have hm_cap : ∀ j : Fin n, MeasurableSet (cap j) := fun j =>
      (isClosed_le (continuous_const.mul (continuous_chord_right (x j))) continuous_const).measurableSet
    have hle_tot : (S.card : ℝ) * ((min (q / 3) (2 * H n)) ^ 2 / (4 * H n ^ 2)) ≤
        (min rmax (2 * H n)) ^ 2 / (4 * H n ^ 2) := by
      let r1 := min (q / 3) (2 * H n)
      let r2 := min rmax (2 * H n)
      let cap1 : Fin n → Set X := fun j => {y : X | H n * chord (x j) y ≤ r1}
      have hdisj1 : Set.PairwiseDisjoint (S : Set (Fin n)) cap1 :=
        fun a ha c hc hac => (hdisj ha hc hac).mono
          (fun y hy => show H n * chord (x a) y ≤ q / 3 from le_trans (show H n * chord (x a) y ≤ r1 from hy) (min_le_left _ _))
          (fun y hy => show H n * chord (x c) y ≤ q / 3 from le_trans (show H n * chord (x c) y ≤ r1 from hy) (min_le_left _ _))
      have hsub1 : (⋃ j ∈ S, cap1 j) ⊆ {y : X | H n * chord (x i) y ≤ r2} ∪ {y : X | ¬ sphere y} := by
        intro y hy; simp only [mem_iUnion, mem_union, mem_ofPred_eq] at hy ⊢
        obtain ⟨j, hj, hjy⟩ := hy
        by_cases hy_s : sphere y
        · left; refine le_min ?_ (by nlinarith [sphere_chord_le_two (hsph i) hy_s])
          have htri := chord_triangle (x i) (x j) y
          have h1 : H n * chord (x i) (x j) ≤ Real.sqrt t :=
            Real.le_sqrt_of_sq_le (Finset.mem_filter.mp hj).2
          have h2 : H n * chord (x j) y ≤ q / 3 := le_trans hjy (min_le_left _ _)
          dsimp only [rmax]; linarith [mul_le_mul_of_nonneg_left htri hHn.le]
        · exact Or.inr hy_s
      have hnull : s2Prob {y : X | ¬ sphere y} = 0 := by
        rw [← ae_iff]; exact s2Prob_ae_sphere
      have hmeas := (measure_biUnion_finset hdisj1 (fun j _ =>
        (isClosed_le (continuous_const.mul (continuous_chord_right (x j))) continuous_const).measurableSet)).symm ▸
        (measure_mono hsub1).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
      have : IsProbabilityMeasure s2Prob := isProbabilityMeasure_s2Prob
      have hr := ENNReal.toReal_mono (measure_ne_top s2Prob _) hmeas
      rw [ENNReal.toReal_sum (fun j _ => measure_ne_top s2Prob _)] at hr
      rw [Finset.sum_congr rfl fun j _ =>
        hcap_val (x j) (hsph j) r1 (lt_min (by linarith) (by linarith)) (min_le_right _ _)] at hr
      rw [hcap_val (x i) (hsph i) r2 (lt_min hrmax_p (by linarith)) (min_le_right _ _),
        Finset.sum_const, nsmul_eq_mul] at hr
      exact hr
    have hq3_le : q / 3 ≤ 2 * H n := by
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
      have hs := hsep ⟨0, by omega⟩ ⟨1, by omega⟩ hne
      have hle2 := sphere_chord_le_two (hsph ⟨0, by omega⟩) (hsph ⟨1, by omega⟩)
      nlinarith
    have hH2 : 0 < 4 * H n ^ 2 := by positivity
    rw [min_eq_left hq3_le] at hle_tot
    have hmul := mul_le_mul_of_nonneg_right hle_tot hH2.le
    rw [mul_assoc, div_mul_cancel₀ _ hH2.ne', div_mul_cancel₀ _ hH2.ne'] at hmul
    have hr2_sq : (min rmax (2 * H n)) ^ 2 ≤ rmax ^ 2 :=
      pow_le_pow_left₀ (le_min hrmax_p.le (by linarith)) (min_le_left _ _) 2
    have hrmax_sq : rmax ^ 2 ≤ 2 * (t + R0 ^ 2) := by
      dsimp only [rmax, R0]
      have : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
      nlinarith [sq_nonneg (Real.sqrt t - q / 3)]
    dsimp only [C0]; rw [show 18 / q ^ 2 * (t + R0 ^ 2) = 2 * (t + R0 ^ 2) / (q / 3) ^ 2 by field_simp [hq.ne']; ring,
      le_div_iff₀ (by positivity : 0 < (q / 3) ^ 2)]
    linarith
  -- Layer-cake identity: exp(-v * r^2 / 4) = (v / 4) * ∫_{r^2}^∞ exp(-v * t / 4) dt!
  have hlayer : ∀ r2 : ℝ, 0 ≤ r2 →
      Real.exp (-v * r2 / 4) =
        (v / 4) * ∫ t in Ioi (0 : ℝ), (Ici r2).indicator (fun _ => (1 : ℝ)) t * Real.exp (-v * t / 4) := by
    intro r2 hr2
    have hα : 0 < v / 4 := by positivity
    have hftc : ∫ t in Ioi r2, Real.exp (-(v / 4) * t) = Real.exp (-(v / 4) * r2) / (v / 4) := by
      have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -Real.exp (-(v / 4) * t) / (v / 4))
          (Real.exp (-(v / 4) * t)) t := fun t =>
        ((((hasDerivAt_id t).const_mul (-(v / 4))).exp).neg.div_const (v / 4)).congr_deriv
          (by dsimp only [id]; field_simp [hα.ne'])
      have hlim : Tendsto (fun t : ℝ => -Real.exp (-(v / 4) * t) / (v / 4)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => -(v / 4) * t) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hα)
        simpa using ((Real.tendsto_exp_atBot.comp h1).neg).div_const (v / 4)
      have hint : IntegrableOn (fun t : ℝ => Real.exp (-(v / 4) * t)) (Ioi r2) :=
        integrableOn_exp_mul_Ioi (neg_neg_of_pos hα) r2
      have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hint hlim
      simpa [neg_div, sub_neg_eq_add, zero_add] using h
    have hset : (Ioi (0 : ℝ) ∩ Ici r2) =ᵐ[volume] Ioi r2 := by
      rw [MeasureTheory.ae_eq_set]; constructor
      · refine measure_mono_null (fun t ht => ?_) (Real.volume_singleton (a := r2))
        simp only [Set.mem_sdiff, mem_inter_iff, mem_Ioi, mem_Ici, not_lt] at ht
        exact le_antisymm ht.2 ht.1.2
      · refine measure_mono_null (fun t ht => ?_) (Real.volume_singleton (a := (0 : ℝ)))
        simp only [Set.mem_sdiff, mem_Ioi, mem_inter_iff, mem_Ici, not_and, not_le] at ht
        have := ht.2 (by linarith); linarith
    have heq : ∫ t in Ioi (0 : ℝ), (Ici r2).indicator (fun _ => (1 : ℝ)) t * Real.exp (-v * t / 4) =
        ∫ t in Ioi r2, Real.exp (-(v / 4) * t) := by
      rw [show (fun t : ℝ => (Ici r2).indicator (fun _ => (1 : ℝ)) t * Real.exp (-v * t / 4)) =
          (Ici r2).indicator (fun t => Real.exp (-(v / 4) * t)) by
        ext t; by_cases ht : t ∈ Ici r2 <;> simp [ht]; ring_nf]
      rw [setIntegral_indicator measurableSet_Ici, setIntegral_congr_set hset]
    rw [heq, hftc, mul_div_cancel₀ _ hα.ne']; congr 1; ring
  have hI0 : ∫ t in Ioi (0 : ℝ), Real.exp (-(v / 4) * t) = 4 / v := by
    have hα : 0 < v / 4 := by positivity
    have h := hlayer 0 le_rfl
    have heq : ∫ t in Ioi (0 : ℝ), (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t * Real.exp (-v * t / 4) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(v / 4) * t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => by
        rw [indicator_of_mem (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le), one_mul]; congr 1; ring
    rw [heq, mul_zero, zero_div, Real.exp_zero] at h
    field_simp [hv.ne'] at h ⊢; linarith
  have hI1 : ∫ t in Ioi (0 : ℝ), t * Real.exp (-(v / 4) * t) = 16 / v ^ 2 := by
    have hα : 0 < v / 4 := by positivity
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -(t / (v / 4) + 1 / (v / 4) ^ 2) * Real.exp (-(v / 4) * t))
        (t * Real.exp (-(v / 4) * t)) t := fun t => by
      have he : HasDerivAt (fun t : ℝ => Real.exp (-(v / 4) * t)) (-(v / 4) * Real.exp (-(v / 4) * t)) t :=
        ((hasDerivAt_id t).const_mul (-(v / 4))).exp.congr_deriv (by dsimp only [id]; ring)
      have hl : HasDerivAt (fun t : ℝ => -(t / (v / 4) + 1 / (v / 4) ^ 2)) (-(1 / (v / 4))) t :=
        ((((hasDerivAt_id t).div_const (v / 4)).add_const _).neg).congr_deriv (by ring)
      exact (hl.mul he).congr_deriv (by field_simp [hα.ne']; ring)
    have hlim : Tendsto (fun t : ℝ => -(t / (v / 4) + 1 / (v / 4) ^ 2) * Real.exp (-(v / 4) * t)) atTop (𝓝 0) := by
      have hbd : ∀ t : ℝ, 1 ≤ t →
          |-(t / (v / 4) + 1 / (v / 4) ^ 2) * Real.exp (-(v / 4) * t)| ≤
            (1 / (v / 4) + 1 / (v / 4) ^ 2) * (2 / ((v / 4) ^ 2 * t)) := fun t ht => by
        have htp : 0 < t := by linarith
        have hnn : 0 ≤ v / 4 * t := mul_nonneg hα.le htp.le
        have he : ((v / 4) * t) ^ 2 / 2 ≤ Real.exp ((v / 4) * t) := by
          have := Real.sum_le_exp_of_nonneg hnn 3
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
        rw [show -(v / 4) * t = -((v / 4) * t) by ring, Real.exp_neg, abs_mul, abs_neg,
          abs_of_nonneg (by positivity), abs_of_pos (inv_pos.mpr (Real.exp_pos _))]
        calc (t / (v / 4) + 1 / (v / 4) ^ 2) * (Real.exp ((v / 4) * t))⁻¹
            ≤ ((1 / (v / 4) + 1 / (v / 4) ^ 2) * t) * (((v / 4) * t) ^ 2 / 2)⁻¹ := by
              gcongr
              · have : t / (v / 4) = (1 / (v / 4)) * t := by ring
                rw [this]; nlinarith [show 0 ≤ 1 / (v / 4) ^ 2 by positivity]
          _ = (1 / (v / 4) + 1 / (v / 4) ^ 2) * (2 / ((v / 4) ^ 2 * t)) := by
              field_simp [hα.ne', htp.ne']
      refine squeeze_zero_norm' ?_ (by
        have h1 : Tendsto (fun t : ℝ => 2 / ((v / 4) ^ 2 * t)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity))
        simpa using h1.const_mul (1 / (v / 4) + 1 / (v / 4) ^ 2))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [Real.norm_eq_abs]; simpa [one_div_div] using hbd t ht
    have hint : IntegrableOn (fun t : ℝ => t * Real.exp (-(v / 4) * t)) (Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (half_pos hα)) 0).const_mul (2 / (v / 4))).mono'
        (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
          have htp : 0 < t := Set.mem_Ioi.mp ht
          rw [Real.norm_of_nonneg (by positivity)]
          have he : (v / 4) * t / 2 ≤ Real.exp ((v / 4) * t / 2) := by
            linarith [Real.add_one_le_exp ((v / 4) * t / 2)]
          calc t * Real.exp (-(v / 4) * t)
              = (2 / (v / 4)) * ((v / 4) * t / 2) * Real.exp (-((v / 4) * t / 2)) * Real.exp (-((v / 4) / 2) * t) := by
                rw [mul_assoc (2 / (v / 4) * _), ← Real.exp_add]; field_simp [hα.ne']; ring_nf
            _ ≤ (2 / (v / 4)) * Real.exp ((v / 4) * t / 2) * Real.exp (-((v / 4) * t / 2)) * Real.exp (-((v / 4) / 2) * t) := by
                gcongr
            _ = (2 / (v / 4)) * Real.exp (-((v / 4) / 2) * t) := by
                rw [mul_assoc (2 / (v / 4)), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hint hlim
    simp only [zero_div, zero_add, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at h
    rw [h]; field_simp [hv.ne']; ring
  -- Combine via hlayer and hcount!
  have hi_exp : IntegrableOn (fun t : ℝ => Real.exp (-(v / 4) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos (by positivity)) 0
  have hi_texp : IntegrableOn (fun t : ℝ => t * Real.exp (-(v / 4) * t)) (Ioi 0) :=
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (by positivity : 0 < v / 8)) 0).const_mul (8 / v)).mono'
      (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        have htp : 0 < t := Set.mem_Ioi.mp ht
        rw [Real.norm_of_nonneg (by positivity)]
        have he : v * t / 8 ≤ Real.exp (v * t / 8) := by linarith [Real.add_one_le_exp (v * t / 8)]
        calc t * Real.exp (-(v / 4) * t)
            = (8 / v) * (v * t / 8) * Real.exp (-(v * t / 8)) * Real.exp (-(v / 8) * t) := by
              rw [mul_assoc (8 / v * _), ← Real.exp_add]; field_simp [hv.ne']; ring_nf
          _ ≤ (8 / v) * Real.exp (v * t / 8) * Real.exp (-(v * t / 8)) * Real.exp (-(v / 8) * t) := by gcongr
          _ = (8 / v) * Real.exp (-(v / 8) * t) := by
              rw [mul_assoc (8 / v), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
  calc (∑ j : Fin n, if j = i then (0 : ℝ) else Real.exp (-v * (H n * chord (x i) (x j)) ^ 2 / 4))
      = (v / 4) * ∫ t in Ioi (0 : ℝ),
          (∑ j : Fin n, if j = i then (0 : ℝ) else (Ici ((H n * chord (x i) (x j)) ^ 2)).indicator (fun _ => (1 : ℝ)) t) *
            Real.exp (-v * t / 4) := by
        simp_rw [Finset.sum_mul]
        have hterm_int : ∀ j : Fin n, IntegrableOn (fun t : ℝ =>
            (if j = i then (0 : ℝ) else (Ici ((H n * chord (x i) (x j)) ^ 2)).indicator (fun _ => (1 : ℝ)) t) *
              Real.exp (-v * t / 4)) (Ioi 0) := fun j => by
          by_cases hji : j = i
          · simp [hji]
          · simp only [hji, ↓reduceIte]
            refine hi_exp.mono'
              (((measurable_const.indicator measurableSet_Ici).mul (by fun_prop)).aestronglyMeasurable)
              (ae_of_all _ fun t => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
                by_cases ht : t ∈ Ici ((H n * chord (x i) (x j)) ^ 2)
                · rw [indicator_of_mem ht, abs_one, one_mul, show -v * t / 4 = -(v / 4) * t by ring]
                · rw [indicator_of_notMem ht, abs_zero, zero_mul]; exact (Real.exp_pos _).le)
        rw [integral_finsetSum Finset.univ fun j _ => hterm_int j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · simp
        · exact hlayer _ (sq_nonneg _)
    _ ≤ (v / 4) * ∫ t in Ioi (0 : ℝ), C0 * (t + R0 ^ 2) * Real.exp (-(v / 4) * t) := by
        have hsum_int : IntegrableOn (fun t : ℝ =>
            (∑ j : Fin n, if j = i then (0 : ℝ) else
              (Ici ((H n * chord (x i) (x j)) ^ 2)).indicator (fun _ => (1 : ℝ)) t) *
            Real.exp (-v * t / 4)) (Ioi 0) :=
          (integrable_finsetSum Finset.univ fun j _ => by
            by_cases hji : j = i
            · simp [hji]
            · simp only [hji, ↓reduceIte]
              exact hi_exp.mono'
                (((measurable_const.indicator measurableSet_Ici).mul (by fun_prop)).aestronglyMeasurable)
                (ae_of_all _ fun t => by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
                  by_cases h : t ∈ Ici ((H n * chord (x i) (x j)) ^ 2)
                  · rw [indicator_of_mem h, abs_one, one_mul, show -v * t / 4 = -(v / 4) * t by ring]
                  · rw [indicator_of_notMem h, abs_zero, zero_mul]; exact (Real.exp_pos _).le)).congr
            (ae_of_all _ fun t => (Finset.sum_mul Finset.univ _ _).symm)
        have hrhs_int : IntegrableOn (fun t : ℝ => C0 * (t + R0 ^ 2) * Real.exp (-(v / 4) * t)) (Ioi 0) :=
          ((hi_texp.add (hi_exp.const_mul (R0 ^ 2))).const_mul C0).congr
            (ae_of_all _ fun t => by dsimp only [Pi.add_apply]; ring)
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hsum_int hrhs_int measurableSet_Ioi fun t ht => ?_) (by positivity)
        · rw [show -v * t / 4 = -(v / 4) * t by ring]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          calc (∑ j : Fin n, if j = i then (0 : ℝ) else
                  (Ici ((H n * chord (x i) (x j)) ^ 2)).indicator (fun _ => (1 : ℝ)) t)
              ≤ ∑ j : Fin n, if (H n * chord (x i) (x j)) ^ 2 ≤ t then (1 : ℝ) else 0 :=
                Finset.sum_le_sum fun j _ => by
                  by_cases h1 : j = i
                  · simp only [h1, ↓reduceIte]; split_ifs <;> linarith
                  · by_cases h2 : (H n * chord (x i) (x j)) ^ 2 ≤ t <;> simp [h1, h2, indicator]
            _ = (((Finset.univ : Finset (Fin n)).filter
                  (fun j => (H n * chord (x i) (x j)) ^ 2 ≤ t)).card : ℝ) := by simp
            _ ≤ C0 * (t + R0 ^ 2) := hcount t (Set.mem_Ioi.mp ht).le
    _ = C0 * (4 + R0 ^ 2 * v) / v := by
        rw [show (fun t : ℝ => C0 * (t + R0 ^ 2) * Real.exp (-(v / 4) * t)) =
            fun t => C0 * (t * Real.exp (-(v / 4) * t) + R0 ^ 2 * Real.exp (-(v / 4) * t)) by ext; ring,
          integral_const_mul, integral_add hi_texp (hi_exp.const_mul _),
          integral_const_mul, hI1, hI0]
        field_simp [hv.ne']; ring
    _ ≤ C0 * (4 + R0 ^ 2 * V) / v := by gcongr

private lemma s2Prob_ae_dot_gt_neg_one (u : X) (hu : sphere u) :
    ∀ᵐ p ∂s2Prob, -1 < dot p u := by
  have hdm : Measurable (fun p : X => dot u p) := by
    have heq : (fun p : X => dot u p) = fun p => u 0 * p 0 + u 1 * p 1 + u 2 * p 2 := by
      funext p; simp [dot, Fin.sum_univ_three]
    exact heq ▸ (by fun_prop : Continuous fun p : X => u 0 * p 0 + u 1 * p 1 + u 2 * p 2).measurable
  have hm : MeasurableSet {p : X | dot u p = -1} := measurableSet_eq_fun hdm measurable_const
  have h1 : ∫ p, ({-1} : Set ℝ).indicator (fun _ => (1 : ℝ)) (dot u p) ∂s2Prob =
      (s2Prob {p : X | dot u p = -1}).toReal := by
    have heq : (fun p : X => ({-1} : Set ℝ).indicator (fun _ => (1 : ℝ)) (dot u p)) =
        {p : X | dot u p = -1}.indicator 1 := by ext p; simp [Set.indicator]
    rw [heq, integral_indicator_one hm, Measure.real]
  have h2 := integral_s2Prob_dot hu (f := ({-1} : Set ℝ).indicator (fun _ => (1 : ℝ)))
    (measurable_const.indicator (measurableSet_singleton (-1)))
    ⟨1, fun t _ => by by_cases h : t = -1 <;> simp [h]⟩
  have h0 : ∫ t in Set.Ioo (-1 : ℝ) 1, ({-1} : Set ℝ).indicator (fun _ => (1 : ℝ)) t = 0 := by
    rw [setIntegral_indicator (measurableSet_singleton (-1)), setIntegral_const, Measure.real]; simp
  rw [h0, mul_zero] at h2
  have hlt : s2Prob {p : X | dot u p = -1} ≠ ⊤ := by
    have := isProbabilityMeasure_s2Prob; exact measure_ne_top _ _
  have hz : s2Prob {p : X | dot u p = -1} = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp (h1.symm.trans h2)).resolve_right hlt
  have hne : ∀ᵐ p ∂s2Prob, dot u p ≠ -1 := by rw [ae_iff]; simpa using hz
  filter_upwards [s2Prob_ae_sphere, hne] with p hp hne'
  have hd_eq : dot p u = dot u p := by simp [dot, mul_comm]
  have hge : -1 ≤ dot u p := by
    have hnu : ‖toE3 u‖ = 1 := by have := norm_sq_toE3 u; rw [hu] at this; nlinarith [norm_nonneg (toE3 u)]
    have hnp : ‖toE3 p‖ = 1 := by have := norm_sq_toE3 p; rw [hp] at this; nlinarith [norm_nonneg (toE3 p)]
    have hcs : |dot u p| ≤ 1 := by
      rw [← inner_toE3]; simpa [hnu, hnp] using abs_real_inner_le_norm (toE3 u) (toE3 p)
    exact (abs_le.mp hcs).1
  rw [hd_eq]; exact lt_of_le_of_ne hge hne'.symm

private lemma lambert_mixed_term_le {H0 L v W : ℝ} (hW_pos : 0 < W) {f : ℂ → ℝ}
    {u : X} (hbm : Measurable (fun p : X => bumpPhi (lambertAt H0 p u / (L : ℂ))))
    (hmix : Integrable (fun p : X => bumpPhi (lambertAt H0 p u / (L : ℂ)) *
      (∫ z : ℂ, f z * bumpPhi ((lambertAt H0 p u - z) / (L : ℂ)))) s2Prob)
    (hconv : ∀ y : ℂ, |(∫ z : ℂ, f z * bumpPhi ((y - z) / (L : ℂ))) -
      (∫ z : ℂ, f z) * bumpPhi (y / (L : ℂ))| ≤ 48 * Real.pi / (L ^ 2 * v ^ 2))
    (hsq : W * ∫ p : X, bumpPhi (lambertAt H0 p u / (L : ℂ)) ^ 2 ∂s2Prob = 1)
    (havg : W * ∫ p : X, bumpPhi (lambertAt H0 p u / (L : ℂ)) ∂s2Prob =
      Aphi1 / Aphi2) :
    -(2 / b) * (W * ∫ p : X, bumpPhi (lambertAt H0 p u / (L : ℂ)) *
        (∫ z : ℂ, f z * bumpPhi ((lambertAt H0 p u - z) / (L : ℂ))) ∂s2Prob) ≤
      -(2 / b) * (∫ z : ℂ, f z) +
        (2 / b) * (Aphi1 / Aphi2) * (48 * Real.pi / (L ^ 2 * v ^ 2)) := by
  have : IsProbabilityMeasure s2Prob := isProbabilityMeasure_s2Prob
  have hbi : Integrable (fun p : X => bumpPhi (lambertAt H0 p u / (L : ℂ))) s2Prob :=
    (integrable_const (1 : ℝ)).mono' hbm.aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (bumpPhi_nonneg _)]; exact bumpPhi_le_one _)
  have hbi2 : Integrable (fun p : X => bumpPhi (lambertAt H0 p u / (L : ℂ)) ^ 2) s2Prob :=
    (integrable_const (1 : ℝ)).mono' (hbm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (bumpPhi_nonneg _) (bumpPhi_le_one _))
  have hlo : (∫ z : ℂ, f z) * (∫ p : X, bumpPhi (lambertAt H0 p u / (L : ℂ)) ^ 2 ∂s2Prob) -
      (48 * Real.pi / (L ^ 2 * v ^ 2)) * (∫ p : X, bumpPhi (lambertAt H0 p u / (L : ℂ)) ∂s2Prob) ≤
      ∫ p : X, bumpPhi (lambertAt H0 p u / (L : ℂ)) *
        (∫ z : ℂ, f z * bumpPhi ((lambertAt H0 p u - z) / (L : ℂ))) ∂s2Prob := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hbi2.const_mul _) (hbi.const_mul _)]
    exact integral_mono ((hbi2.const_mul _).sub (hbi.const_mul _)) hmix fun p => by
      have hc := (abs_le.mp (hconv (lambertAt H0 p u))).1
      have hm := mul_le_mul_of_nonneg_left
        (show (∫ z : ℂ, f z) * bumpPhi (lambertAt H0 p u / (L : ℂ)) -
            48 * Real.pi / (L ^ 2 * v ^ 2) ≤
          ∫ z : ℂ, f z * bumpPhi ((lambertAt H0 p u - z) / (L : ℂ)) by linarith)
        (bumpPhi_nonneg (lambertAt H0 p u / (L : ℂ)))
      linarith
  have hm := mul_le_mul_of_nonneg_left hlo hW_pos.le
  rw [mul_sub, mul_left_comm W, hsq, mul_one, mul_left_comm W, havg] at hm
  have h2b : 0 ≤ 2 / b := by positivity
  nlinarith only [hm, h2b]

private lemma lambert_pair_term_le {H0 v δ : ℝ} (hH0 : 0 < H0) (hv : 0 < v)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16) (hδ6 : H0 ^ 2 * v * δ ^ 6 = 1)
    {f : ℂ → ℝ} (hf_le : ∀ z : ℂ, f z ≤ Real.exp (-v * ‖z‖ ^ 2))
    {u1 u2 : X} (hu1 : sphere u1) (hu2 : sphere u2) (hne : u1 ≠ u2)
    (hpair_int : Integrable (fun p : X =>
      bumpPhi (lambertAt H0 p u1 / ((H0 * δ : ℝ) : ℂ)) *
        bumpPhi (lambertAt H0 p u2 / ((H0 * δ : ℝ) : ℂ)) *
        f (lambertAt H0 p u1 - lambertAt H0 p u2)) s2Prob) :
    let L := H0 * δ
    let W := 4 * Real.pi * H0 ^ 2 / (Aphi2 * L ^ 2)
    W * ∫ p : X, bumpPhi (lambertAt H0 p u1 / (L : ℂ)) *
        bumpPhi (lambertAt H0 p u2 / (L : ℂ)) *
        f (lambertAt H0 p u1 - lambertAt H0 p u2) ∂s2Prob ≤
      Real.exp (-v * (H0 * chord u1 u2) ^ 2) +
        500000 * δ ^ 4 * Real.exp (-v * (H0 * chord u1 u2) ^ 2 / 4) := by
  intro L W
  have hL : 0 < L := mul_pos hH0 hδ0
  have hW_pos : 0 < W := div_pos (by positivity) (mul_pos Aphi2_pos (sq_pos_of_pos hL))
  by_cases hfar : H0 * chord u1 u2 ≤ 4 * L
  · have hle_f : ∀ p : X,
        bumpPhi (lambertAt H0 p u1 / (L : ℂ)) *
          bumpPhi (lambertAt H0 p u2 / (L : ℂ)) *
          f (lambertAt H0 p u1 - lambertAt H0 p u2) ≤
        (1 / 2 : ℝ) * (bumpPhi (lambertAt H0 p u1 / (L : ℂ)) ^ 2 *
            Real.exp (-v * ‖lambertAt H0 p u1 - lambertAt H0 p u2‖ ^ 2) +
          bumpPhi (lambertAt H0 p u2 / (L : ℂ)) ^ 2 *
            Real.exp (-v * ‖lambertAt H0 p u2 - lambertAt H0 p u1‖ ^ 2)) := by
      intro p
      have h1 := hf_le (lambertAt H0 p u1 - lambertAt H0 p u2)
      rw [norm_sub_rev (lambertAt H0 p u2)]
      have ha := bumpPhi_nonneg (lambertAt H0 p u1 / (L : ℂ))
      have hc := bumpPhi_nonneg (lambertAt H0 p u2 / (L : ℂ))
      have hprod : bumpPhi (lambertAt H0 p u1 / (L : ℂ)) * bumpPhi (lambertAt H0 p u2 / (L : ℂ)) ≤
          (1 / 2 : ℝ) * (bumpPhi (lambertAt H0 p u1 / (L : ℂ)) ^ 2 + bumpPhi (lambertAt H0 p u2 / (L : ℂ)) ^ 2) := by
        nlinarith only [sq_nonneg (bumpPhi (lambertAt H0 p u1 / (L : ℂ)) - bumpPhi (lambertAt H0 p u2 / (L : ℂ)))]
      calc _ ≤ bumpPhi (lambertAt H0 p u1 / (L : ℂ)) * bumpPhi (lambertAt H0 p u2 / (L : ℂ)) *
              Real.exp (-v * ‖lambertAt H0 p u1 - lambertAt H0 p u2‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg ha hc)
        _ ≤ (1 / 2 : ℝ) * (bumpPhi (lambertAt H0 p u1 / (L : ℂ)) ^ 2 + bumpPhi (lambertAt H0 p u2 / (L : ℂ)) ^ 2) *
              Real.exp (-v * ‖lambertAt H0 p u1 - lambertAt H0 p u2‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg _)
        _ = _ := by ring
    have hfar' : H0 * chord u1 u2 ≤ 4 * H0 * δ := by dsimp only [L] at hfar; linarith only [hfar]
    have hp1 := lambert_pair_avg_one hH0 hv hδ0 hδ1 hδ6 hu1 hu2 hne hfar'
    have hp2 := lambert_pair_avg_one hH0 hv hδ0 hδ1 hδ6 hu2 hu1 hne.symm (by rw [chord_symm]; exact hfar')
    rw [chord_symm u2 u1] at hp2
    have hi_e : ∀ a c : X, Integrable (fun p : X =>
        bumpPhi (lambertAt H0 p a / (L : ℂ)) ^ 2 *
          Real.exp (-v * ‖lambertAt H0 p a - lambertAt H0 p c‖ ^ 2)) s2Prob := fun a c => by
      have : IsProbabilityMeasure s2Prob := isProbabilityMeasure_s2Prob
      refine (integrable_const (1 : ℝ)).mono' (lambert_pair_meas H0 L v a c).aestronglyMeasurable
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
      have hb1 : bumpPhi (lambertAt H0 p a / (L : ℂ)) ^ 2 ≤ 1 :=
        pow_le_one₀ (bumpPhi_nonneg _) (bumpPhi_le_one _)
      have he1 : Real.exp (-v * ‖lambertAt H0 p a - lambertAt H0 p c‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith only [hv, sq_nonneg ‖lambertAt H0 p a - lambertAt H0 p c‖])
      exact (mul_le_mul hb1 he1 (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hmono := integral_mono hpair_int (((hi_e u1 u2).add (hi_e u2 u1)).const_mul (1 / 2 : ℝ)) hle_f
    have hadd_eq : ∫ a : X, ((fun p : X => bumpPhi (lambertAt H0 p u1 / (L : ℂ)) ^ 2 *
          Real.exp (-v * ‖lambertAt H0 p u1 - lambertAt H0 p u2‖ ^ 2)) +
        (fun p : X => bumpPhi (lambertAt H0 p u2 / (L : ℂ)) ^ 2 *
          Real.exp (-v * ‖lambertAt H0 p u2 - lambertAt H0 p u1‖ ^ 2))) a ∂s2Prob =
        (∫ p : X, bumpPhi (lambertAt H0 p u1 / (L : ℂ)) ^ 2 *
          Real.exp (-v * ‖lambertAt H0 p u1 - lambertAt H0 p u2‖ ^ 2) ∂s2Prob) +
        (∫ p : X, bumpPhi (lambertAt H0 p u2 / (L : ℂ)) ^ 2 *
          Real.exp (-v * ‖lambertAt H0 p u2 - lambertAt H0 p u1‖ ^ 2) ∂s2Prob) :=
      integral_add (hi_e u1 u2) (hi_e u2 u1)
    rw [integral_const_mul, hadd_eq] at hmono
    have hWm := mul_le_mul_of_nonneg_left hmono hW_pos.le
    dsimp only [W, L] at hp1 hp2 hWm ⊢
    linarith only [hp1, hp2, hWm]
  · push Not at hfar
    have hzero : ∀ᵐ p ∂s2Prob,
        bumpPhi (lambertAt H0 p u1 / (L : ℂ)) *
          bumpPhi (lambertAt H0 p u2 / (L : ℂ)) = 0 := by
      filter_upwards [s2Prob_ae_sphere, s2Prob_ae_dot_gt_neg_one u1 hu1,
        s2Prob_ae_dot_gt_neg_one u2 hu2] with p hp hpu1 hpu2
      have htri := chord_triangle u1 p u2
      rw [chord_symm u1 p] at htri
      by_cases h1 : L ≤ H0 * chord p u1
      · have hge : 1 ≤ ‖lambertAt H0 p u1 / (L : ℂ)‖ := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le, le_div_iff₀ hL]
          have := lambertAt_norm_sq hH0 hp hu1 hpu1
          nlinarith only [this, h1, norm_nonneg (lambertAt H0 p u1), hL]
        rw [bumpPhi_eq_zero_of_ge hge, zero_mul]
      · push Not at h1
        have h2 : L ≤ H0 * chord p u2 := by
          have := mul_le_mul_of_nonneg_left htri hH0.le
          have hL_pos : 0 < L := hL
          linarith only [this, h1, hfar, hL_pos]
        have hge : 1 ≤ ‖lambertAt H0 p u2 / (L : ℂ)‖ := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le, le_div_iff₀ hL]
          have := lambertAt_norm_sq hH0 hp hu2 hpu2
          nlinarith only [this, h2, norm_nonneg (lambertAt H0 p u2), hL]
        rw [bumpPhi_eq_zero_of_ge hge, mul_zero]
    have h0 : ∫ p : X, bumpPhi (lambertAt H0 p u1 / (L : ℂ)) *
          bumpPhi (lambertAt H0 p u2 / (L : ℂ)) *
          f (lambertAt H0 p u1 - lambertAt H0 p u2) ∂s2Prob = 0 :=
      integral_eq_zero_of_ae (hzero.mono fun p hp => by dsimp only; rw [hp, zero_mul]; rfl)
    rw [h0, mul_zero]
    exact add_nonneg (Real.exp_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hδ0.le 4)) (Real.exp_nonneg _))

private lemma integrable_sum_s2 {α : Type} (s : Finset α) (F : α → X → ℝ)
    (hF : ∀ a ∈ s, Integrable (F a) s2Prob) :
    Integrable (fun p : X => ∑ a ∈ s, F a p) s2Prob := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | insert a s ha ih =>
    have h1 := (hF a (Finset.mem_insert_self a s)).add (ih fun c hc => hF c (Finset.mem_insert_of_mem hc))
    exact h1.congr (ae_of_all _ fun p => (Finset.sum_insert ha).symm)

private lemma integral_sum_s2 {α : Type} (s : Finset α) (F : α → X → ℝ)
    (hF : ∀ a ∈ s, Integrable (F a) s2Prob) :
    ∫ p : X, (∑ a ∈ s, F a p) ∂s2Prob = ∑ a ∈ s, ∫ p : X, F a p ∂s2Prob := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero]
  | insert a s ha ih =>
    have hsi := integrable_sum_s2 s F fun c hc => hF c (Finset.mem_insert_of_mem hc)
    have h1 := integral_add (hF a (Finset.mem_insert_self a s)) hsi
    simp_rw [Finset.sum_insert ha]
    rw [h1, ih fun c hc => hF c (Finset.mem_insert_of_mem hc)]

private lemma s2_expand_pos {W c : ℝ} {A B : X → ℝ}
    (hA : Integrable A s2Prob) (hB : Integrable B s2Prob)
    (hpos : 0 ≤ W * ∫ p : X, (A p - (2 / b) * B p + c) ∂s2Prob) :
    0 ≤ W * ((∫ p : X, A p ∂s2Prob) - (2 / b) * (∫ p : X, B p ∂s2Prob) + c) := by
  have := isProbabilityMeasure_s2Prob
  have hsub : Integrable (fun p : X => A p - (2 / b) * B p) s2Prob := hA.sub (hB.const_mul (2 / b))
  have h1 := integral_add hsub (integrable_const c)
  have h2 := integral_sub hA (hB.const_mul (2 / b))
  have h3 := integral_const_mul (2 / b) B (μ := s2Prob)
  have h4 : ∫ _ : X, c ∂s2Prob = c := by
    rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [h1, h2, h3, h4] at hpos
  exact hpos

private lemma pair_sum_ub {n : ℕ} {x : Fin n → X} {L v δ Csp W : ℝ}
    {f : ℂ → ℝ}
    (hpack_i : ∀ i : Fin n, (∑ j : Fin n, if j = i then (0 : ℝ) else
        Real.exp (-v * (H n * chord (x i) (x j)) ^ 2 / 4)) ≤ Csp / v)
    (hpair_int : ∀ i j : Fin n, Integrable (fun p : X =>
        bumpPhi (lambertAt (H n) p (x i) / (L : ℂ)) * bumpPhi (lambertAt (H n) p (x j) / (L : ℂ)) *
          f (lambertAt (H n) p (x i) - lambertAt (H n) p (x j))) s2Prob)
    (hbump_sq : ∀ i : Fin n, W * ∫ p : X, bumpPhi (lambertAt (H n) p (x i) / (L : ℂ)) ^ 2 ∂s2Prob = 1)
    (hpair : ∀ i j : Fin n, i ≠ j →
        W * ∫ p : X, bumpPhi (lambertAt (H n) p (x i) / (L : ℂ)) *
            bumpPhi (lambertAt (H n) p (x j) / (L : ℂ)) *
            f (lambertAt (H n) p (x i) - lambertAt (H n) p (x j)) ∂s2Prob ≤
          Real.exp (-v * (H n * chord (x i) (x j)) ^ 2) +
            500000 * δ ^ 4 * Real.exp (-v * (H n * chord (x i) (x j)) ^ 2 / 4)) :
    W * (∑ i : Fin n, ∫ p : X, ∑ j : Fin n,
        bumpPhi (lambertAt (H n) p (x i) / (L : ℂ)) * bumpPhi (lambertAt (H n) p (x j) / (L : ℂ)) *
          f (lambertAt (H n) p (x i) - lambertAt (H n) p (x j)) ∂s2Prob) ≤
        Gsum x v + (n : ℝ) * (f 0 - 1) + 500000 * Csp * (n : ℝ) * (δ ^ 4 / v) := by
  have herr_pack : ∑ i : Fin n, ∑ j : Fin n,
      (if j = i then (0 : ℝ) else 500000 * δ ^ 4 * Real.exp (-v * (H n * chord (x i) (x j)) ^ 2 / 4)) ≤
      500000 * Csp * (n : ℝ) * (δ ^ 4 / v) := by
    calc _ ≤ ∑ _i : Fin n, 500000 * δ ^ 4 * (Csp / v) :=
          Finset.sum_le_sum fun i _ => by
            have hrw : (∑ j : Fin n, if j = i then (0 : ℝ) else
                500000 * δ ^ 4 * Real.exp (-v * (H n * chord (x i) (x j)) ^ 2 / 4)) =
                500000 * δ ^ 4 * ∑ j : Fin n, if j = i then (0 : ℝ) else
                  Real.exp (-v * (H n * chord (x i) (x j)) ^ 2 / 4) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
            rw [hrw]; exact mul_le_mul_of_nonneg_left (hpack_i i) (by positivity)
      _ = 500000 * Csp * (n : ℝ) * (δ ^ 4 / v) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hdiag_G : (∑ i : Fin n, ∑ j : Fin n,
      (if j = i then f 0 else Real.exp (-v * (H n * chord (x i) (x j)) ^ 2))) =
      Gsum x v + (n : ℝ) * (f 0 - 1) := by
    have h1 : ∀ i : Fin n, (∑ j : Fin n, if j = i then f 0 else Real.exp (-v * (H n * chord (x i) (x j)) ^ 2)) =
        (∑ j : Fin n, Real.exp (-v * (H n * chord (x i) (x j)) ^ 2)) + (f 0 - 1) := fun i => by
      have := Finset.sum_sub_distrib (s := Finset.univ)
        (f := fun j : Fin n => if j = i then f 0 else Real.exp (-v * (H n * chord (x i) (x j)) ^ 2))
        (g := fun j : Fin n => Real.exp (-v * (H n * chord (x i) (x j)) ^ 2))
      have h2 : (∑ j : Fin n, ((if j = i then f 0 else Real.exp (-v * (H n * chord (x i) (x j)) ^ 2)) -
          Real.exp (-v * (H n * chord (x i) (x j)) ^ 2))) = f 0 - 1 := by
        have : ∀ j : Fin n, (if j = i then f 0 else Real.exp (-v * (H n * chord (x i) (x j)) ^ 2)) -
            Real.exp (-v * (H n * chord (x i) (x j)) ^ 2) = if j = i then f 0 - 1 else 0 := fun j => by
          split_ifs with hji
          · subst hji; simp [chord]
          · ring
        simp_rw [this]; simp
      linarith only [this, h2]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  rw [Finset.mul_sum]
  calc _ ≤ ∑ i : Fin n, ∑ j : Fin n,
        ((if j = i then f 0 else Real.exp (-v * (H n * chord (x i) (x j)) ^ 2)) +
          (if j = i then (0 : ℝ) else 500000 * δ ^ 4 * Real.exp (-v * (H n * chord (x i) (x j)) ^ 2 / 4))) :=
        Finset.sum_le_sum fun i _ => by
          rw [integral_sum_s2 Finset.univ _ (fun j _ => hpair_int i j), Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hji : j = i
          · subst hji; simp only [ite_true, add_zero, sub_self]
            have heq : (fun p : X => bumpPhi (lambertAt (H n) p (x j) / (L : ℂ)) *
                bumpPhi (lambertAt (H n) p (x j) / (L : ℂ)) * f 0) =
                fun p => f 0 * bumpPhi (lambertAt (H n) p (x j) / (L : ℂ)) ^ 2 := by ext p; ring
            rw [heq, integral_const_mul, mul_left_comm, hbump_sq j, mul_one]
          · simp only [hji, ite_false]
            exact hpair i j (Ne.symm hji)
    _ = Gsum x v + (n : ℝ) * (f 0 - 1) + ∑ i : Fin n, ∑ j : Fin n,
          (if j = i then (0 : ℝ) else 500000 * δ ^ 4 * Real.exp (-v * (H n * chord (x i) (x j)) ^ 2 / 4)) := by
        simp_rw [Finset.sum_add_distrib, hdiag_G]
    _ ≤ Gsum x v + (n : ℝ) * (f 0 - 1) + 500000 * Csp * (n : ℝ) * (δ ^ 4 / v) := by
        linarith only [herr_pack]

private lemma mix_sum_ub {n : ℕ} {W A B : ℝ} {g : Fin n → ℝ}
    (hg : ∀ i : Fin n, -(2 / b) * (W * g i) ≤ A + B) :
    -(2 / b) * (W * ∑ i : Fin n, g i) ≤ (n : ℝ) * A + B * (n : ℝ) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  calc ∑ i : Fin n, -(2 / b) * (W * g i)
      ≤ ∑ _i : Fin n, (A + B) := Finset.sum_le_sum fun i _ => hg i
    _ = (n : ℝ) * A + B * (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma difVal_ge_Gsum_sub {n : ℕ} (x : Fin n → X) {v : ℝ} (hv : 0 < v) :
    Gsum x v - (n : ℝ) * Theta v ≤ difVal x v := by
  dsimp only [difVal, Mcont]
  have hnn : 0 ≤ (n : ℝ) * Real.pi / (b * v) * Real.exp (-4 * H n ^ 2 * v) :=
    mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le)
      (mul_nonneg b_pos.le hv.le)) (Real.exp_nonneg _)
  have heq : Gsum x v - (n : ℝ) * Real.pi / (b * v) * (1 - Real.exp (-4 * H n ^ 2 * v)) -
      (n : ℝ) * (Theta v - Real.pi / (b * v)) =
      Gsum x v - (n : ℝ) * Theta v + (n : ℝ) * Real.pi / (b * v) * Real.exp (-4 * H n ^ 2 * v) := by
    field_simp [b_pos.ne', hv.ne']; ring
  linarith only [hnn, heq]

private lemma mid_pointwise_lb5 (haux : AuxProp) {q Q V Csp : ℝ} {n : ℕ} {x : Fin n → X}
    (hx : net q Q n x) (hn_pos : 0 < n) (hHn_pos : 0 < H n)
    (hlog_pos : 0 < Real.log (H n)) (hlog_le_H : Real.log (H n) ≤ H n)
    (h16 : (16 : ℝ) ^ 6 ≤ H n)
    (hpack : ∀ {v : ℝ}, 0 < v → v ≤ V → ∀ i : Fin n,
      (∑ j : Fin n, if j = i then (0 : ℝ) else
        Real.exp (-v * (H n * chord (x i) (x j)) ^ 2 / 4)) ≤ Csp / v)
    (_hCsp : 0 < Csp) :
    let Cpt : ℝ := (4 * Real.pi / b) * (500000 * Csp + (3 / b) * (Aphi1 / Aphi2) * (48 * Real.pi))
    ∀ v ∈ Set.Icc (1 / Real.log (H n)) V,
      -Cpt * H n ^ ((2 : ℝ) / 3) * v ^ (-(5 : ℝ) / 3) ≤ difVal x v := by
  intro Cpt v ⟨hv_lo, hv_hi⟩
  have hv_pos : 0 < v := lt_of_lt_of_le (div_pos one_pos hlog_pos) hv_lo
  have hHv_big : (16 : ℝ) ^ 6 ≤ H n ^ 2 * v := by
    calc (16 : ℝ) ^ 6 ≤ H n := h16
      _ = H n ^ 2 / H n := by field_simp [hHn_pos.ne']
      _ ≤ H n ^ 2 / Real.log (H n) := div_le_div_of_nonneg_left (sq_nonneg _) hlog_pos hlog_le_H
      _ = H n ^ 2 * (1 / Real.log (H n)) := by ring
      _ ≤ H n ^ 2 * v := mul_le_mul_of_nonneg_left hv_lo (sq_nonneg _)
  let δ : ℝ := (H n ^ 2 * v) ^ (-(1 / 6 : ℝ))
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδ6 : H n ^ 2 * v * δ ^ 6 = 1 := by
    dsimp only [δ]
    rw [← Real.rpow_natCast ((H n ^ 2 * v) ^ (-(1 / 6 : ℝ))) 6,
      ← Real.rpow_mul (by positivity : 0 ≤ H n ^ 2 * v)]
    rw [show (-(1 / 6 : ℝ)) * (6 : ℕ) = -1 by norm_num, Real.rpow_neg_one, mul_inv_cancel₀ (by positivity)]
  have hδ1 : δ ≤ 1 / 16 := by
    have h6 : δ ^ 6 ≤ (1 / 16 : ℝ) ^ 6 := by
      have : δ ^ 6 = (H n ^ 2 * v)⁻¹ := by
        field_simp [(by positivity : 0 < H n ^ 2 * v).ne'] at hδ6 ⊢; linarith
      rw [this, one_div, inv_pow]; exact inv_anti₀ (by norm_num) hHv_big
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num : 6 ≠ 0)
    linarith
  let L : ℝ := H n * δ
  have hL : 0 < L := mul_pos hHn_pos hδ0
  have hL_le : L ≤ 2 * H n := by dsimp [L]; nlinarith
  -- Call LB6 + positivity for v
  obtain ⟨f, hf_cont, hf_rad, hf_le, hf_lat, hf_int1, hf_int2, hf_mom, ⟨Bf, hBf⟩, hf_lb6, hf_pos⟩ :=
    aux_moments_and_positivity haux hv_pos
  let φL : ℂ → ℝ := fun z => bumpPhi (z / (L : ℂ))
  let W : ℝ := 4 * Real.pi * H n ^ 2 / (Aphi2 * L ^ 2)
  have hW_pos : 0 < W := by have := Aphi2_pos; positivity
  have hW_eq : W = b * (n : ℝ) / (Aphi2 * L ^ 2) := by
    dsimp only [W]; rw [four_pi_H_sq n]
  have hLH_eq : L ^ (-2 : ℤ) * v ^ (-2 : ℤ) = δ ^ 4 / v := by
    have : (L ^ 2 * v ^ 2)⁻¹ = δ ^ 4 / v := by
      dsimp only [L]; field_simp [hHn_pos.ne', hδ0.ne', hv_pos.ne']
      rw [show H n ^ 2 * δ ^ 6 * v = H n ^ 2 * v * δ ^ 6 by ring, hδ6]
    rw [mul_comm] at this
    simpa [zpow_neg, zpow_natCast, mul_inv] using this
  have hpow_eq : (n : ℝ) * (δ ^ 4 / v) = (4 * Real.pi / b) * H n ^ ((2 : ℝ) / 3) * v ^ (-(5 : ℝ) / 3) := by
    have hδ4 : δ ^ 4 = H n ^ (-(4 : ℝ) / 3) * v ^ (-(2 : ℝ) / 3) := by
      dsimp only [δ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ H n ^ 2 * v),
        Real.mul_rpow (sq_nonneg _) hv_pos.le, ← Real.rpow_natCast (H n) 2,
        ← Real.rpow_mul hHn_pos.le]
      congr 1 <;> congr 1 <;> norm_num
    have hn_eq : (n : ℝ) = (4 * Real.pi / b) * H n ^ 2 := by
      have h4 := four_pi_H_sq n; field_simp [b_pos.ne'] at h4 ⊢; linarith
    rw [hδ4, hn_eq, div_eq_mul_inv]
    have hH_c : H n ^ 2 * H n ^ (-(4 : ℝ) / 3) = H n ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast (H n) 2, ← Real.rpow_add hHn_pos]; norm_num
    have hv_c : v ^ (-(2 : ℝ) / 3) * v⁻¹ = v ^ (-(5 : ℝ) / 3) := by
      rw [← Real.rpow_neg_one v, ← Real.rpow_add hv_pos]; norm_num
    calc (4 * Real.pi / b) * H n ^ 2 * (H n ^ (-(4 : ℝ) / 3) * v ^ (-(2 : ℝ) / 3) * v⁻¹)
        = (4 * Real.pi / b) * (H n ^ 2 * H n ^ (-(4 : ℝ) / 3)) * (v ^ (-(2 : ℝ) / 3) * v⁻¹) := by ring
      _ = (4 * Real.pi / b) * H n ^ ((2 : ℝ) / 3) * v ^ (-(5 : ℝ) / 3) := by rw [hH_c, hv_c]
  -- South pole has s2Prob-measure zero for any unit vector u
  have h_ae_gt : ∀ u : X, sphere u → ∀ᵐ p ∂s2Prob, -1 < dot p u := s2Prob_ae_dot_gt_neg_one
  have hlat_meas : ∀ u : X, Measurable (fun p : X => lambertAt (H n) p u) :=
    lambertAt_measurable_right (H n)
  have hbump_meas : ∀ u : X, Measurable (fun p : X => bumpPhi (lambertAt (H n) p u / (L : ℂ))) := fun u =>
    bumpPhi_continuous.measurable.comp ((hlat_meas u).div_const (L : ℂ))
  have hbump_int_prob : ∀ (F : X → ℝ), Measurable F → (∃ B, ∀ p, |F p| ≤ B) → Integrable F s2Prob :=
    fun F hFm ⟨B, hB⟩ => by
      have := isProbabilityMeasure_s2Prob
      exact (integrable_const (max B 0)).mono' hFm.aestronglyMeasurable
        (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact (hB p).trans (le_max_left _ _))
  have hlat_congr : ∀ u : X, sphere u → ∃ Uu : E3 ≃ₗᵢ[ℝ] E3,
      ∀ᵐ p ∂s2Prob, bumpPhi (lambertAt (H n) p u / (L : ℂ)) =
        bumpPhi (lambertC (H n) (ofE3 (Uu.symm (toE3 p))) / (L : ℂ)) := by
    intro u hu
    obtain ⟨Uu, hUu⟩ := exists_orth_map hu
    refine ⟨Uu, ?_⟩
    filter_upwards [s2Prob_ae_sphere, h_ae_gt u hu] with p hp hpu
    dsimp only [bumpPhi]; congr 2
    have h2 : -1 < (ofE3 (Uu.symm (toE3 p))) 2 := by
      have hd : inner ℝ e3E (Uu.symm (toE3 p)) = dot u p := by
        rw [← Uu.inner_map_map, hUu, Uu.apply_symm_apply, inner_toE3]
      rw [e3E, show Uu.symm (toE3 p) = toE3 (ofE3 (Uu.symm (toE3 p))) from rfl, inner_toE3] at hd
      have : (ofE3 (Uu.symm (toE3 p))) 2 = dot u p := by simpa [dot, e3, Fin.sum_univ_three] using hd
      rw [this, show dot u p = dot p u by simp [dot, mul_comm]]; exact hpu
    have hq_sph : sphere (ofE3 (Uu.symm (toE3 p))) := by
      unfold sphere
      rw [← norm_sq_toE3, toE3_ofE3, Uu.symm.norm_map, norm_sq_toE3]; exact hp
    have hn1 : ‖lambertAt (H n) p u‖ ^ 2 = (H n * chord p u) ^ 2 := lambertAt_norm_sq hHn_pos hp hu hpu
    have hn2 : ‖lambertC (H n) (ofE3 (Uu.symm (toE3 p)))‖ ^ 2 = (H n * chord e3 (ofE3 (Uu.symm (toE3 p)))) ^ 2 :=
      lambertC_norm_sq hHn_pos hq_sph h2
    have hch_eq : chord e3 (ofE3 (Uu.symm (toE3 p))) = chord p u := by
      rw [chord_eq_norm_toE3, chord_eq_norm_toE3, toE3_ofE3,
        show toE3 e3 = e3E from rfl, ← Uu.norm_map (e3E - Uu.symm (toE3 p)),
        map_sub, hUu, Uu.apply_symm_apply, norm_sub_rev]
    rw [hch_eq] at hn2
    have hnorm_eq : ‖lambertAt (H n) p u‖ = ‖lambertC (H n) (ofE3 (Uu.symm (toE3 p)))‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hn1.trans hn2.symm)
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le, hnorm_eq]
  have hlamC_meas : Measurable (fun p : X => lambertC (H n) p) := by
    have hm_re : Measurable (fun p : X => H n * (p 0 / Real.sqrt ((1 + p 2) / 2))) := by fun_prop
    have hm_im : Measurable (fun p : X => H n * (p 1 / Real.sqrt ((1 + p 2) / 2))) := by fun_prop
    have heq : (fun p : X => lambertC (H n) p) = fun p : X =>
        Complex.measurableEquivRealProd.symm
          (H n * (p 0 / Real.sqrt ((1 + p 2) / 2)), H n * (p 1 / Real.sqrt ((1 + p 2) / 2))) := by
      funext q; apply Complex.ext <;> simp [lambertC]
    exact heq ▸ Complex.measurableEquivRealProd.symm.measurable.comp (hm_re.prodMk hm_im)
  -- Bump averages centered at any u ∈ S^2
  have hbump_sq_at : ∀ u : X, sphere u →
      W * ∫ p : X, bumpPhi (lambertAt (H n) p u / (L : ℂ)) ^ 2 ∂s2Prob = 1 := by
    intro u hu
    obtain ⟨Uu, hae⟩ := hlat_congr u hu
    have h1 : ∫ p : X, bumpPhi (lambertAt (H n) p u / (L : ℂ)) ^ 2 ∂s2Prob =
        ∫ p : X, bumpPhi (lambertC (H n) p / (L : ℂ)) ^ 2 ∂s2Prob := by
      rw [integral_congr_ae (hae.mono fun p hp => by rw [hp])]
      have hmap := s2Prob_map_orth Uu.symm
      have hrm : Measurable (fun p : X => ofE3 (Uu.symm (toE3 p))) :=
        (EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
          (Uu.symm.continuous.comp (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous) |>.measurable
      have hm := integral_map (μ := s2Prob) (φ := fun p : X => ofE3 (Uu.symm (toE3 p)))
        (f := fun p : X => bumpPhi (lambertC (H n) p / (L : ℂ)) ^ 2) hrm.aemeasurable
        ((bumpPhi_continuous.measurable.comp (hlamC_meas.div_const (L : ℂ))).pow_const 2).aestronglyMeasurable
      rw [hmap] at hm; exact hm.symm
    rw [h1, s2Prob_bump_sq_avg hu hHn_pos hL hL_le]
    dsimp only [W]; field_simp [Real.pi_ne_zero, hHn_pos.ne', Aphi2_pos.ne', hL.ne']
  have hbump_avg_at : ∀ u : X, sphere u →
      W * ∫ p : X, bumpPhi (lambertAt (H n) p u / (L : ℂ)) ∂s2Prob = Aphi1 / Aphi2 := by
    intro u hu
    obtain ⟨Uu, hae⟩ := hlat_congr u hu
    rw [integral_congr_ae hae]
    have hmap := s2Prob_map_orth Uu.symm
    have hrm : Measurable (fun p : X => ofE3 (Uu.symm (toE3 p))) :=
      (EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
        (Uu.symm.continuous.comp (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous) |>.measurable
    have hm := integral_map (μ := s2Prob) (φ := fun p : X => ofE3 (Uu.symm (toE3 p)))
      (f := fun p : X => bumpPhi (lambertC (H n) p / (L : ℂ))) hrm.aemeasurable
      (bumpPhi_continuous.measurable.comp (hlamC_meas.div_const (L : ℂ))).aestronglyMeasurable
    rw [hmap] at hm; rw [← hm, s2Prob_bump_avg hHn_pos hL hL_le]
    dsimp only [W]; field_simp [Real.pi_ne_zero, hHn_pos.ne', Aphi2_pos.ne', hL.ne']
  -- Apply hf_pos pointwise at every p ∈ S^2, integrate over p, multiply by W!
  have hpos_int : 0 ≤ W * ∫ p : X,
      ((∑ i : Fin n, ∑ j : Fin n, bumpPhi (lambertAt (H n) p (x i) / (L : ℂ)) *
          bumpPhi (lambertAt (H n) p (x j) / (L : ℂ)) *
          f (lambertAt (H n) p (x i) - lambertAt (H n) p (x j))) -
        (2 / b) * (∑ i : Fin n, bumpPhi (lambertAt (H n) p (x i) / (L : ℂ)) *
          ∫ z : ℂ, f z * φL (lambertAt (H n) p (x i) - z)) +
        b⁻¹ ^ 2 * ∫ y : ℂ, φL y * ∫ z : ℂ, f z * φL (y - z)) ∂s2Prob :=
    mul_nonneg hW_pos.le (integral_nonneg fun p =>
      hf_pos (fun i => lambertAt (H n) p (x i)) (fun i => bumpPhi (lambertAt (H n) p (x i) / (L : ℂ))) hL)
  have hc_conv : Continuous (fun y : ℂ => ∫ z : ℂ, f z * φL (y - z)) :=
    continuous_of_dominated (bound := fun z => |f z|)
      (fun y => (hf_cont.mul (bumpPhi_continuous.comp ((continuous_const.sub continuous_id).div_const _))).aestronglyMeasurable)
      (fun y => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bumpPhi_nonneg _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (bumpPhi_le_one _))
      hf_int1.abs (ae_of_all _ fun z => continuous_const.mul (bumpPhi_continuous.comp ((continuous_id.sub continuous_const).div_const _)))
  have hconv_bd : ∀ y : ℂ, |∫ z : ℂ, f z * φL (y - z)| ≤ ∫ z : ℂ, |f z| := fun y =>
    abs_integral_le_integral_abs.trans (integral_mono
      (hf_int1.abs.mono' (hf_cont.mul (bumpPhi_continuous.comp ((continuous_const.sub continuous_id).div_const _))).abs.aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, abs_of_nonneg (bumpPhi_nonneg _)]
          exact mul_le_of_le_one_right (abs_nonneg _) (bumpPhi_le_one _)))
      hf_int1.abs fun z => by
        rw [abs_mul, abs_of_nonneg (bumpPhi_nonneg _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (bumpPhi_le_one _))
  -- Bound the continuous self-term using conv_bump_err and integral_scale_C
  have hcont_self : b⁻¹ ^ 2 * W * (∫ y : ℂ, φL y * ∫ z : ℂ, f z * φL (y - z)) ≤
      (n : ℝ) / b * (∫ z : ℂ, f z) +
        (1 / b) * (Aphi1 / Aphi2) * (48 * Real.pi / (L ^ 2 * v ^ 2)) * (n : ℝ) := by
    have hφL_int : Integrable φL :=
      (bumpPhi_integrable.comp_smul (inv_ne_zero hL.ne')).congr (ae_of_all _ fun y => by
        simp only [φL, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul])
    have hφL2_int : Integrable (fun y : ℂ => φL y ^ 2) :=
      (bumpPhi_sq_integrable.comp_smul (inv_ne_zero hL.ne')).congr (ae_of_all _ fun y => by
        simp only [φL, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul])
    have hle : (∫ y : ℂ, φL y * ∫ z : ℂ, f z * φL (y - z)) ≤
        (∫ z : ℂ, f z) * (Aphi2 * L ^ 2) + (48 * Real.pi / (L ^ 2 * v ^ 2)) * (Aphi1 * L ^ 2) := by
      calc _ ≤ ∫ y : ℂ, φL y * ((∫ z : ℂ, f z) * φL y + 48 * Real.pi / (L ^ 2 * v ^ 2)) := by
            refine integral_mono ?_ (((hφL2_int.const_mul (∫ z : ℂ, f z)).add
              (hφL_int.const_mul (48 * Real.pi / (L ^ 2 * v ^ 2)))).congr
              (ae_of_all _ fun y => by simp only [Pi.add_apply]; ring)) fun y => ?_
            · exact (hφL_int.const_mul (∫ z : ℂ, |f z|)).mono'
                (((bumpPhi_continuous.comp (continuous_id.div_const _)).mul hc_conv).aestronglyMeasurable)
                (ae_of_all _ fun y => by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bumpPhi_nonneg _), mul_comm]
                  exact mul_le_mul_of_nonneg_right (hconv_bd y) (bumpPhi_nonneg _))
            · have hc := (abs_le.mp (conv_bump_err hv_pos hL hf_rad hf_cont hf_int1 hf_int2 hf_mom y)).2
              exact mul_le_mul_of_nonneg_left (by linarith) (bumpPhi_nonneg _)
        _ = (∫ z : ℂ, f z) * (∫ y : ℂ, φL y ^ 2) + (48 * Real.pi / (L ^ 2 * v ^ 2)) * ∫ y : ℂ, φL y := by
            rw [show (fun y : ℂ => φL y * ((∫ z : ℂ, f z) * φL y + 48 * Real.pi / (L ^ 2 * v ^ 2))) =
              fun y => (∫ z : ℂ, f z) * φL y ^ 2 + (48 * Real.pi / (L ^ 2 * v ^ 2)) * φL y by ext; ring]
            have ha := integral_add (hφL2_int.const_mul (∫ z : ℂ, f z))
              (hφL_int.const_mul (48 * Real.pi / (L ^ 2 * v ^ 2)))
            rw [ha, integral_const_mul, integral_const_mul]
        _ = (∫ z : ℂ, f z) * (Aphi2 * L ^ 2) + (48 * Real.pi / (L ^ 2 * v ^ 2)) * (Aphi1 * L ^ 2) := by
            rw [show (∫ y : ℂ, φL y ^ 2) = L ^ 2 * Aphi2 from integral_scale_C bumpPhi_sq_integrable hL,
                show (∫ y : ℂ, φL y) = L ^ 2 * Aphi1 from integral_scale_C bumpPhi_integrable hL]; ring
    have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ b⁻¹ ^ 2 * W)
    rw [hW_eq] at this ⊢
    have hb : b ≠ 0 := b_pos.ne'
    have ha2 : Aphi2 ≠ 0 := Aphi2_pos.ne'
    field_simp [hb, ha2, hL.ne'] at this ⊢; linarith
  have hpair_int : ∀ i j : Fin n, Integrable (fun p : X =>
      bumpPhi (lambertAt (H n) p (x i) / (L : ℂ)) * bumpPhi (lambertAt (H n) p (x j) / (L : ℂ)) *
        f (lambertAt (H n) p (x i) - lambertAt (H n) p (x j))) s2Prob := fun i j =>
    hbump_int_prob _ (((hbump_meas (x i)).mul (hbump_meas (x j))).mul
      (hf_cont.measurable.comp ((hlat_meas (x i)).sub (hlat_meas (x j)))))
      ⟨max Bf 0, fun p => by
        rw [abs_mul, abs_mul, abs_of_nonneg (bumpPhi_nonneg _), abs_of_nonneg (bumpPhi_nonneg _)]
        have hfp := (hBf (lambertAt (H n) p (x i) - lambertAt (H n) p (x j))).trans (le_max_left Bf 0)
        have h12 : bumpPhi (lambertAt (H n) p (x i) / (L : ℂ)) *
            bumpPhi (lambertAt (H n) p (x j) / (L : ℂ)) ≤ 1 := by
          calc _ ≤ 1 * 1 := mul_le_mul (bumpPhi_le_one _) (bumpPhi_le_one _) (bumpPhi_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        calc _ ≤ 1 * max Bf 0 := mul_le_mul h12 hfp (abs_nonneg _) zero_le_one
          _ = max Bf 0 := one_mul _⟩
  have hmix_int : ∀ i : Fin n, Integrable (fun p : X =>
      bumpPhi (lambertAt (H n) p (x i) / (L : ℂ)) * ∫ z : ℂ, f z * φL (lambertAt (H n) p (x i) - z)) s2Prob := fun i =>
    hbump_int_prob _ ((hbump_meas (x i)).mul (hc_conv.measurable.comp (hlat_meas (x i))))
      ⟨∫ z : ℂ, |f z|, fun p => by
        rw [abs_mul, abs_of_nonneg (bumpPhi_nonneg _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (bumpPhi_le_one _)).trans (hconv_bd _)⟩
  -- Bound each mixed term and each discrete pair term
  have hmixed : ∀ i : Fin n,
      -(2 / b) * (W * ∫ p : X, bumpPhi (lambertAt (H n) p (x i) / (L : ℂ)) *
          (∫ z : ℂ, f z * φL (lambertAt (H n) p (x i) - z)) ∂s2Prob) ≤
      -(2 / b) * (∫ z : ℂ, f z) +
        (2 / b) * (Aphi1 / Aphi2) * (48 * Real.pi / (L ^ 2 * v ^ 2)) := fun i =>
    lambert_mixed_term_le hW_pos (hbump_meas (x i)) (hmix_int i)
      (conv_bump_err hv_pos hL hf_rad hf_cont hf_int1 hf_int2 hf_mom)
      (hbump_sq_at (x i) (hx.1.1 i)) (hbump_avg_at (x i) (hx.1.1 i))
  have hpair : ∀ i j : Fin n, i ≠ j →
      W * ∫ p : X, bumpPhi (lambertAt (H n) p (x i) / (L : ℂ)) *
          bumpPhi (lambertAt (H n) p (x j) / (L : ℂ)) *
          f (lambertAt (H n) p (x i) - lambertAt (H n) p (x j)) ∂s2Prob ≤
        Real.exp (-v * (H n * chord (x i) (x j)) ^ 2) +
          500000 * δ ^ 4 * Real.exp (-v * (H n * chord (x i) (x j)) ^ 2 / 4) :=
    fun i j hij => lambert_pair_term_le hHn_pos hv_pos hδ0 hδ1 hδ6 hf_le
      (hx.1.1 i) (hx.1.1 j) (fun he => hij (hx.1.2 he)) (hpair_int i j)
  -- Assemble LB5!
  have hdif_ge : Gsum x v - (n : ℝ) * Theta v ≤ difVal x v :=
    difVal_ge_Gsum_sub x hv_pos
  have hG_lb : -Cpt * H n ^ ((2 : ℝ) / 3) * v ^ (-(5 : ℝ) / 3) ≤ Gsum x v - (n : ℝ) * Theta v := by
    have hpair_sum_int : ∀ i : Fin n, Integrable (fun p : X => ∑ j : Fin n,
        bumpPhi (lambertAt (H n) p (x i) / (L : ℂ)) * bumpPhi (lambertAt (H n) p (x j) / (L : ℂ)) *
          f (lambertAt (H n) p (x i) - lambertAt (H n) p (x j))) s2Prob := fun i =>
      integrable_sum_s2 Finset.univ _ fun j _ => hpair_int i j
    have hsum_all_p : Integrable (fun p : X => ∑ i : Fin n, ∑ j : Fin n,
        bumpPhi (lambertAt (H n) p (x i) / (L : ℂ)) * bumpPhi (lambertAt (H n) p (x j) / (L : ℂ)) *
          f (lambertAt (H n) p (x i) - lambertAt (H n) p (x j))) s2Prob :=
      integrable_sum_s2 Finset.univ _ fun i _ => hpair_sum_int i
    have hmix_sum_int : Integrable (fun p : X => ∑ i : Fin n,
        bumpPhi (lambertAt (H n) p (x i) / (L : ℂ)) *
          ∫ z : ℂ, f z * φL (lambertAt (H n) p (x i) - z)) s2Prob :=
      integrable_sum_s2 Finset.univ _ fun i _ => hmix_int i
    have hpos_exp := s2_expand_pos hsum_all_p hmix_sum_int hpos_int
    rw [integral_sum_s2 Finset.univ _ (fun i _ => hpair_sum_int i),
      integral_sum_s2 Finset.univ _ (fun i _ => hmix_int i)] at hpos_exp
    have hp_ub := pair_sum_ub
      (fun i => hpack hv_pos hv_hi i)
      hpair_int
      (fun i => hbump_sq_at (x i) (hx.1.1 i))
      hpair
    have hmix_ub : -(2 / b) * (W * ∑ i : Fin n, ∫ p : X,
        bumpPhi (lambertAt (H n) p (x i) / (L : ℂ)) *
          (∫ z : ℂ, f z * φL (lambertAt (H n) p (x i) - z)) ∂s2Prob) ≤
        -(2 / b) * (n : ℝ) * (∫ z : ℂ, f z) +
          (2 / b) * (Aphi1 / Aphi2) * (48 * Real.pi / (L ^ 2 * v ^ 2)) * (n : ℝ) := by
      have hm := mix_sum_ub hmixed
      have heq : (n : ℝ) * (-(2 / b) * ∫ z : ℂ, f z) = -(2 / b) * (n : ℝ) * ∫ z : ℂ, f z := by ring
      linarith only [hm, heq]
    have hself_rw : (48 * Real.pi / (L ^ 2 * v ^ 2)) = 48 * Real.pi * (δ ^ 4 / v) := by
      have : (L ^ 2 * v ^ 2)⁻¹ = δ ^ 4 / v := by
        simpa [zpow_neg, zpow_natCast, mul_inv, mul_comm] using hLH_eq
      rw [div_eq_mul_inv, this]
    have hstep : 0 ≤ Gsum x v - (n : ℝ) * Theta v +
        (500000 * Csp + (3 / b) * (Aphi1 / Aphi2) * (48 * Real.pi)) * ((n : ℝ) * (δ ^ 4 / v)) := by
      rw [hself_rw] at hcont_self hmix_ub
      have hlin : (n : ℝ) * (f 0 - 1) - (2 / b) * (n : ℝ) * (∫ z : ℂ, f z) + (n : ℝ) / b * (∫ z : ℂ, f z) =
          -(n : ℝ) * Theta v := by
        have := congrArg (fun t => (n : ℝ) * t) hf_lb6
        have hb : b ≠ 0 := b_pos.ne'
        field_simp [hb] at this ⊢; linarith only [this]
      have hW_dist : W * ((∑ a : Fin n, ∫ p : X, ∑ j : Fin n,
            bumpPhi (lambertAt (H n) p (x a) / (L : ℂ)) * bumpPhi (lambertAt (H n) p (x j) / (L : ℂ)) *
              f (lambertAt (H n) p (x a) - lambertAt (H n) p (x j)) ∂s2Prob) -
          (2 / b) * (∑ a : Fin n, ∫ p : X, bumpPhi (lambertAt (H n) p (x a) / (L : ℂ)) *
            (∫ z : ℂ, f z * φL (lambertAt (H n) p (x a) - z)) ∂s2Prob) +
          b⁻¹ ^ 2 * ∫ y : ℂ, φL y * ∫ z : ℂ, f z * φL (y - z)) =
          (W * ∑ a : Fin n, ∫ p : X, ∑ j : Fin n,
            bumpPhi (lambertAt (H n) p (x a) / (L : ℂ)) * bumpPhi (lambertAt (H n) p (x j) / (L : ℂ)) *
              f (lambertAt (H n) p (x a) - lambertAt (H n) p (x j)) ∂s2Prob) +
          (-(2 / b) * (W * ∑ a : Fin n, ∫ p : X, bumpPhi (lambertAt (H n) p (x a) / (L : ℂ)) *
            (∫ z : ℂ, f z * φL (lambertAt (H n) p (x a) - z)) ∂s2Prob)) +
          (b⁻¹ ^ 2 * W * ∫ y : ℂ, φL y * ∫ z : ℂ, f z * φL (y - z)) := by ring
      have herr_eq : 500000 * Csp * (n : ℝ) * (δ ^ 4 / v) +
          (2 / b) * (Aphi1 / Aphi2) * (48 * Real.pi * (δ ^ 4 / v)) * (n : ℝ) +
          (1 / b) * (Aphi1 / Aphi2) * (48 * Real.pi * (δ ^ 4 / v)) * (n : ℝ) =
          (500000 * Csp + (3 / b) * (Aphi1 / Aphi2) * (48 * Real.pi)) * ((n : ℝ) * (δ ^ 4 / v)) := by ring
      linarith only [hpos_exp, hW_dist, hp_ub, hmix_ub, hcont_self, hlin, herr_eq]
    rw [hpow_eq] at hstep
    dsimp only [Cpt]; linarith only [hstep]
  exact hG_lb.trans hdif_ge

/-- Main LB3 theorem: intermediate Gaussian integral lower bound (LB8). -/
lemma mid_integral_bound (haux : AuxProp) {s q Q V : ℝ}
    (hs1 : -2 < s) (hs2 : s ≤ 2) (hq : 0 < q) (_hQ : 0 < Q) (hV : 1 ≤ V) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ n ≥ N, ∀ x : Fin n → X, net q Q n x →
      -C * H n ^ ((2 : ℝ) / 3) * (Real.log (H n)) ^ ((5 : ℝ) / 3 - s / 2) ≤
        ∫ v in Set.Icc (1 / Real.log (H n)) V, difVal x v * v ^ (s / 2 - 1) := by
  obtain ⟨Csp, hCsp, hpack⟩ := sphere_packing_exp_sum hq (by linarith : 0 < V)
  let Cpt : ℝ := (4 * Real.pi / b) * (500000 * Csp + (3 / b) * (Aphi1 / Aphi2) * (48 * Real.pi))
  have hCpt : 0 < Cpt := by
    have := Aphi1_pos; have := Aphi2_pos; have := b_pos; positivity
  let Cfin : ℝ := Cpt * (3 / 2 : ℝ)
  have hCfin : 0 < Cfin := by positivity
  -- Choose N large enough that H n ≥ max (exp 1) (16^6) (since t / log t ≥ √t for t ≥ 16, H^2 / log H ≥ H ≥ 16^6!)
  let B0 : ℝ := max (Real.exp 1) ((16 : ℝ) ^ 6)
  let N : ℕ := max 2 (Nat.ceil (4 * Real.pi * B0 ^ 2 / b) + 1)
  refine ⟨Cfin, N, hCfin, fun n hn x hx => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : 0 < n := by omega
  have hHn_pos : 0 < H n := H_pos hn_pos
  have hHn_big : B0 ≤ H n := by
    have h1 : 4 * Real.pi * B0 ^ 2 / b ≤ (n : ℝ) := by
      have hc := Nat.le_ceil (4 * Real.pi * B0 ^ 2 / b)
      have hNge : Nat.ceil (4 * Real.pi * B0 ^ 2 / b) + 1 ≤ n := le_trans (le_max_right _ _) hn
      have h2 : (Nat.ceil (4 * Real.pi * B0 ^ 2 / b) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : _ ≤ n)
      linarith
    have h2 : B0 ^ 2 ≤ H n ^ 2 := by
      rw [H_sq n, le_div_iff₀ (by positivity : 0 < 4 * Real.pi)]
      rw [div_le_iff₀ b_pos] at h1; linarith
    nlinarith [le_max_left (Real.exp 1) ((16 : ℝ) ^ 6), Real.exp_pos 1]
  have hlog_ge1 : 1 ≤ Real.log (H n) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (H n) := Real.log_le_log (Real.exp_pos 1) (le_trans (le_max_left _ _) hHn_big)
  have hlog_pos : 0 < Real.log (H n) := by linarith
  have hlog_le_H : Real.log (H n) ≤ H n := by
    have := Real.log_le_sub_one_of_pos hHn_pos; linarith
  have h16 : (16 : ℝ) ^ 6 ≤ H n := le_trans (le_max_right _ _) hHn_big
  -- Step 1: Pointwise lower bound LB5 for every v ∈ [1 / log (H n), V]
  have hpt : ∀ v ∈ Set.Icc (1 / Real.log (H n)) V,
      -Cpt * H n ^ ((2 : ℝ) / 3) * v ^ (-(5 : ℝ) / 3) ≤ difVal x v :=
    mid_pointwise_lb5 haux hx hn_pos hHn_pos hlog_pos hlog_le_H h16
      (fun hv hv' i => hpack hx.1.1 hx.2.1 hv hv' i) hCsp
  -- Step 2: Integrate v ^ (s/2 - 8/3) over [1 / log (H n), V] ≤ (3/2) * (log (H n)) ^ (5/3 - s/2)!
  have hlo_le : 1 / Real.log (H n) ≤ V := by
    calc 1 / Real.log (H n) ≤ 1 := div_le_one_of_le₀ hlog_ge1 hlog_pos.le
      _ ≤ V := hV
  have hα_pos : 0 < (5 : ℝ) / 3 - s / 2 := by linarith only [hs2]
  have hα_ge : (2 : ℝ) / 3 ≤ (5 : ℝ) / 3 - s / 2 := by linarith only [hs2]
  have hint_pow : IntegrableOn (fun v : ℝ => v ^ (s / 2 - 8 / 3)) (Set.Icc (1 / Real.log (H n)) V) :=
    ((continuousOn_id.rpow_const fun v (hv : v ∈ Set.Icc (1 / Real.log (H n)) V) =>
        Or.inl (lt_of_lt_of_le (div_pos one_pos hlog_pos) hv.1).ne')
      |>.integrableOn_compact isCompact_Icc)
  have hint_d : IntegrableOn (fun v : ℝ => difVal x v * v ^ (s / 2 - 1)) (Set.Icc (1 / Real.log (H n)) V) :=
    (difVal_integrableOn hx.1 hn_pos hs1 hs2).mono_set fun v hv =>
      lt_of_lt_of_le (div_pos one_pos hlog_pos) hv.1
  calc -Cfin * H n ^ ((2 : ℝ) / 3) * (Real.log (H n)) ^ ((5 : ℝ) / 3 - s / 2)
      ≤ -Cpt * H n ^ ((2 : ℝ) / 3) * ((Real.log (H n)) ^ ((5 : ℝ) / 3 - s / 2) / ((5 : ℝ) / 3 - s / 2)) := by
        have h1 : 1 / ((5 : ℝ) / 3 - s / 2) ≤ (3 / 2 : ℝ) := by
          rw [div_le_iff₀ hα_pos]; linarith
        have hpos : 0 ≤ Cpt * H n ^ ((2 : ℝ) / 3) * (Real.log (H n)) ^ ((5 : ℝ) / 3 - s / 2) := by positivity
        have h2 := mul_le_mul_of_nonneg_left h1 hpos
        dsimp only [Cfin]
        linarith only [h2, show Cpt * H n ^ ((2 : ℝ) / 3) * (Real.log (H n)) ^ ((5 : ℝ) / 3 - s / 2) * (1 / ((5 : ℝ) / 3 - s / 2)) =
            Cpt * H n ^ ((2 : ℝ) / 3) * ((Real.log (H n)) ^ ((5 : ℝ) / 3 - s / 2) / ((5 : ℝ) / 3 - s / 2)) by ring,
          show Cpt * H n ^ ((2 : ℝ) / 3) * (Real.log (H n)) ^ ((5 : ℝ) / 3 - s / 2) * (3 / 2) =
            Cpt * (3 / 2) * H n ^ ((2 : ℝ) / 3) * (Real.log (H n)) ^ ((5 : ℝ) / 3 - s / 2) by ring]
    _ ≤ -Cpt * H n ^ ((2 : ℝ) / 3) * ∫ v in Set.Icc (1 / Real.log (H n)) V, v ^ (s / 2 - 8 / 3) := by
        refine mul_le_mul_of_nonpos_left ?_ (by nlinarith [hCpt, Real.rpow_pos_of_pos hHn_pos ((2 : ℝ) / 3)])
        have hIoi := integral_Ioi_rpow_of_lt (a := s / 2 - 8 / 3) (by linarith) (div_pos one_pos hlog_pos)
        have hval : -(1 / Real.log (H n)) ^ (s / 2 - 8 / 3 + 1) / (s / 2 - 8 / 3 + 1) =
            (Real.log (H n)) ^ ((5 : ℝ) / 3 - s / 2) / ((5 : ℝ) / 3 - s / 2) := by
          rw [show s / 2 - 8 / 3 + 1 = -((5 : ℝ) / 3 - s / 2) by ring,
            one_div, Real.inv_rpow hlog_pos.le, Real.rpow_neg hlog_pos.le, inv_inv, div_neg, neg_div, neg_neg]
        rw [hval] at hIoi
        calc ∫ v in Set.Icc (1 / Real.log (H n)) V, v ^ (s / 2 - 8 / 3)
            ≤ ∫ v in Set.Ioi (1 / Real.log (H n)), v ^ (s / 2 - 8 / 3) := by
              rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
              exact setIntegral_mono_set
                (integrableOn_Ioi_rpow_of_lt (by linarith) (div_pos one_pos hlog_pos))
                (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv =>
                  Real.rpow_nonneg (lt_trans (div_pos one_pos hlog_pos) hv).le _)
                (Eventually.of_forall fun v hv => hv.1)
          _ = _ := hIoi
    _ = ∫ v in Set.Icc (1 / Real.log (H n)) V, -Cpt * H n ^ ((2 : ℝ) / 3) * v ^ (s / 2 - 8 / 3) :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ v in Set.Icc (1 / Real.log (H n)) V, difVal x v * v ^ (s / 2 - 1) :=
        setIntegral_mono_on (hint_pow.const_mul _) hint_d measurableSet_Icc fun v hv => by
          have hvp : 0 < v := lt_of_lt_of_le (div_pos one_pos hlog_pos) hv.1
          have hmul := mul_le_mul_of_nonneg_right (hpt v hv) (Real.rpow_nonneg hvp.le (s / 2 - 1))
          have hpow : v ^ (-(5 : ℝ) / 3) * v ^ (s / 2 - 1) = v ^ (s / 2 - 8 / 3) := by
            rw [← Real.rpow_add hvp]; congr 1; ring
          linarith only [hmul, show -Cpt * H n ^ ((2 : ℝ) / 3) * v ^ (-(5 : ℝ) / 3) * v ^ (s / 2 - 1) =
            -Cpt * H n ^ ((2 : ℝ) / 3) * v ^ (s / 2 - 8 / 3) by rw [mul_assoc, hpow]]

end GeoSmoothMellin
