import Mathlib
import Conjectures.EdgePublic.TothRemoteWindowsAverage.Limits
import Conjectures.EdgePublic.TothRemoteWindowsAverage.Windows

/-! ## Moving intervals, finite products and a common threshold -/

section
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Remote

theorem ravg_integral_sq_eq
    {W : Type*} [MeasurableSpace W] (ρ : Measure W) [IsProbabilityMeasure ρ]
    (f : unitInterval × W → ℝ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ 2) :
    ∫ w, (∫ u : unitInterval, f (u, w)) ^ 2 ∂ρ
      = ∫ p : unitInterval × unitInterval,
          ∫ w, f (p.1, w) * f (p.2, w) ∂ρ ∂(volume.prod volume) := by
  classical
  let μ : Measure unitInterval := volume
  have hrow_meas : ∀ w : W, Measurable (fun u : unitInterval => f (u, w)) := by
    intro w
    exact hf.comp (measurable_id.prodMk measurable_const)
  have hrow_int : ∀ w : W, Integrable (fun u : unitInterval => f (u, w)) μ := by
    intro w
    refine Integrable.of_bound (hrow_meas w).aestronglyMeasurable 2 ?_
    filter_upwards with u
    simpa [Real.norm_eq_abs] using hb (u, w)
  have hpt : ∀ w : W,
      (∫ u : unitInterval, f (u, w) ∂μ) ^ 2
        = ∫ v : unitInterval, ∫ u : unitInterval,
            f (u, w) * f (v, w) ∂μ ∂μ := by
    intro w
    calc
      (∫ u : unitInterval, f (u, w) ∂μ) ^ 2
          = (∫ u : unitInterval, f (u, w) ∂μ) *
              (∫ v : unitInterval, f (v, w) ∂μ) := by rw [pow_two]
      _ = ∫ v : unitInterval,
            (∫ u : unitInterval, f (u, w) ∂μ) * f (v, w) ∂μ := by
            rw [integral_const_mul]
      _ = ∫ v : unitInterval, ∫ u : unitInterval,
              f (u, w) * f (v, w) ∂μ ∂μ := by
            apply integral_congr_ae
            filter_upwards with v
            rw [integral_mul_const]
  have hEq1 :
      ∫ w, (∫ u : unitInterval, f (u, w) ∂μ) ^ 2 ∂ρ
        = ∫ w, ∫ v : unitInterval, ∫ u : unitInterval,
              f (u, w) * f (v, w) ∂μ ∂μ ∂ρ := by
    apply integral_congr_ae
    filter_upwards with w
    exact hpt w
  have hH_meas : Measurable (fun p : W × unitInterval =>
      ∫ u : unitInterval, f (u, p.1) * f (p.2, p.1) ∂μ) := by
    have h1 : Measurable (fun q : (W × unitInterval) × unitInterval =>
        (q.2, q.1.1)) :=
      measurable_snd.prodMk (measurable_fst.comp measurable_fst)
    have h2 : Measurable (fun q : (W × unitInterval) × unitInterval =>
        (q.1.2, q.1.1)) :=
      (measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)
    have hG : Measurable (fun q : (W × unitInterval) × unitInterval =>
        f (q.2, q.1.1) * f (q.1.2, q.1.1)) := (hf.comp h1).mul (hf.comp h2)
    exact hG.stronglyMeasurable.integral_prod_right'.measurable
  have hmul_bound : ∀ (x y : unitInterval × W),
      |f x * f y| ≤ (4 : ℝ) := by
    intro x y
    calc
      |f x * f y| = |f x| * |f y| := abs_mul (f x) (f y)
      _ ≤ 2 * 2 := mul_le_mul (hb x) (hb y) (abs_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have hH_int : Integrable (fun p : W × unitInterval =>
      ∫ u : unitInterval, f (u, p.1) * f (p.2, p.1) ∂μ) (ρ.prod μ) := by
    refine Integrable.of_bound hH_meas.aestronglyMeasurable 4 ?_
    filter_upwards with p
    have hprod_meas : Measurable (fun u : unitInterval =>
        f (u, p.1) * f (p.2, p.1)) :=
      (hrow_meas p.1).mul measurable_const
    have hprod_bound : ∀ u : unitInterval, |f (u, p.1) * f (p.2, p.1)| ≤ 4 := by
      intro u
      exact hmul_bound (u, p.1) (p.2, p.1)
    have hprod_int : Integrable (fun u : unitInterval =>
        f (u, p.1) * f (p.2, p.1)) μ :=
      Integrable.of_bound hprod_meas.aestronglyMeasurable 4
        (Eventually.of_forall fun u => by simpa [Real.norm_eq_abs] using hprod_bound u)
    calc
      ‖∫ u : unitInterval, f (u, p.1) * f (p.2, p.1) ∂μ‖
          ≤ ∫ u : unitInterval, ‖f (u, p.1) * f (p.2, p.1)‖ ∂μ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ u : unitInterval, (4 : ℝ) ∂μ :=
            integral_mono hprod_int.norm (integrable_const 4) (fun u => by
              simpa [Real.norm_eq_abs] using hprod_bound u)
      _ = 4 := by simp
  have hEq2 :
      ∫ w, ∫ v : unitInterval, ∫ u : unitInterval,
            f (u, w) * f (v, w) ∂μ ∂μ ∂ρ
        = ∫ v : unitInterval, ∫ w, ∫ u : unitInterval,
            f (u, w) * f (v, w) ∂μ ∂ρ ∂μ := by
    exact integral_integral_swap (μ := ρ) (ν := μ) hH_int
  have hEq3 : ∀ v : unitInterval,
      ∫ w, ∫ u : unitInterval, f (u, w) * f (v, w) ∂μ ∂ρ
        = ∫ u : unitInterval, ∫ w, f (u, w) * f (v, w) ∂ρ ∂μ := by
    intro v
    have h1 : Measurable (fun q : W × unitInterval =>
        (q.2, q.1)) :=
      measurable_snd.prodMk measurable_fst
    have h2 : Measurable (fun q : W × unitInterval =>
        (v, q.1)) :=
      measurable_const.prodMk measurable_fst
    have hF_meas : Measurable (fun q : W × unitInterval =>
        f (q.2, q.1) * f (v, q.1)) := (hf.comp h1).mul (hf.comp h2)
    have hF_bound : ∀ q : W × unitInterval,
        |f (q.2, q.1) * f (v, q.1)| ≤ 4 := by
      intro q
      exact hmul_bound (q.2, q.1) (v, q.1)
    have hF_int : Integrable (fun q : W × unitInterval =>
        f (q.2, q.1) * f (v, q.1)) (ρ.prod μ) :=
      Integrable.of_bound hF_meas.aestronglyMeasurable 4
        (Eventually.of_forall fun q => by
          simpa [Real.norm_eq_abs] using hF_bound q)
    exact integral_integral_swap (μ := ρ) (ν := μ) hF_int
  let A : unitInterval × unitInterval → ℝ := fun p =>
    ∫ w, f (p.1, w) * f (p.2, w) ∂ρ
  have hA_meas : Measurable A := by
    have h1 : Measurable (fun q : (unitInterval × unitInterval) × W =>
        (q.1.1, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have h2 : Measurable (fun q : (unitInterval × unitInterval) × W =>
        (q.1.2, q.2)) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have hG : Measurable (fun q : (unitInterval × unitInterval) × W =>
        f (q.1.1, q.2) * f (q.1.2, q.2)) := (hf.comp h1).mul (hf.comp h2)
    exact hG.stronglyMeasurable.integral_prod_right'.measurable
  have hA_bound : ∀ p : unitInterval × unitInterval, |A p| ≤ 4 := by
    intro p
    have h1 : Measurable (fun w : W => (p.1, w)) :=
      measurable_const.prodMk measurable_id
    have h2 : Measurable (fun w : W => (p.2, w)) :=
      measurable_const.prodMk measurable_id
    have hprod_meas : Measurable (fun w : W =>
        f (p.1, w) * f (p.2, w)) := (hf.comp h1).mul (hf.comp h2)
    have hprod_bound : ∀ w : W, |f (p.1, w) * f (p.2, w)| ≤ 4 := by
      intro w
      exact hmul_bound (p.1, w) (p.2, w)
    have hprod_int : Integrable (fun w : W =>
        f (p.1, w) * f (p.2, w)) ρ :=
      Integrable.of_bound hprod_meas.aestronglyMeasurable 4
        (Eventually.of_forall fun w => by
          simpa [Real.norm_eq_abs] using hprod_bound w)
    calc
      |A p| = |∫ w : W, f (p.1, w) * f (p.2, w) ∂ρ| := rfl
      _ ≤ ∫ w : W, |f (p.1, w) * f (p.2, w)| ∂ρ :=
            abs_integral_le_integral_abs
      _ ≤ ∫ w : W, (4 : ℝ) ∂ρ :=
            integral_mono hprod_int.abs (integrable_const 4) hprod_bound
      _ = 4 := by simp
  have hA_int : Integrable A (μ.prod μ) :=
    Integrable.of_bound hA_meas.aestronglyMeasurable 4
      (Eventually.of_forall fun p => by
        simpa [Real.norm_eq_abs] using hA_bound p)
  have hA_int' : Integrable (Function.uncurry (fun u v => A (u, v))) (μ.prod μ) := by
    unfold Function.uncurry
    exact hA_int
  calc
    ∫ w, (∫ u : unitInterval, f (u, w) ∂μ) ^ 2 ∂ρ
        = ∫ w, ∫ v : unitInterval, ∫ u : unitInterval,
            f (u, w) * f (v, w) ∂μ ∂μ ∂ρ := hEq1
    _ = ∫ v : unitInterval, ∫ w, ∫ u : unitInterval,
            f (u, w) * f (v, w) ∂μ ∂ρ ∂μ := hEq2
    _ = ∫ v : unitInterval, ∫ u : unitInterval,
            ∫ w, f (u, w) * f (v, w) ∂ρ ∂μ ∂μ := by
          apply integral_congr_ae
          filter_upwards with v
          exact hEq3 v
    _ = ∫ p : unitInterval × unitInterval,
            ∫ w, f (p.1, w) * f (p.2, w) ∂ρ ∂(μ.prod μ) := by
          rw [integral_prod A hA_int, integral_integral_swap hA_int']

lemma ravg_pair_measurable
    {W : Type*} [MeasurableSpace W] (ρ : Measure W) [IsProbabilityMeasure ρ]
    (f : unitInterval × W → ℝ) (hf : Measurable f) :
    Measurable (fun p : unitInterval × unitInterval =>
      ∫ w, f (p.1, w) * f (p.2, w) ∂ρ) := by
  classical
  have h1 : Measurable (fun q : (unitInterval × unitInterval) × W =>
      (q.1.1, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable (fun q : (unitInterval × unitInterval) × W =>
      (q.1.2, q.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hG : Measurable (fun q : (unitInterval × unitInterval) × W =>
      f (q.1.1, q.2) * f (q.1.2, q.2)) := (hf.comp h1).mul (hf.comp h2)
  exact hG.stronglyMeasurable.integral_prod_right'.measurable

lemma ravg_pair_bound
    {W : Type*} [MeasurableSpace W] (ρ : Measure W) [IsProbabilityMeasure ρ]
    (f : unitInterval × W → ℝ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ 2) :
    ∀ p : unitInterval × unitInterval,
      |∫ w, f (p.1, w) * f (p.2, w) ∂ρ| ≤ 4 := by
  classical
  intro p
  have h1 : Measurable (fun w : W => (p.1, w)) :=
    measurable_const.prodMk measurable_id
  have h2 : Measurable (fun w : W => (p.2, w)) :=
    measurable_const.prodMk measurable_id
  have hprod_meas : Measurable (fun w : W =>
      f (p.1, w) * f (p.2, w)) := (hf.comp h1).mul (hf.comp h2)
  have hprod_bound : ∀ w : W, |f (p.1, w) * f (p.2, w)| ≤ 4 := by
    intro w
    calc
      |f (p.1, w) * f (p.2, w)| = |f (p.1, w)| * |f (p.2, w)| := abs_mul _ _
      _ ≤ 2 * 2 := mul_le_mul (hb (p.1, w)) (hb (p.2, w)) (abs_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have hprod_int : Integrable (fun w : W =>
      f (p.1, w) * f (p.2, w)) ρ :=
    Integrable.of_bound hprod_meas.aestronglyMeasurable 4
      (Eventually.of_forall fun w => by
        simpa [Real.norm_eq_abs] using hprod_bound w)
  calc
    |∫ w, f (p.1, w) * f (p.2, w) ∂ρ|
        ≤ ∫ w, |f (p.1, w) * f (p.2, w)| ∂ρ :=
          abs_integral_le_integral_abs
    _ ≤ ∫ w, (4 : ℝ) ∂ρ :=
          integral_mono hprod_int.abs (integrable_const 4) hprod_bound
    _ = 4 := by simp

theorem ravg_l2_limit
    {W : Type*} [MeasurableSpace W] (ρ : Measure W) [IsProbabilityMeasure ρ]
    (hist : ℕ → ℝ → MeasurableSpace W)
    (hhist : ∀ (l : ℕ) (a : ℝ), hist l a ≤ (inferInstance : MeasurableSpace W))
    (Z : ℕ → unitInterval × W → ℝ)
    (hZmeas : ∀ l, Measurable (Z l))
    (hZbound : ∀ (l : ℕ) (z : unitInterval × W), |Z l z| ≤ 2)
    (s : ℕ → unitInterval → ℝ)
    (hZhist : ∀ (l : ℕ) (u : unitInterval),
        @Measurable W ℝ (hist l (s l u)) inferInstance (fun w => Z l (u, w)))
    (hclose : ∀ (u v : unitInterval), (u : ℝ) < (v : ℝ) →
        Tendsto (fun l => ∫ w,
          |condExp (hist l (s l u)) ρ (fun w => Z l (v, w)) w| ∂ρ) atTop (nhds 0)) :
    Tendsto (fun l => ∫ w, (∫ u : unitInterval, Z l (u, w)) ^ 2 ∂ρ) atTop (nhds 0) := by
  classical
  let A : ℕ → unitInterval × unitInterval → ℝ := fun l p =>
    ∫ w, Z l (p.1, w) * Z l (p.2, w) ∂ρ
  have hA_meas : ∀ l, Measurable (A l) := by
    intro l
    simpa [A] using ravg_pair_measurable ρ (Z l) (hZmeas l)
  have hA_bound : ∀ (l : ℕ) (p : unitInterval × unitInterval), |A l p| ≤ 4 := by
    intro l
    simpa [A] using ravg_pair_bound ρ (Z l) (hZmeas l) (hZbound l)
  have hIdentity : ∀ l,
      (∫ w, (∫ u : unitInterval, Z l (u, w)) ^ 2 ∂ρ)
        = ∫ p, A l p ∂(volume.prod volume) := by
    intro l
    simpa [A] using ravg_integral_sq_eq ρ (Z l) (hZmeas l) (hZbound l)
  have hdiag_meas : MeasurableSet {p : unitInterval × unitInterval | p.1 = p.2} :=
    measurableSet_diagonal
  have hdiag_zero :
      (volume.prod volume) {p : unitInterval × unitInterval | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply hdiag_meas]
    have hpre : ∀ x : unitInterval,
        Prod.mk x ⁻¹' {p : unitInterval × unitInterval | p.1 = p.2} = {x} := by
      intro x
      ext y
      simp [eq_comm]
    simp [hpre]
  have hdiag_ae : ∀ᵐ p : unitInterval × unitInterval ∂(volume.prod volume), p.1 ≠ p.2 := by
    rw [ae_iff]
    simpa using hdiag_zero
  have hBound_lt : ∀ (l : ℕ) (u v : unitInterval), (u : ℝ) < (v : ℝ) →
      |A l (u, v)| ≤ 2 * ∫ w,
        |condExp (hist l (s l u)) ρ (fun w => Z l (v, w)) w| ∂ρ := by
    intro l u v huv
    have hm : hist l (s l u) ≤ (inferInstance : MeasurableSpace W) := hhist l (s l u)
    have hg_meas : Measurable (fun w : W => Z l (v, w)) :=
      (hZmeas l).comp (measurable_const.prodMk measurable_id)
    have hg_bound : ∀ w : W, |Z l (v, w)| ≤ 2 := fun w => hZbound l (v, w)
    have hg_int : Integrable (fun w : W => Z l (v, w)) ρ :=
      Integrable.of_bound hg_meas.aestronglyMeasurable 2
        (Eventually.of_forall fun w => by
          simpa [Real.norm_eq_abs] using hg_bound w)
    have hfu_meas : Measurable (fun w : W => Z l (u, w)) :=
      (hZmeas l).comp (measurable_const.prodMk measurable_id)
    have hfg_meas : Measurable (fun w : W => Z l (u, w) * Z l (v, w)) :=
      hfu_meas.mul hg_meas
    have hfg_bound : ∀ w : W, |Z l (u, w) * Z l (v, w)| ≤ 4 := by
      intro w
      calc
        |Z l (u, w) * Z l (v, w)| = |Z l (u, w)| * |Z l (v, w)| := abs_mul _ _
        _ ≤ 2 * 2 := mul_le_mul (hZbound l (u, w)) (hZbound l (v, w))
              (abs_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    have hfg_int : Integrable (fun w : W => Z l (u, w) * Z l (v, w)) ρ :=
      Integrable.of_bound hfg_meas.aestronglyMeasurable 4
        (Eventually.of_forall fun w => by
          simpa [Real.norm_eq_abs] using hfg_bound w)
    have hZhist_u : Measurable[hist l (s l u)] (fun w : W => Z l (u, w)) := hZhist l u
    have hpull := condExp_mul_of_aestronglyMeasurable_left (μ := ρ) (m := hist l (s l u))
      (f := fun w : W => Z l (u, w)) (g := fun w : W => Z l (v, w))
      hZhist_u.aestronglyMeasurable hfg_int hg_int
    have hInt1 : (∫ w, Z l (u, w) * Z l (v, w) ∂ρ)
        = ∫ w, Z l (u, w) * (condExp (hist l (s l u)) ρ (fun w : W => Z l (v, w))) w ∂ρ := by
      rw [← integral_condExp (μ := ρ) (m := hist l (s l u))
        (f := fun w : W => Z l (u, w) * Z l (v, w)) hm]
      exact integral_congr_ae hpull
    calc
      |A l (u, v)| = |∫ w, Z l (u, w) * Z l (v, w) ∂ρ| := rfl
      _ = |∫ w, Z l (u, w) * (condExp (hist l (s l u)) ρ (fun w : W => Z l (v, w))) w ∂ρ| := by
            rw [hInt1]
      _ ≤ ∫ w, |Z l (u, w) * (condExp (hist l (s l u)) ρ (fun w : W => Z l (v, w))) w| ∂ρ :=
            abs_integral_le_integral_abs
      _ ≤ ∫ w, 2 * |(condExp (hist l (s l u)) ρ (fun w : W => Z l (v, w))) w| ∂ρ := by
            apply integral_mono_of_nonneg (Eventually.of_forall fun w => abs_nonneg _)
            · exact (integrable_condExp (μ := ρ) (m := hist l (s l u))
                (f := fun w : W => Z l (v, w))).abs.const_mul 2
            · filter_upwards with w
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hZbound l (u, w)) (abs_nonneg _)
      _ = 2 * ∫ w, |(condExp (hist l (s l u)) ρ (fun w : W => Z l (v, w))) w| ∂ρ :=
            integral_const_mul _ _
  have hBound_gt : ∀ (l : ℕ) (u v : unitInterval), (v : ℝ) < (u : ℝ) →
      |A l (u, v)| ≤ 2 * ∫ w,
        |condExp (hist l (s l v)) ρ (fun w => Z l (u, w)) w| ∂ρ := by
    intro l u v huv
    have hsym : A l (u, v) = A l (v, u) := by
      apply integral_congr_ae
      filter_upwards with w
      exact mul_comm _ _
    rw [hsym]
    exact hBound_lt l v u huv
  have hA_point : ∀ᵐ p : unitInterval × unitInterval ∂(volume.prod volume),
      Tendsto (fun l => A l p) atTop (nhds 0) := by
    filter_upwards [hdiag_ae] with p hp
    rcases lt_trichotomy (p.1 : ℝ) (p.2 : ℝ) with hlt | heq | hgt
    · have hAbs : Tendsto (fun l => |A l (p.1, p.2)|) atTop (nhds 0) :=
        squeeze_zero (fun l => abs_nonneg _)
          (fun l => hBound_lt l p.1 p.2 hlt)
          (by simpa using (hclose p.1 p.2 hlt).const_mul 2)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [Real.norm_eq_abs] using hAbs
    · exact absurd (Subtype.ext heq) hp
    · have hAbs : Tendsto (fun l => |A l (p.1, p.2)|) atTop (nhds 0) :=
        squeeze_zero (fun l => abs_nonneg _)
          (fun l => hBound_gt l p.1 p.2 hgt)
          (by simpa using (hclose p.2 p.1 hgt).const_mul 2)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [Real.norm_eq_abs] using hAbs
  have hInt_lim : Tendsto (fun l => ∫ p, A l p ∂(volume.prod volume))
      atTop (nhds 0) := by
    have hmain := tendsto_integral_of_dominated_convergence
      (μ := volume.prod volume) (F := A) (f := fun _ => (0 : ℝ))
      (bound := fun _ => (4 : ℝ))
      (fun l => (hA_meas l).aestronglyMeasurable)
      (integrable_const 4)
      (fun l => Eventually.of_forall fun p => by
        simpa [Real.norm_eq_abs] using hA_bound l p)
      hA_point
    simpa using hmain
  have hfun : (fun l => (∫ p, A l p ∂(volume.prod volume)))
      = (fun l => ∫ w, (∫ u : unitInterval, Z l (u, w)) ^ 2 ∂ρ) := by
    funext l
    exact (hIdentity l).symm
  rw [hfun] at hInt_lim
  exact hInt_lim


lemma ravg_fill_tendsto
    (t : ℕ → ℝ) (β : ℝ) (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    (hconv : Tendsto (fun k => t (ψ k)) atTop (nhds β)) :
    Tendsto (fun l => if _h : ∃ k, ψ k = l then t l else β) atTop (nhds β) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hconv) ε hε
  refine ⟨ψ K, ?_⟩
  intro l hl
  by_cases hmem : ∃ k, ψ k = l
  · obtain ⟨k, rfl⟩ := hmem
    have hk : K ≤ k := by
      by_contra hk
      have hklt : k < K := Nat.lt_of_not_le hk
      have hlt : ψ k < ψ K := hψ hklt
      omega
    have hdist := hK k hk
    rw [dite_eq_left ⟨k, rfl⟩]
    exact hdist
  · rw [dite_eq_right hmem]
    simpa using hε

theorem ravg_moving_reduction
    (error : ℕ → ℝ → ℝ → ℝ)
    (D : ℕ → ℝ) (b M : ℝ)
    (hb : 0 < b) (hD : Tendsto D atTop atTop)
    (hlate : ∀ (s a : ℕ → ℝ), late b M s →
        (∀ l, 0 ≤ a l ∧ a l < s l) →
        Tendsto (fun l => D l * (s l - a l)) atTop atTop →
        Tendsto (fun l => error l (a l) (s l)) atTop (nhds 0))
    (c h : ℕ → ℝ) (p q : ℝ)
    (hbp : b < p) (hqM : q < M)
    (hpos : ∀ l, 0 < h l) (hpc : ∀ l, p ≤ c l)
    (hcq : ∀ l, c l + h l ≤ q)
    (hgap : Tendsto (fun l => D l * h l) atTop atTop) :
    ∀ (u v : unitInterval), (u : ℝ) < (v : ℝ) →
      Tendsto (fun l => error l (c l + h l * (u : ℝ)) (c l + h l * (v : ℝ)))
        atTop (nhds 0) := by
  classical
  intro u v huv
  let a : ℕ → ℝ := fun l => c l + h l * (u : ℝ)
  let s : ℕ → ℝ := fun l => c l + h l * (v : ℝ)
  change Tendsto (fun l => error l (a l) (s l)) atTop (nhds 0)
  by_contra hfail
  rw [Metric.tendsto_atTop'] at hfail
  push Not at hfail
  obtain ⟨ε, hε, hfreq⟩ := hfail
  have hfreq' : ∀ N : ℕ, ∃ n > N, ε ≤ |error n (a n) (s n)| := by
    intro N
    obtain ⟨n, hn, hdist⟩ := hfreq N
    refine ⟨n, hn, ?_⟩
    have hd : dist (error n (a n) (s n)) 0 = |error n (a n) (s n)| := by
      simp
    rwa [hd] at hdist
  obtain ⟨φ, hφ_mono, hφ_bad⟩ := Nat.exists_strictMono_subsequence
    (P := fun n => ε ≤ |error n (a n) (s n)|) hfreq'
  have hKcompact : IsCompact (Set.Icc p q ×ˢ Set.Icc (0 : ℝ) (q - p)) :=
    isCompact_Icc.prod isCompact_Icc
  have hxK : ∀ k : ℕ, (c (φ k), h (φ k)) ∈
      Set.Icc p q ×ˢ Set.Icc (0 : ℝ) (q - p) := by
    intro k
    simp only [Set.mem_prod, Set.mem_Icc]
    constructor
    · constructor
      · exact hpc (φ k)
      · linarith [hpos (φ k), hcq (φ k)]
    · constructor
      · exact le_of_lt (hpos (φ k))
      · linarith [hpc (φ k), hcq (φ k)]
  obtain ⟨⟨cstar, hstar⟩, haK, ψ, hψ_mono, hconv⟩ :=
    hKcompact.tendsto_subseq (x := fun k => (c (φ k), h (φ k))) hxK
  simp only [Set.mem_prod, Set.mem_Icc] at haK
  rcases haK with ⟨⟨hcstar_ge_p, hcstar_le_q⟩, ⟨hhstar_nonneg, hhstar_le_qp⟩⟩
  let φψ : ℕ → ℕ := fun k => φ (ψ k)
  have hφψ_mono : StrictMono φψ := hφ_mono.comp hψ_mono
  have hφψ_atTop : Tendsto φψ atTop atTop := hφψ_mono.tendsto_atTop
  have hconv_c : Tendsto (fun k => c (φψ k)) atTop (nhds cstar) := by
    simpa [φψ, Function.comp_def] using hconv.fst_nhds
  have hconv_h : Tendsto (fun k => h (φψ k)) atTop (nhds hstar) := by
    simpa [φψ, Function.comp_def] using hconv.snd_nhds
  have hconv_s : Tendsto (fun k => s (φψ k)) atTop
      (nhds (cstar + hstar * (v : ℝ))) := by
    have hsum := hconv_c.add (hconv_h.mul_const (v : ℝ))
    simpa [s] using hsum
  have hsum_le_q : cstar + hstar ≤ q := by
    have hsum_lim : Tendsto (fun k => c (φψ k) + h (φψ k)) atTop
        (nhds (cstar + hstar)) := hconv_c.add hconv_h
    exact le_of_tendsto hsum_lim
      (Eventually.of_forall fun k => hcq (φψ k))
  let beta : ℝ := cstar + hstar * (v : ℝ)
  have hbeta_gt_b : b < beta := by
    have h1 : b < cstar := lt_of_lt_of_le hbp hcstar_ge_p
    have h2 : 0 ≤ hstar * (v : ℝ) := mul_nonneg hhstar_nonneg v.2.1
    dsimp only [beta]
    linarith
  have hbeta_lt_M : beta < M := by
    have hv_le : (v : ℝ) ≤ 1 := v.2.2
    have hmul_le : hstar * (v : ℝ) ≤ hstar := by
      have := mul_le_mul_of_nonneg_left hv_le hhstar_nonneg
      simpa using this
    have hle : beta ≤ cstar + hstar := by
      dsimp only [beta]
      linarith
    linarith
  have hbeta_pos : 0 < beta := lt_trans hb hbeta_gt_b
  let s' : ℕ → ℝ := fun l =>
    if h : ∃ k, φψ k = l then s l else beta
  let a' : ℕ → ℝ := fun l =>
    if h : ∃ k, φψ k = l then a l else 0
  have hs'_tendsto : Tendsto s' atTop (nhds beta) :=
    ravg_fill_tendsto s beta φψ hφψ_mono hconv_s
  have hsa_ineq : ∀ l, 0 ≤ a' l ∧ a' l < s' l := by
    intro l
    by_cases hmem : ∃ k, φψ k = l
    · have ha_eq : a' l = a l := by
        dsimp only [a']
        rw [dite_eq_left hmem]
      have hs_eq : s' l = s l := by
        dsimp only [s']
        rw [dite_eq_left hmem]
      rw [ha_eq, hs_eq]
      constructor
      · have hcpos : 0 < c l := lt_of_lt_of_le (lt_trans hb hbp) (hpc l)
        have hhu : 0 ≤ h l * (u : ℝ) := mul_nonneg (le_of_lt (hpos l)) u.2.1
        dsimp only [a]
        linarith
      · have hh : h l * (u : ℝ) < h l * (v : ℝ) :=
          mul_lt_mul_of_pos_left huv (hpos l)
        dsimp only [a, s]
        linarith
    · have ha_eq : a' l = 0 := by
        dsimp only [a']
        rw [dite_eq_right hmem]
      have hs_eq : s' l = beta := by
        dsimp only [s']
        rw [dite_eq_right hmem]
      rw [ha_eq, hs_eq]
      exact ⟨le_refl 0, hbeta_pos⟩
  have hgap_sub : Tendsto (fun k => D (φψ k) * h (φψ k)) atTop atTop :=
    hgap.comp hφψ_atTop
  have hδpos : 0 < (v : ℝ) - (u : ℝ) := sub_pos.mpr huv
  have hgap_sub_δ : Tendsto (fun k =>
      (D (φψ k) * h (φψ k)) * ((v : ℝ) - (u : ℝ))) atTop atTop :=
    hgap_sub.atTop_mul_const hδpos
  have hgap_s' : Tendsto (fun l => D l * (s' l - a' l)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨N1, hN1⟩ := (tendsto_atTop_atTop.mp hD) (B / beta)
    obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp hgap_sub_δ) B
    refine ⟨max N1 (φψ K), ?_⟩
    intro l hl
    have hlN1 : N1 ≤ l := le_trans (le_max_left _ _) hl
    have hlφK : φψ K ≤ l := le_trans (le_max_right _ _) hl
    by_cases hmem : ∃ k, φψ k = l
    · obtain ⟨k, rfl⟩ := hmem
      have hk : K ≤ k := by
        by_contra hk
        have hklt : k < K := Nat.lt_of_not_le hk
        have hlt : φψ k < φψ K := hφψ_mono hklt
        omega
      have ha_eq : a' (φψ k) = a (φψ k) := by
        dsimp only [a']
        rw [dite_eq_left ⟨k, rfl⟩]
      have hs_eq : s' (φψ k) = s (φψ k) := by
        dsimp only [s']
        rw [dite_eq_left ⟨k, rfl⟩]
      have hgap_eq : D (φψ k) * (s' (φψ k) - a' (φψ k))
          = (D (φψ k) * h (φψ k)) * ((v : ℝ) - (u : ℝ)) := by
        rw [ha_eq, hs_eq]
        dsimp only [a, s]
        ring
      rw [hgap_eq]
      exact hK k hk
    · have ha_eq : a' l = 0 := by
        dsimp only [a']
        rw [dite_eq_right hmem]
      have hs_eq : s' l = beta := by
        dsimp only [s']
        rw [dite_eq_right hmem]
      have hDl : B / beta ≤ D l := hN1 l hlN1
      have hmul := mul_le_mul_of_nonneg_right hDl hbeta_pos.le
      have hleft : (B / beta) * beta = B :=
        div_mul_cancel₀ B (ne_of_gt hbeta_pos)
      rw [hleft] at hmul
      rw [ha_eq, hs_eq, sub_zero]
      exact hmul
  have hlate_s' : late b M s' := ⟨beta, hbeta_gt_b, hbeta_lt_M, hs'_tendsto⟩
  have herr_lim : Tendsto (fun l => error l (a' l) (s' l)) atTop (nhds 0) :=
    hlate s' a' hlate_s' hsa_ineq hgap_s'
  have ha'_eq_sub : ∀ k : ℕ, a' (φψ k) = a (φψ k) := by
    intro k
    dsimp only [a']
    rw [dite_eq_left ⟨k, rfl⟩]
  have hs'_eq_sub : ∀ k : ℕ, s' (φψ k) = s (φψ k) := by
    intro k
    dsimp only [s']
    rw [dite_eq_left ⟨k, rfl⟩]
  have hcomp : Tendsto (fun k => error (φψ k) (a' (φψ k)) (s' (φψ k)))
      atTop (nhds 0) := herr_lim.comp hφψ_atTop
  have hcongr : (fun k => error (φψ k) (a' (φψ k)) (s' (φψ k)))
      = (fun k => error (φψ k) (a (φψ k)) (s (φψ k))) := by
    funext k
    rw [ha'_eq_sub k, hs'_eq_sub k]
  have hbad_lim : Tendsto (fun k => error (φψ k) (a (φψ k)) (s (φψ k)))
      atTop (nhds 0) := by
    rw [← hcongr]
    exact hcomp
  have hφψ_bad : ∀ k : ℕ, ε ≤ |error (φψ k) (a (φψ k)) (s (φψ k))| := by
    intro k
    exact hφ_bad (ψ k)
  obtain ⟨K2, hK2⟩ := (Metric.tendsto_atTop.mp hbad_lim) ε hε
  have hdist := hK2 K2 le_rfl
  have hd : dist (error (φψ K2) (a (φψ K2)) (s (φψ K2))) 0
      = |error (φψ K2) (a (φψ K2)) (s (φψ K2))| := by
    simp
  rw [hd] at hdist
  have hineq := hφψ_bad K2
  linarith

end Remote
end
end

section
open MeasureTheory Filter Topology Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel
open scoped Classical
noncomputable section
namespace Remote

lemma rprod_abs_integral_mul_sub_mean_le_condExp
    {W : Type} [instW : MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {m : MeasurableSpace W} (hm : m ≤ instW)
    {f H : W → ℝ} (hf : Integrable f ρ)
    (hHmeas : @Measurable W ℝ m inferInstance H)
    (hH : ∀ w, |H w| ≤ 1) :
    |∫ w, H w * (f w - ∫ y, f y ∂ρ) ∂ρ| ≤
      ∫ w, |condExp m ρ (fun z => f z - ∫ y, f y ∂ρ) w| ∂ρ := by
  set c : ℝ := ∫ y, f y ∂ρ
  have hf' : Integrable (fun z => f z - c) ρ := hf.sub (integrable_const c)
  have hHsm : StronglyMeasurable[m] H := hHmeas.stronglyMeasurable
  have hHamb : @Measurable W ℝ instW inferInstance H := hHmeas.mono hm le_rfl
  have hHae : @AEStronglyMeasurable W ℝ _ instW instW H ρ :=
    hHamb.aestronglyMeasurable (μ := ρ)
  have hHbd : ∀ᵐ w ∂ρ, ‖H w‖ ≤ (1 : ℝ) := by
    filter_upwards with w
    simpa [Real.norm_eq_abs] using hH w
  have hHf' : Integrable (fun w => H w * (f w - c)) ρ :=
    hf'.bdd_mul hHae hHbd
  have hpull : condExp m ρ (fun z => H z * (f z - c)) =ᵐ[ρ]
      fun w => H w * condExp m ρ (fun z => f z - c) w :=
    condExp_mul_of_stronglyMeasurable_left hHsm hHf' hf'
  have hEq : ∫ w, H w * (f w - c) ∂ρ =
      ∫ w, H w * condExp m ρ (fun z => f z - c) w ∂ρ := by
    calc
      ∫ w, H w * (f w - c) ∂ρ
          = ∫ w, condExp m ρ (fun z => H z * (f z - c)) w ∂ρ :=
              (integral_condExp (μ := ρ) (m := m) (f := fun z => H z * (f z - c)) hm).symm
      _ = ∫ w, H w * condExp m ρ (fun z => f z - c) w ∂ρ :=
              integral_congr_ae hpull
  rw [hEq]
  have hce_int : Integrable (fun w => condExp m ρ (fun z => f z - c) w) ρ :=
    integrable_condExp
  have hHce_int : Integrable (fun w => H w * condExp m ρ (fun z => f z - c) w) ρ :=
    hce_int.bdd_mul hHae hHbd
  calc
    |∫ w, H w * condExp m ρ (fun z => f z - c) w ∂ρ|
        ≤ ∫ w, |H w * condExp m ρ (fun z => f z - c) w| ∂ρ :=
            abs_integral_le_integral_abs
    _ ≤ ∫ w, |condExp m ρ (fun z => f z - c) w| ∂ρ := by
          apply integral_mono
          · exact hHce_int.abs
          · exact hce_int.abs
          · intro w
            dsimp only
            rw [abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (hH w)

lemma tendsto_integral_mul_sub_mean_of_condExp
    {W : Type} [instW : MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {d : ℕ} (A : ∀ l, Data d l W)
    (hhist : ∀ l a, (A l).hist a ≤ instW)
    (hobsmeas : ∀ l (s T : ℝ) (F : Test), 0 < T → JL T F →
      @Measurable W ℝ ((A l).hist (s + T / D d l)) inferInstance ((A l).obs s F))
    {s a : ℕ → ℝ} {T : ℝ} {F : Test}
    (hT : 0 < T) (hF : JL T F)
    (hdec : Tendsto (fun l => ∫ w, |condExp ((A l).hist (a l)) ρ
      (fun z => (A l).obs (s l) F z - ∫ y, (A l).obs (s l) F y ∂ρ) w| ∂ρ)
      atTop (nhds 0))
    (H : ℕ → W → ℝ)
    (hHbound : ∀ l w, |H l w| ≤ 1)
    (hHmeas : ∀ᶠ l in atTop, @Measurable W ℝ ((A l).hist (a l)) inferInstance (H l)) :
    Tendsto (fun l => ∫ w, H l w * ((A l).obs (s l) F w -
      ∫ y, (A l).obs (s l) F y ∂ρ) ∂ρ) atTop (nhds 0) := by
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp hHmeas
  have hρuniv : ρ.real Set.univ = 1 := by
    simp [MeasureTheory.measureReal_def]
  have hobs_le_one : ∀ l w, |(A l).obs (s l) F w| ≤ 1 := by
    intro l w
    exact hF.1 (fun r => (A l).now (s l + r / D d l) w)
  have hobs_int : ∀ l, Integrable ((A l).obs (s l) F) ρ := by
    intro l
    have hmeas : @Measurable W ℝ instW inferInstance ((A l).obs (s l) F) :=
      (hobsmeas l (s l) T F hT hF).mono (hhist l (s l + T / D d l)) le_rfl
    have hae : @AEStronglyMeasurable W ℝ _ instW instW ((A l).obs (s l) F) ρ :=
      hmeas.aestronglyMeasurable (μ := ρ)
    refine Integrable.of_bound hae 1 ?_
    filter_upwards with w
    simpa [Real.norm_eq_abs] using hobs_le_one l w
  let B : ℕ → ℝ := fun l => ∫ w, |condExp ((A l).hist (a l)) ρ
    (fun z => (A l).obs (s l) F z - ∫ y, (A l).obs (s l) F y ∂ρ) w| ∂ρ
  let Fseq : ℕ → ℝ := fun l => ∫ w, H l w * ((A l).obs (s l) F w -
    ∫ y, (A l).obs (s l) F y ∂ρ) ∂ρ
  have hbound : ∀ l, |Fseq l| ≤ (if l < L then (2 : ℝ) else B l) := by
    intro l
    by_cases hl : l < L
    · have hc_norm : ‖∫ w, (A l).obs (s l) F w ∂ρ‖ ≤ 1 * ρ.real Set.univ :=
        MeasureTheory.norm_integral_le_of_norm_le_const (μ := ρ)
          (f := fun w => (A l).obs (s l) F w) (C := 1)
          (Filter.Eventually.of_forall (fun w => by
            simpa [Real.norm_eq_abs] using hobs_le_one l w))
      have hc_le : |∫ w, (A l).obs (s l) F w ∂ρ| ≤ 1 := by
        have h' := hc_norm
        rw [one_mul, hρuniv, Real.norm_eq_abs] at h'
        exact h'
      have hpt : ∀ w, |H l w * ((A l).obs (s l) F w -
          ∫ y, (A l).obs (s l) F y ∂ρ)| ≤ 2 := by
        intro w
        have hsub : |(A l).obs (s l) F w - ∫ y, (A l).obs (s l) F y ∂ρ| ≤ 2 := by
          calc |(A l).obs (s l) F w - ∫ y, (A l).obs (s l) F y ∂ρ|
              ≤ |(A l).obs (s l) F w| + |∫ y, (A l).obs (s l) F y ∂ρ| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (hobs_le_one l w) hc_le
            _ = 2 := by norm_num
        calc |H l w * ((A l).obs (s l) F w - ∫ y, (A l).obs (s l) F y ∂ρ)|
            = |H l w| * |(A l).obs (s l) F w - ∫ y, (A l).obs (s l) F y ∂ρ| :=
                abs_mul _ _
          _ ≤ 1 * |(A l).obs (s l) F w - ∫ y, (A l).obs (s l) F y ∂ρ| :=
                mul_le_mul_of_nonneg_right (hHbound l w) (abs_nonneg _)
          _ = |(A l).obs (s l) F w - ∫ y, (A l).obs (s l) F y ∂ρ| := one_mul _
          _ ≤ 2 := hsub
      have hI := MeasureTheory.norm_integral_le_of_norm_le_const (μ := ρ)
        (f := fun w => H l w * ((A l).obs (s l) F w -
          ∫ y, (A l).obs (s l) F y ∂ρ)) (C := 2)
        (Filter.Eventually.of_forall (fun w => by
          simpa [Real.norm_eq_abs] using hpt w))
      have hI' : |Fseq l| ≤ 2 := by
        have h' := hI
        rw [hρuniv, mul_one, Real.norm_eq_abs] at h'
        simpa [Fseq] using h'
      simpa [hl] using hI'
    · have hmeas_l : @Measurable W ℝ ((A l).hist (a l)) inferInstance (H l) :=
        hL l (le_of_not_gt hl)
      have hb := rprod_abs_integral_mul_sub_mean_le_condExp (ρ := ρ)
        (m := (A l).hist (a l)) (hm := hhist l (a l))
        (f := (A l).obs (s l) F) (H := H l) (hf := hobs_int l)
        (hHmeas := hmeas_l) (hH := hHbound l)
      have h' : |Fseq l| ≤ B l := by
        simpa [Fseq, B] using hb
      simpa [hl] using h'
  have hg0 : Tendsto (fun l => if l < L then (2 : ℝ) else B l) atTop (nhds 0) := by
    have heq : (fun l => if l < L then (2 : ℝ) else B l) =ᶠ[atTop] B := by
      filter_upwards [Filter.eventually_ge_atTop L] with l hl
      simp [not_lt.mpr hl]
    exact Filter.Tendsto.congr' heq.symm hdec
  have habs : Tendsto (fun l => |Fseq l|) atTop (nhds 0) := by
    exact squeeze_zero (fun l => abs_nonneg (Fseq l)) (fun l => hbound l) hg0
  have hcomp : Tendsto (abs ∘ Fseq) atTop (nhds 0) := by
    simpa [Function.comp_def] using habs
  exact (tendsto_zero_iff_abs_tendsto_zero Fseq).mpr hcomp
lemma D_pos (d l : ℕ) (hd : 3 ≤ d) : 0 < D d l := by
  unfold D
  have hdpos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 3) hd)
  have hV : (0 : ℝ) < (TorusModel.V d l : ℕ) := by
    exact_mod_cast (TorusModel.V_pos d l)
  exact mul_pos hdpos hV

lemma prod_abs_le_one_of_abs_le_one {n : ℕ} {f : Fin n → ℝ}
    (h : ∀ i, |f i| ≤ 1) : |∏ i, f i| ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.prod_univ_castSucc, abs_mul]
      have hprod : |∏ i : Fin n, f i.castSucc| ≤ 1 :=
        ih (f := fun i => f i.castSucc) (fun i => h i.castSucc)
      have hlast : |f (Fin.last n)| ≤ 1 := h (Fin.last n)
      calc
        |∏ i : Fin n, f i.castSucc| * |f (Fin.last n)|
            ≤ 1 * |f (Fin.last n)| :=
                mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
        _ ≤ 1 := by
              rw [one_mul]
              exact hlast

lemma integrable_of_abs_le_one
    {W : Type} [instW : MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {f : W → ℝ} (hmeas : @Measurable W ℝ instW inferInstance f)
    (h : ∀ w, |f w| ≤ 1) : Integrable f ρ := by
  have hae : @AEStronglyMeasurable W ℝ _ instW instW f ρ :=
    hmeas.aestronglyMeasurable (μ := ρ)
  refine Integrable.of_bound hae 1 ?_
  filter_upwards with w
  simpa [Real.norm_eq_abs] using h w

lemma tendsto_mul_zero_of_bounded_of_tendsto_zero
    {α : Type} {l : Filter α} {u v : α → ℝ}
    (hv : Tendsto v l (nhds 0)) (hu : ∀ x, |u x| ≤ 1) :
    Tendsto (fun x => u x * v x) l (nhds 0) := by
  have hvabs : Tendsto (fun x => |v x|) l (nhds 0) :=
    (tendsto_zero_iff_abs_tendsto_zero v).mp hv
  have hsq : Tendsto (fun x => |u x * v x|) l (nhds 0) := by
    refine squeeze_zero (fun x => abs_nonneg _) (fun x => ?_) hvabs
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hu x)
  exact (tendsto_zero_iff_abs_tendsto_zero (fun x => u x * v x)).mpr (by
    simpa [Function.comp_def] using hsq)
theorem tendsto_integral_prod_sub_prod
    {W : Type} [instW : MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {d : ℕ} (hd : 3 ≤ d) {b M : ℝ} (hb : 1 < b) (_hbM : b < M)
    (A : ∀ l, Data d l W)
    (hhist : ∀ l a, (A l).hist a ≤ instW)
    (hmono : ∀ l, Monotone (fun a : ℝ => (A l).hist a))
    (hobsmeas : ∀ l (s T : ℝ) (F : Test), 0 < T → JL T F →
      @Measurable W ℝ ((A l).hist (s + T / D d l)) inferInstance ((A l).obs s F))
    (hdecay : ∀ s a : ℕ → ℝ, late b M s → (∀ l, 0 ≤ a l ∧ a l < s l) →
      Tendsto (fun l => D d l * (s l - a l)) atTop atTop →
      ∀ T : ℝ, 0 < T → ∀ F : Test, JL T F →
      Tendsto (fun l => ∫ w, |condExp ((A l).hist (a l)) ρ
        (fun z => (A l).obs (s l) F z - ∫ y, (A l).obs (s l) F y ∂ρ) w| ∂ρ)
        atTop (nhds 0)) :
    ∀ (k : ℕ) (s : Fin k → ℕ → ℝ) (T : Fin k → ℝ) (F : Fin k → Test),
      (∀ i, late b M (s i) ∧ 0 < T i ∧ JL (T i) (F i)) →
      (∀ i j, i < j → Tendsto (fun l => D d l * (s j l - s i l)) atTop atTop) →
      Tendsto (fun l => (∫ w, ∏ i, (A l).obs (s i l) (F i) w ∂ρ) -
        ∏ i, ∫ w, (A l).obs (s i l) (F i) w ∂ρ) atTop (nhds 0) := by
  intro k
  induction k with
  | zero =>
      intro s T F hdata hgap
      have hfun : (fun l : ℕ => (∫ w, ∏ i : Fin 0, (A l).obs (s i l) (F i) w ∂ρ) -
          ∏ i : Fin 0, ∫ w, (A l).obs (s i l) (F i) w ∂ρ) = fun _ => 0 := by
        funext l
        have hρuniv : ρ.real Set.univ = 1 := by
          simp [MeasureTheory.measureReal_def]
        simp [MeasureTheory.integral_const, hρuniv]
      rw [hfun]
      exact tendsto_const_nhds
  | succ k ih =>
      cases k with
      | zero =>
          intro s T F hdata hgap
          have hfun : (fun l : ℕ => (∫ w, ∏ i : Fin 1, (A l).obs (s i l) (F i) w ∂ρ) -
              ∏ i : Fin 1, ∫ w, (A l).obs (s i l) (F i) w ∂ρ) = fun _ => 0 := by
            funext l
            simp
          rw [hfun]
          exact tendsto_const_nhds
      | succ k' =>
          intro s T F hdata hgap
          let jlast : Fin (k' + 2) := Fin.last (k' + 1)
          let p : Fin (k' + 2) := (Fin.last k').castSucc
          have hTpos : ∀ i, 0 < T i := fun i => (hdata i).2.1
          have hJL : ∀ i, JL (T i) (F i) := fun i => (hdata i).2.2
          have hDpos : ∀ l, 0 < D d l := fun l => D_pos d l hd
          have hDne : ∀ l, D d l ≠ 0 := fun l => ne_of_gt (hDpos l)
          have hpj : p < jlast := by
            rw [Fin.lt_def]
            simp [p, jlast]
          have hgt1 : ∀ i : Fin (k' + 2), ∀ᶠ l in atTop, (1 : ℝ) < s i l := by
            intro i
            rcases (hdata i).1 with ⟨β, hbβ, hβM, hβt⟩
            exact hβt.eventually (isOpen_Ioi.mem_nhds (lt_trans hb hbβ))
          have hpair : ∀ i j : Fin (k' + 2), i < j →
              ∀ᶠ l in atTop, T i + T j + 1 < D d l * (s j l - s i l) := by
            intro i j hij
            have hC := Filter.tendsto_atTop.mp (hgap i j hij) (T i + T j + 2)
            exact hC.mono (fun l hl => by linarith)
          have h1 : ∀ᶠ l in atTop, ∀ i : Fin (k' + 2), (1 : ℝ) < s i l :=
            Filter.eventually_all.mpr hgt1
          have h2 : ∀ᶠ l in atTop, ∀ (i j : Fin (k' + 2)), i < j →
              T i + T j + 1 < D d l * (s j l - s i l) := by
            refine Filter.eventually_all.mpr ?_
            intro i
            refine Filter.eventually_all.mpr ?_
            intro j
            by_cases hij : i < j
            · simpa [hij] using hpair i j hij
            · simp [hij]
          have hev : ∀ᶠ l in atTop, (∀ i : Fin (k' + 2), (1 : ℝ) < s i l) ∧
              (∀ (i j : Fin (k' + 2)), i < j →
                T i + T j + 1 < D d l * (s j l - s i l)) := h1.and h2
          obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp hev
          let a : ℕ → ℝ := fun l => if l < L then 0 else s p l + T p / D d l
          let s' : ℕ → ℝ := fun l => if l < L then 1 else s jlast l
          have ha_valid : ∀ l, 0 ≤ a l ∧ a l < s' l := by
            intro l
            by_cases hl : l < L
            · have haeq : a l = 0 := by simp [a, hl]
              have hs'eq : s' l = 1 := by simp [s', hl]
              rw [haeq, hs'eq]
              norm_num
            · have hge : L ≤ l := le_of_not_gt hl
              have hlnot : ¬ l < L := not_lt.mpr hge
              have hord := hL l hge
              have hsp : (1 : ℝ) < s p l := hord.1 p
              have hTpdiv : 0 < T p / D d l := div_pos (hTpos p) (hDpos l)
              have hgt := hord.2 p jlast hpj
              have hsj : T p / D d l < s jlast l - s p l := by
                rw [div_lt_iff₀ (hDpos l)]
                nlinarith [hgt, hTpos jlast]
              have haeq : a l = s p l + T p / D d l := by simp [a, hlnot]
              have hs'eq : s' l = s jlast l := by simp [s', hlnot]
              rw [haeq, hs'eq]
              constructor <;> linarith
          have hs'_late : late b M s' := by
            rcases (hdata jlast).1 with ⟨β, hbβ, hβM, hβt⟩
            refine ⟨β, hbβ, hβM, ?_⟩
            refine Filter.Tendsto.congr' ?_ hβt
            filter_upwards [Filter.eventually_ge_atTop L] with l hl
            simp [s', not_lt.mpr hl]
          have hgap' : Tendsto (fun l => D d l * (s' l - a l)) atTop atTop := by
            have hg : Tendsto (fun l => D d l * (s jlast l - s p l) - T p)
                atTop atTop := by
              have hsum := (hgap p jlast hpj).atTop_add
                (tendsto_const_nhds (x := -T p))
              simpa [sub_eq_add_neg] using hsum
            refine Filter.Tendsto.congr' ?_ hg
            filter_upwards [Filter.eventually_ge_atTop L] with l hl
            have hlnot : ¬ l < L := not_lt.mpr hl
            have hs'eq : s' l = s jlast l := by simp [s', hlnot]
            have haeq : a l = s p l + T p / D d l := by simp [a, hlnot]
            have hcalc : D d l * (s' l - a l) =
                D d l * (s jlast l - s p l) - T p := by
              rw [hs'eq, haeq]
              field_simp [hDne l]
              ring
            exact hcalc.symm
          let H : ℕ → W → ℝ := fun l w => ∏ i : Fin (k' + 1),
            (A l).obs (s i.castSucc l) (F i.castSucc) w
          have hHbound : ∀ l w, |H l w| ≤ 1 := by
            intro l w
            have hfactor : ∀ i : Fin (k' + 1),
                |(A l).obs (s i.castSucc l) (F i.castSucc) w| ≤ 1 :=
              fun i => (hJL i.castSucc).1 _
            have h := prod_abs_le_one_of_abs_le_one
              (f := fun i : Fin (k' + 1) =>
                (A l).obs (s i.castSucc l) (F i.castSucc) w) hfactor
            simpa [H] using h
          have hHmeas : ∀ᶠ l in atTop,
              @Measurable W ℝ ((A l).hist (a l)) inferInstance (H l) := by
            filter_upwards [Filter.eventually_ge_atTop L] with l hl
            have hord := hL l hl
            have hlnot : ¬ l < L := not_lt.mpr hl
            have hprodmeas : @Measurable W ℝ ((A l).hist (a l)) inferInstance
                (fun w => ∏ i : Fin (k' + 1),
                  (A l).obs (s i.castSucc l) (F i.castSucc) w) := by
              apply Finset.measurable_prod
              intro i hi
              have hqle : i.castSucc ≤ p :=
                (Fin.castSucc_le_castSucc_iff).mpr (Fin.le_last i)
              have htime : s i.castSucc l + T i.castSucc / D d l ≤ a l := by
                by_cases hEq : i.castSucc = p
                · have haeq : a l = s p l + T p / D d l := by
                    simp [a, hlnot]
                  rw [haeq, hEq]
                · have hlt : i.castSucc < p := lt_of_le_of_ne hqle hEq
                  have hgt := hord.2 i.castSucc p hlt
                  have hdiv :
                      T i.castSucc / D d l < s p l - s i.castSucc l := by
                    rw [div_lt_iff₀ (hDpos l)]
                    nlinarith [hgt, hTpos p]
                  have hTpdiv : 0 < T p / D d l := div_pos (hTpos p) (hDpos l)
                  have haeq : a l = s p l + T p / D d l := by
                    simp [a, hlnot]
                  rw [haeq]
                  linarith
              have hmono_le := hmono l htime
              exact (hobsmeas l (s i.castSucc l) (T i.castSucc) (F i.castSucc)
                (hTpos i.castSucc) (hJL i.castSucc)).mono hmono_le le_rfl
            simpa [H] using hprodmeas
          have hdec' := hdecay s' a hs'_late ha_valid hgap' (T jlast)
            (hTpos jlast) (F jlast) (hJL jlast)
          have hterm_mod : Tendsto (fun l => ∫ w, H l w *
              ((A l).obs (s' l) (F jlast) w -
                ∫ y, (A l).obs (s' l) (F jlast) y ∂ρ) ∂ρ) atTop (nhds 0) :=
            tendsto_integral_mul_sub_mean_of_condExp (ρ := ρ) (d := d) A hhist
              hobsmeas (hTpos jlast) (hJL jlast) hdec' H hHbound hHmeas
          have hterm1 : Tendsto (fun l => ∫ w, H l w *
              ((A l).obs (s jlast l) (F jlast) w -
                ∫ y, (A l).obs (s jlast l) (F jlast) y ∂ρ) ∂ρ)
              atTop (nhds 0) := by
            refine Filter.Tendsto.congr' ?_ hterm_mod
            filter_upwards [Filter.eventually_ge_atTop L] with l hl
            have hs'eq : s' l = s jlast l := by simp [s', not_lt.mpr hl]
            simp [hs'eq]
          let mu : ℕ → ℝ := fun l =>
            ∫ y, (A l).obs (s jlast l) (F jlast) y ∂ρ
          let IP : ℕ → ℝ := fun l => ∫ w, H l w ∂ρ
          let Pprod : ℕ → ℝ := fun l => ∏ i : Fin (k' + 1),
            ∫ w, (A l).obs (s i.castSucc l) (F i.castSucc) w ∂ρ
          have hpref : Tendsto (fun l => IP l - Pprod l) atTop (nhds 0) := by
            have h := ih (fun i : Fin (k' + 1) => s i.castSucc)
              (fun i : Fin (k' + 1) => T i.castSucc)
              (fun i : Fin (k' + 1) => F i.castSucc)
              (fun i => hdata i.castSucc)
              (fun i j hij => hgap i.castSucc j.castSucc
                ((Fin.castSucc_lt_castSucc_iff).mpr hij))
            simpa [IP, Pprod, H] using h
          have hρuniv : ρ.real Set.univ = 1 := by
            simp [MeasureTheory.measureReal_def]
          have hmu_bound : ∀ l, |mu l| ≤ 1 := by
            intro l
            have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const
              (μ := ρ) (f := fun y => (A l).obs (s jlast l) (F jlast) y)
              (C := 1) (Filter.Eventually.of_forall (fun y => by
                have hle : |(A l).obs (s jlast l) (F jlast) y| ≤ 1 :=
                  (hJL jlast).1 _
                simpa [Real.norm_eq_abs] using hle))
            have h' := hnorm
            rw [one_mul, hρuniv, Real.norm_eq_abs] at h'
            simpa [mu] using h'
          have hterm2 : Tendsto (fun l => mu l * (IP l - Pprod l))
              atTop (nhds 0) :=
            tendsto_mul_zero_of_bounded_of_tendsto_zero hpref hmu_bound
          have hOlast_abs : ∀ l w,
              |(A l).obs (s jlast l) (F jlast) w| ≤ 1 := by
            intro l w
            exact (hJL jlast).1 _
          have hOlast_meas : ∀ l, @Measurable W ℝ instW inferInstance
              ((A l).obs (s jlast l) (F jlast)) := by
            intro l
            exact (hobsmeas l (s jlast l) (T jlast) (F jlast)
              (hTpos jlast) (hJL jlast)).mono
              (hhist l (s jlast l + T jlast / D d l)) le_rfl
          have hOlast_int : ∀ l,
              Integrable ((A l).obs (s jlast l) (F jlast)) ρ :=
            fun l => integrable_of_abs_le_one (hOlast_meas l) (hOlast_abs l)
          have hH_amb_meas : ∀ l, @Measurable W ℝ instW inferInstance (H l) := by
            intro l
            have hprod : @Measurable W ℝ instW inferInstance
                (fun w => ∏ i : Fin (k' + 1),
                  (A l).obs (s i.castSucc l) (F i.castSucc) w) := by
              apply Finset.measurable_prod
              intro i hi
              exact (hobsmeas l (s i.castSucc l) (T i.castSucc) (F i.castSucc)
                (hTpos i.castSucc) (hJL i.castSucc)).mono
                (hhist l (s i.castSucc l + T i.castSucc / D d l)) le_rfl
            simpa [H] using hprod
          have hH_int : ∀ l, Integrable (H l) ρ :=
            fun l => integrable_of_abs_le_one (hH_amb_meas l) (hHbound l)
          have hHO_meas : ∀ l, @Measurable W ℝ instW inferInstance
              (fun w => H l w * (A l).obs (s jlast l) (F jlast) w) :=
            fun l => (hH_amb_meas l).mul (hOlast_meas l)
          have hHO_bound : ∀ l w,
              |H l w * (A l).obs (s jlast l) (F jlast) w| ≤ 1 := by
            intro l w
            rw [abs_mul]
            have h1 := hHbound l w
            have h2 := hOlast_abs l w
            calc
              |H l w| * |(A l).obs (s jlast l) (F jlast) w|
                  ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
              _ = 1 := by norm_num
          have hHO_int : ∀ l, Integrable (fun w => H l w *
              (A l).obs (s jlast l) (F jlast) w) ρ :=
            fun l => integrable_of_abs_le_one (hHO_meas l) (hHO_bound l)
          have hpoint : ∀ l,
              (∫ w, ∏ i : Fin (k' + 2), (A l).obs (s i l) (F i) w ∂ρ) -
              (∏ i : Fin (k' + 2), ∫ w, (A l).obs (s i l) (F i) w ∂ρ)
              = (∫ w, H l w * ((A l).obs (s jlast l) (F jlast) w - mu l) ∂ρ)
                + mu l * (IP l - Pprod l) := by
            intro l
            have hI : ∫ w, ∏ i : Fin (k' + 2), (A l).obs (s i l) (F i) w ∂ρ
                = ∫ w, H l w * (A l).obs (s jlast l) (F jlast) w ∂ρ := by
              congr 1 with w
              rw [Fin.prod_univ_castSucc]
            have hP : ∏ i : Fin (k' + 2),
                ∫ w, (A l).obs (s i l) (F i) w ∂ρ = Pprod l * mu l := by
              rw [Fin.prod_univ_castSucc]
            rw [hI, hP]
            have hsubeq : (fun w => H l w *
                  ((A l).obs (s jlast l) (F jlast) w - mu l)) =
                (fun w => H l w * (A l).obs (s jlast l) (F jlast) w
                  - H l w * mu l) := by
              funext w
              ring
            rw [hsubeq, integral_sub (hHO_int l) ((hH_int l).mul_const (mu l)),
              integral_mul_const]
            simp [IP]
            ring
          have hterm1mu : Tendsto (fun l => ∫ w, H l w *
              ((A l).obs (s jlast l) (F jlast) w - mu l) ∂ρ)
              atTop (nhds 0) := by
            simpa [mu] using hterm1
          have hsum : Tendsto (fun l =>
              (∫ w, H l w * ((A l).obs (s jlast l) (F jlast) w - mu l) ∂ρ)
                + mu l * (IP l - Pprod l)) atTop (nhds 0) :=
            by simpa using hterm1mu.add hterm2
          refine Filter.Tendsto.congr' ?_ hsum
          filter_upwards with l
          exact (hpoint l).symm
end Remote
end
end

section
open MeasureTheory Filter Topology Finset
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5
open scoped Classical
noncomputable section
namespace Remote


theorem intervals {d : ℕ} (hd : 3 ≤ d) {b M : ℝ} (hb : 1 < b)
    {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {P : Θ → SeqR} {η : ℝ → ℝ} (A : ∀ l, Data d l W) (ht : ∀ l, Timed ρ (A l) M)
    (st : Stick ν P) (hm : LimitMass d b M η)
    (hpoint : ∀ s a : ℕ → ℝ, late b M s → (∀ l, 0 ≤ a l ∧ a l < s l) →
      Tendsto (fun l => D d l * (s l-a l)) atTop atTop →
      ∀ g : SeqR → ℝ, Continuous g → (∀ x, |g x| ≤ 1) →
        Tendsto (fun l => ∫ w, |condExp ((A l).hist (a l)) ρ (fun z =>
          g ((A l).now (s l) z)-pm ν P (η (s l)) g) w| ∂ρ) atTop (𝓝 0))
    (c h : ℕ → ℝ) (p q : ℝ) (hp : b < p) (hq : q < M)
    (hr : ∀ l, 0 < h l ∧ p ≤ c l ∧ c l + h l ≤ q)
    (hgap : Tendsto (fun l => (V d l:ℝ)*h l) atTop atTop)
    (g : SeqR → ℝ) (hc : Continuous g) (hg : ∀ x, |g x| ≤ 1) :
    let Z := fun l (z : unitInterval × W) =>
      let t := c l + h l * (z.1:ℝ)
      g ((A l).now t z.2) - pm ν P (η t) g
    (∀ l, Measurable (Z l)) ∧
    Tendsto (fun l => ∫ w, (∫ u : unitInterval, Z l (u,w))^2 ∂ρ) atTop (𝓝 0) := by
  intro Z
  let time := fun l (u : unitInterval) => c l + h l * (u:ℝ)
  have hbnd (l) (u : unitInterval) : b ≤ time l u ∧ time l u ≤ M := by
    obtain ⟨hh,hp',hq'⟩ := hr l
    have h0 := mul_nonneg hh.le u.2.1
    have h1 := mul_le_of_le_one_right hh.le u.2.2
    unfold time
    constructor <;> linarith
  have hz (l) : Measurable (Z l) := by
    have htime : Measurable (time l) := measurable_const.add (measurable_const.mul measurable_subtype_coe)
    have h1 := hc.measurable.comp ((ht l).joint.comp
      ((htime.comp (measurable_fst (β:=W))).prodMk measurable_snd))
    have h2 : Measurable (fun z : unitInterval × W => pm ν P (η (time l z.1)) g) :=
      (st.means (hm.meas htime (hbnd l)) hc.measurable).comp measurable_fst
    exact h1.sub h2
  have bound (l) (z : unitInterval × W) : |Z l z| ≤ 2 := by
    have hs : |pm ν P (η (time l z.1)) g| ≤ 1 := bd_int (ae_of_all _ fun _ => hg _)
    exact (abs_sub _ _).trans ((add_le_add (hg _) hs).trans_eq (by norm_num))
  have hzt (l) (u : unitInterval) : @Measurable W ℝ ((A l).hist (time l u)) _
      (fun w => Z l (u,w)) :=
    ((ht l).meas (time l u) (fun σ => g (ranks d l σ))).sub_const (pm ν P (η (time l u)) g)
  have hgD : Tendsto (fun l => D d l*h l) atTop atTop := by
    have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    simpa only [D,mul_assoc] using hgap.const_mul_atTop hd0
  let error := fun l a t => ∫ w, |condExp ((A l).hist a) ρ
    (fun z => g ((A l).now t z) - pm ν P (η t) g) w| ∂ρ
  have hv := ravg_moving_reduction error (D d) b M (zero_lt_one.trans hb) (rate_inf hd)
    (fun s a hs ha h => hpoint s a hs ha h g hc hg) c h p q hp hq
    (fun l => (hr l).1) (fun l => (hr l).2.1) (fun l => (hr l).2.2) hgD
  exact ⟨hz,ravg_l2_limit ρ (fun l => (A l).hist) (fun l => (ht l).sub) Z hz bound time hzt hv⟩

theorem params_base {d : ℕ} (hd : 3 ≤ d) : ∃ b : ℝ, 1 < b ∧ β₀_Q5 d ≤ b ∧
    ∀ M, b < M → Mixes d b M ∧ ∀ s, late b M s → Params d hd M s := by
  obtain ⟨b₁,h₁,v⟩ := mixing_base hd
  obtain ⟨b₂,h₂,p⟩ := exists_window_params_spec hd
  let b := max b₁ b₂
  have hb₁ : b₁ ≤ b := le_max_left ..
  have hb₂ : b₂ ≤ b := le_max_right ..
  have hb := h₁.trans_le hb₁
  refine ⟨b,hb,(by linarith : β₀_Q5 d ≤ b),?_⟩
  intro M hM
  constructor
  · rintro s a ⟨β,hβ,hβ',hs⟩ ha hgap
    exact v M (hb₁.trans_lt hM) ⟨β,hb₁.trans_lt hβ,hβ',hs⟩ ha hgap
  rintro s ⟨β,hβ,hβ',hs⟩
  have hx := hs.eventually (Ioo_mem_nhds hβ hβ')
  obtain ⟨B,c,N,hB,hc,_,hp⟩ := p (M:=M) (hb₂.trans_lt hM)
  refine ⟨hx.mono (fun _ h => (zero_lt_one.trans hb).le.trans h.1.le),
    hx.mono (fun _ h => h.2.le), B,c,hB,hc,?_⟩
  filter_upwards [hx,eventually_ge_atTop N] with l hl hn
  exact hp l _ hn (hb₂.trans hl.1.le) hl.2.le

end Remote
end
end
