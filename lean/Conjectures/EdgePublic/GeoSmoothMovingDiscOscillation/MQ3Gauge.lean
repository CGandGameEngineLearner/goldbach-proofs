import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2Interior
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MQ3Fill

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy GeoFreeBdy.IntReg

/-- Radial gauge potential for a smooth scalar `B` on `ℂ`:
    `radA1 B w = -w.im * ∫ t in Ioc 0 1, t * B (t • w)`,
    `radA2 B w =  w.re * ∫ t in Ioc 0 1, t * B (t • w)`.
    Satisfies `dx (radA2 B) - dy (radA1 B) = B` everywhere and `|radA1 B|, |radA2 B| ≤ M/2`
    on `closedBall 0 1` whenever `|B| ≤ M` on `closedBall 0 1`. -/
noncomputable def radPhi (Bfn : ℂ → ℝ) (w : ℂ) : ℝ :=
  ∫ t in Set.Ioc (0 : ℝ) 1, t * Bfn ((t : ℝ) • w)

noncomputable def radA1 (Bfn : ℂ → ℝ) (w : ℂ) : ℝ := -w.im * radPhi Bfn w
noncomputable def radA2 (Bfn : ℂ → ℝ) (w : ℂ) : ℝ :=  w.re * radPhi Bfn w

lemma contDiff_radPhi {Bfn : ℂ → ℝ} (hB : ContDiff ℝ smTop Bfn) :
    ContDiff ℝ smTop (radPhi Bfn) :=
  contDiff_smTop_param_Ioc (F := fun p : ℂ × ℝ => p.2 * Bfn (p.2 • p.1))
    (contDiff_snd.mul (hB.comp (contDiff_snd.smul contDiff_fst)))

lemma contDiff_radA1 {Bfn : ℂ → ℝ} (hB : ContDiff ℝ smTop Bfn) :
    ContDiff ℝ smTop (radA1 Bfn) :=
  (Complex.imCLM.contDiff.neg).mul (contDiff_radPhi hB)

lemma contDiff_radA2 {Bfn : ℂ → ℝ} (hB : ContDiff ℝ smTop Bfn) :
    ContDiff ℝ smTop (radA2 Bfn) :=
  Complex.reCLM.contDiff.mul (contDiff_radPhi hB)

lemma radA_bound {Bfn : ℂ → ℝ} (hB : Continuous Bfn) {M : ℝ} (_hM : 0 ≤ M)
    (hBbd : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, |Bfn w| ≤ M)
    {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    |radA1 Bfn w| ≤ M / 2 ∧ |radA2 Bfn w| ≤ M / 2 := by
  have hwn : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw
  have hphi : |radPhi Bfn w| ≤ M / 2 := by
    have hI : IntegrableOn (fun t : ℝ => t * Bfn (t • w)) (Set.Ioc 0 1) :=
      ((continuous_id.mul (hB.comp (continuous_id.smul continuous_const))).continuousOn.integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hI2 : IntegrableOn (fun t : ℝ => t * M) (Set.Ioc 0 1) :=
      ((continuous_id.mul continuous_const).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    calc |∫ t in Set.Ioc (0 : ℝ) 1, t * Bfn (t • w)|
        ≤ ∫ t in Set.Ioc (0 : ℝ) 1, |t * Bfn (t • w)| := abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, t * M :=
          setIntegral_mono_on hI.abs hI2 measurableSet_Ioc fun t ht => by
            rw [abs_mul, abs_of_pos ht.1]
            have htw : t • w ∈ Metric.closedBall (0 : ℂ) 1 := by
              simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le]
              nlinarith only [ht.2, hwn, norm_nonneg w]
            exact mul_le_mul_of_nonneg_left (hBbd _ htw) ht.1.le
      _ = ∫ t in (0 : ℝ)..1, t * M := (intervalIntegral.integral_of_le (by norm_num)).symm
      _ = M / 2 := by
          rw [intervalIntegral.integral_mul_const, integral_id]; ring
  constructor
  · dsimp [radA1]; rw [abs_mul, abs_neg]
    have hi : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans hwn
    calc |w.im| * |radPhi Bfn w| ≤ 1 * (M / 2) := mul_le_mul hi hphi (abs_nonneg _) zero_le_one
      _ = M / 2 := one_mul _
  · dsimp [radA2]; rw [abs_mul]
    have hr : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans hwn
    calc |w.re| * |radPhi Bfn w| ≤ 1 * (M / 2) := mul_le_mul hr hphi (abs_nonneg _) zero_le_one
      _ = M / 2 := one_mul _

lemma radA_curl_eq {Bfn : ℂ → ℝ} (hB : ContDiff ℝ smTop Bfn) (w : ℂ) :
    dx (radA2 Bfn) w - dy (radA1 Bfn) w = Bfn w := by
  let F : ℂ × ℝ → ℝ := fun p => p.2 * Bfn (p.2 • p.1)
  have hF : ContDiff ℝ smTop F := contDiff_snd.mul (hB.comp (contDiff_snd.smul contDiff_fst))
  have hfd_phi := hasFDerivAt_param_Ioc hF w
  have hdx_phi : dx (radPhi Bfn) w = ∫ t in Set.Ioc (0 : ℝ) 1, t ^ 2 * dx Bfn (t • w) := by
    have h1 : dx (radPhi Bfn) w = ∫ t in Set.Ioc (0 : ℝ) 1, dx (fun z => F (z, t)) w := by
      rw [dx_eq_fderiv ((contDiff_radPhi hB).differentiable smTop_ne_zero w)]
      have hfe : fderiv ℝ (radPhi Bfn) w = _ := hfd_phi.fderiv
      rw [hfe]; simp
    rw [h1]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    have hl : HasDerivAt (fun s : ℝ => t • (w + (s : ℂ))) (t • (1 : ℂ)) 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add w).const_smul t
      exact this.congr_deriv (by simp)
    have hfat : HasFDerivAt Bfn (fderiv ℝ Bfn (t • w)) (t • (w + ((0 : ℝ) : ℂ))) := by
      simpa only [Complex.ofReal_zero, add_zero] using (hB.differentiable smTop_ne_zero (t • w)).hasFDerivAt
    have hd : HasDerivAt (fun s : ℝ => F (w + (s : ℂ), t)) (t * fderiv ℝ Bfn (t • w) (t • (1 : ℂ))) 0 :=
      (hfat.comp_hasDerivAt (0 : ℝ) hl).const_mul t
    change deriv (fun s : ℝ => F (w + (s : ℂ), t)) 0 = t ^ 2 * dx Bfn (t • w)
    rw [hd.deriv, map_smul, ← dx_eq_fderiv (hB.differentiable smTop_ne_zero (t • w)), smul_eq_mul]; ring
  have hdy_phi : dy (radPhi Bfn) w = ∫ t in Set.Ioc (0 : ℝ) 1, t ^ 2 * dy Bfn (t • w) := by
    have h1 : dy (radPhi Bfn) w = ∫ t in Set.Ioc (0 : ℝ) 1, dy (fun z => F (z, t)) w := by
      rw [dy_eq_fderiv ((contDiff_radPhi hB).differentiable smTop_ne_zero w)]
      have hfe : fderiv ℝ (radPhi Bfn) w = _ := hfd_phi.fderiv
      rw [hfe]; simp
    rw [h1]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    have hl : HasDerivAt (fun s : ℝ => t • (w + Complex.I * (s : ℂ))) (t • Complex.I) 0 := by
      have := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add w).const_smul t
      exact this.congr_deriv (by simp)
    have hfat : HasFDerivAt Bfn (fderiv ℝ Bfn (t • w)) (t • (w + Complex.I * ((0 : ℝ) : ℂ))) := by
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using (hB.differentiable smTop_ne_zero (t • w)).hasFDerivAt
    have hd : HasDerivAt (fun s : ℝ => F (w + Complex.I * (s : ℂ), t)) (t * fderiv ℝ Bfn (t • w) (t • Complex.I)) 0 :=
      (hfat.comp_hasDerivAt (0 : ℝ) hl).const_mul t
    change deriv (fun s : ℝ => F (w + Complex.I * (s : ℂ), t)) 0 = t ^ 2 * dy Bfn (t • w)
    rw [hd.deriv, map_smul, ← dy_eq_fderiv (hB.differentiable smTop_ne_zero (t • w)), smul_eq_mul]; ring
  have hdx_A2 : dx (radA2 Bfn) w = radPhi Bfn w + w.re * dx (radPhi Bfn) w := by
    have h1 : HasDerivAt (fun s : ℝ => (w + (s : ℂ)).re) 1 0 :=
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_add w.re : HasDerivAt (fun s : ℝ => w.re + s) 1 0).congr_of_eventuallyEq
        (Eventually.of_forall fun s => by simp)
    have h2 : HasDerivAt (fun s : ℝ => radPhi Bfn (w + (s : ℂ))) (dx (radPhi Bfn) w) 0 :=
      (hasDerivAt_x_comp ((contDiff_radPhi hB).differentiable smTop_ne_zero w)).congr_deriv
        (dx_eq_fderiv ((contDiff_radPhi hB).differentiable smTop_ne_zero w)).symm
    change deriv (fun s : ℝ => (w + (s : ℂ)).re * radPhi Bfn (w + (s : ℂ))) 0 = _
    exact ((h1.mul h2).deriv).trans (by simp only [Complex.ofReal_zero, add_zero]; ring)
  have hdy_A1 : dy (radA1 Bfn) w = -radPhi Bfn w - w.im * dy (radPhi Bfn) w := by
    have h1 : HasDerivAt (fun s : ℝ => -(w + Complex.I * (s : ℂ)).im) (-1) 0 :=
      ((by simpa using (hasDerivAt_id (0 : ℝ)).const_add w.im : HasDerivAt (fun s : ℝ => w.im + s) 1 0).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun s => by simp)
    have h2 : HasDerivAt (fun s : ℝ => radPhi Bfn (w + Complex.I * (s : ℂ))) (dy (radPhi Bfn) w) 0 :=
      (hasDerivAt_y_comp ((contDiff_radPhi hB).differentiable smTop_ne_zero w)).congr_deriv
        (dy_eq_fderiv ((contDiff_radPhi hB).differentiable smTop_ne_zero w)).symm
    change deriv (fun s : ℝ => -(w + Complex.I * (s : ℂ)).im * radPhi Bfn (w + Complex.I * (s : ℂ))) 0 = _
    exact ((h1.mul h2).deriv).trans (by simp only [Complex.ofReal_zero, mul_zero, add_zero]; ring)
  rw [hdx_A2, hdy_A1, hdx_phi, hdy_phi]
  have hI1 : IntegrableOn (fun t : ℝ => t * Bfn (t • w)) (Set.Ioc 0 1) :=
    ((continuous_id.mul (hB.continuous.comp (continuous_id.smul continuous_const))).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hI2 : IntegrableOn (fun t : ℝ => t ^ 2 * dx Bfn (t • w)) (Set.Ioc 0 1) :=
    (((continuous_id.pow 2).mul ((contDiff_dx hB).continuous.comp (continuous_id.smul continuous_const))).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hI3 : IntegrableOn (fun t : ℝ => t ^ 2 * dy Bfn (t • w)) (Set.Ioc 0 1) :=
    (((continuous_id.pow 2).mul ((contDiff_dy hB).continuous.comp (continuous_id.smul continuous_const))).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hcomb : radPhi Bfn w + w.re * (∫ t in Set.Ioc (0 : ℝ) 1, t ^ 2 * dx Bfn (t • w)) -
      (-radPhi Bfn w - w.im * (∫ t in Set.Ioc (0 : ℝ) 1, t ^ 2 * dy Bfn (t • w))) =
      ∫ t in Set.Ioc (0 : ℝ) 1, (2 * t * Bfn (t • w) + t ^ 2 * (w.re * dx Bfn (t • w) + w.im * dy Bfn (t • w))) := by
    have hadd := integral_add (f := fun t : ℝ => 2 * t * Bfn (t • w))
      (g := fun t : ℝ => t ^ 2 * (w.re * dx Bfn (t • w) + w.im * dy Bfn (t • w)))
      (by simpa [mul_assoc] using hI1.const_mul 2)
      (by
        have ha : IntegrableOn (fun t : ℝ => w.re * (t ^ 2 * dx Bfn (t • w))) (Set.Ioc 0 1) := hI2.const_mul w.re
        have hb : IntegrableOn (fun t : ℝ => w.im * (t ^ 2 * dy Bfn (t • w))) (Set.Ioc 0 1) := hI3.const_mul w.im
        exact (ha.add hb).congr_fun (fun t _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioc)
    rw [show radPhi Bfn w = ∫ t in Set.Ioc (0 : ℝ) 1, t * Bfn (t • w) from rfl, hadd]
    have h1 : ∫ t in Set.Ioc (0 : ℝ) 1, 2 * t * Bfn (t • w) = 2 * ∫ t in Set.Ioc (0 : ℝ) 1, t * Bfn (t • w) := by
      rw [← integral_const_mul]; congr 1; ext t; ring
    have h2 : ∫ t in Set.Ioc (0 : ℝ) 1, t ^ 2 * (w.re * dx Bfn (t • w) + w.im * dy Bfn (t • w)) =
        w.re * (∫ t in Set.Ioc (0 : ℝ) 1, t ^ 2 * dx Bfn (t • w)) +
        w.im * (∫ t in Set.Ioc (0 : ℝ) 1, t ^ 2 * dy Bfn (t • w)) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hI2.const_mul w.re) (hI3.const_mul w.im)]
      congr 1; ext t; ring
    linarith only [h1, h2]
  rw [hcomb, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t ^ 2 * Bfn (t • w))
    (f' := fun t : ℝ => 2 * t * Bfn (t • w) + t ^ 2 * (w.re * dx Bfn (t • w) + w.im * dy Bfn (t • w)))
    (a := 0) (b := 1) (fun t _ => by
      have ht2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      have hBt : HasDerivAt (fun s : ℝ => Bfn (s • w)) (w.re * dx Bfn (t • w) + w.im * dy Bfn (t • w)) t := by
        have hs : HasDerivAt (fun s : ℝ => s • w) w t := by simpa using (hasDerivAt_id t).smul_const w
        have hcomp := (hB.differentiable smTop_ne_zero (t • w)).hasFDerivAt.comp_hasDerivAt t hs
        refine hcomp.congr_deriv ?_
        have hw_eq : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp [Complex.real_smul]
        rw [show fderiv ℝ Bfn (t • w) w = fderiv ℝ Bfn (t • w) (w.re • (1 : ℂ) + w.im • Complex.I) by congr 1]
        rw [map_add, map_smul, map_smul, ← dx_eq_fderiv (hB.differentiable smTop_ne_zero _),
            ← dy_eq_fderiv (hB.differentiable smTop_ne_zero _), smul_eq_mul, smul_eq_mul]
      exact (ht2.mul hBt).congr_deriv (by ring))
    ((((continuous_const.mul continuous_id).mul (hB.continuous.comp (continuous_id.smul continuous_const))).add
      ((continuous_id.pow 2).mul ((continuous_const.mul ((contDiff_dx hB).continuous.comp (continuous_id.smul continuous_const))).add
        (continuous_const.mul ((contDiff_dy hB).continuous.comp (continuous_id.smul continuous_const)))))).intervalIntegrable 0 1)
  simpa using hftc

end GeoMovingDisc
