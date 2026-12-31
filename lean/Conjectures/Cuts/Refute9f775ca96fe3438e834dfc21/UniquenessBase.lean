import Mathlib
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DomainAndBessel
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.RadialSolution
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DiskIBP
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrange
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrangeStrong
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.AnalyticExt
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.PhaseAndCoulomb
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreen
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreenBase
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreenPDE
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreenL2
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.ClearingOutBase
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.ClearingOut
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.UniquenessGrid

namespace SingleWellRefute

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff Classical

/-- Smooth C^1-to-C^2 extension of the radial background functions (F, C, G). -/
lemma radial_background_ext {K h : ℝ} (sol : RadialSol K h)
    (hK : (10 : ℝ) ^ 140 ≤ K) (hh : 0 < h) (hhK : h ^ 4 ≤ K) :
    ∃ (Fe Ge : ℝ → ℝ) (Ce : ℝ → ℝ),
      ContDiff ℝ 2 Fe ∧ ContDiff ℝ 2 Ge ∧ ContDiff ℝ 1 Ce ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Fe t = sol.F (projI t) ∧ Ge t = sol.G (projI t) ∧ Ce t = sol.C (projI t)) ∧
      (∀ t : ℝ, HasDerivAt Ge ((1 / 2 : ℝ) * (Fe t ^ 2 * Ce t)) t) ∧
      (∀ z ∈ unitDisk,
        dx (dx (fun w => Fe (w.re ^ 2 + w.im ^ 2))) z + dy (dy (fun w => Fe (w.re ^ 2 + w.im ^ 2))) z =
          ((z.re ^ 2 + z.im ^ 2) * Ce (z.re ^ 2 + z.im ^ 2) ^ 2 +
            K ^ 2 / 2 * (Fe (z.re ^ 2 + z.im ^ 2) ^ 2 - 1)) * Fe (z.re ^ 2 + z.im ^ 2)) ∧
      (∀ z ∈ frontier unitDisk,
        z.re * dx (fun w => Fe (w.re ^ 2 + w.im ^ 2)) z +
          z.im * dy (fun w => Fe (w.re ^ 2 + w.im ^ 2)) z = 0) ∧
      (∀ z ∈ unitDisk,
        dx (fun w => w.re * Ce (w.re ^ 2 + w.im ^ 2)) z -
          dy (fun w => -w.im * Ce (w.re ^ 2 + w.im ^ 2)) z = Ge (z.re ^ 2 + z.im ^ 2)) ∧
      (∀ z ∈ frontier unitDisk, Ge (z.re ^ 2 + z.im ^ 2) = h) ∧
      (∀ z₁ z₂ : ℂ,
        |(if ‖z₁‖ ≤ 1 then Ge (z₁.re ^ 2 + z₁.im ^ 2) - h else 0) -
          (if ‖z₂‖ ≤ 1 then Ge (z₂.re ^ 2 + z₂.im ^ 2) - h else 0)| ≤ (h / 2) * ‖z₁ - z₂‖) := by
  obtain ⟨hF'_c, hFd⟩ := radialSol_F_hasDerivWithinAt sol
  obtain ⟨hC'_c, hCd, hC_ode⟩ := radialSol_C_hasDerivWithinAt sol
  set F1 : ℝ → ℝ := extC1 (fun x => sol.F (projI x)) (radialF' sol)
  set Ce : ℝ → ℝ := extC1 (fun x => sol.C (projI x)) (radialC' sol)
  have hF1_cd : ContDiff ℝ 1 F1 := extC1_contDiff (sol.F.continuous.comp projI_cont) hF'_c hFd
  have hCe_cd : ContDiff ℝ 1 Ce := extC1_contDiff (sol.C.continuous.comp projI_cont) hC'_c hCd
  set q : ℝ → ℝ := fun x => (x * Ce x ^ 2 + K ^ 2 / 2 * (F1 x ^ 2 - 1)) * F1 x
  have hq_cd : ContDiff ℝ 1 q :=
    (((contDiff_id.mul (hCe_cd.pow 2)).add (contDiff_const.mul ((hF1_cd.pow 2).sub contDiff_const))).mul hF1_cd)
  have hq_d : ∀ x : ℝ, HasDerivAt q (deriv q x) x := fun x =>
    ((hq_cd.differentiable (by norm_num)).differentiableAt).hasDerivAt
  have hq'_c : Continuous (deriv q) := hq_cd.continuous_deriv (by norm_num)
  set rFn : ℝ → ℝ := fun t => (1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1, q (t * u)
  set rFn' : ℝ → ℝ := fun t => (1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1, u * deriv q (t * u)
  have hrFn'_c : Continuous rFn' :=
    continuous_const.mul (cont_param_int (f := fun t u => u * deriv q (t * u))
      (continuous_snd.mul (hq'_c.comp (continuous_fst.mul continuous_snd))))
  have hrFn_d : ∀ t : ℝ, HasDerivAt rFn (rFn' t) t := fun t => by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(|t| + 1)) (b := |t| + 1)).exists_bound_of_continuousOn hq'_c.continuousOn
    set M0 : ℝ := max M 0
    have hfin : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; simp⟩
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := ball t 1) (ball_mem_nhds t (by norm_num : (0 : ℝ) < 1))
      (F := fun x u => q (x * u)) (F' := fun x u => u * deriv q (x * u))
      (bound := fun _ => M0) (μ := volume.restrict (uIoc (0 : ℝ) 1))
      (Eventually.of_forall fun x => (hq_cd.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (((hq_cd.continuous.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact isCompact_uIcc).mono_set Ioc_subset_Icc_self)
      ((continuous_id.mul (hq'_c.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_uIoc).mono fun u hu x hx => by
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        have hxu : x * u ∈ Icc (-(|t| + 1)) (|t| + 1) := by
          have hx_bd : |x| ≤ |t| + 1 := by
            have := abs_sub_abs_le_abs_sub x t
            have hd : |x - t| < 1 := by simpa [Real.dist_eq] using hx
            linarith
          exact abs_le.1 (by rw [abs_mul, abs_of_pos hu.1]; exact (mul_le_of_le_one_right (abs_nonneg x) hu.2).trans hx_bd)
        have hqb : |deriv q (x * u)| ≤ M0 :=
          (by simpa [Real.norm_eq_abs] using hM (x * u) hxu : |deriv q (x * u)| ≤ M).trans (le_max_left _ _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans hqb)
      (integrable_const M0)
      (Eventually.of_forall fun u x _ => by
        have hlin : HasDerivAt (fun x => x * u) u x := by simpa using (hasDerivAt_id x).mul_const u
        exact ((hq_d (x * u)).comp x hlin).congr_deriv (mul_comm _ _))
    have hfn_eq : rFn = fun x => (1 / 4 : ℝ) * ∫ u in uIoc (0 : ℝ) 1, q (x * u) := by
      funext x; unfold rFn; rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [hfn_eq]
    refine (hres.2.const_mul (1 / 4 : ℝ)).congr_deriv ?_
    unfold rFn'; rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hrFn_cd : ContDiff ℝ 1 rFn := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun t => (hrFn_d t).differentiableAt, by rwa [show deriv rFn = rFn' from funext fun t => (hrFn_d t).deriv]⟩
  set Fe : ℝ → ℝ := fun t => sol.F ⟨0, ⟨le_refl _, by norm_num⟩⟩ + ∫ s in (0 : ℝ)..t, rFn s
  have hFe_d : ∀ t : ℝ, HasDerivAt Fe (rFn t) t := fun t =>
    ((intervalIntegral.integral_hasDerivAt_right (hrFn_cd.continuous.intervalIntegrable 0 t)
      (hrFn_cd.continuous.stronglyMeasurableAtFilter _ _) hrFn_cd.continuous.continuousAt).const_add _).congr_deriv (by ring)
  have hFe_cd : ContDiff ℝ 2 Fe := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨fun t => (hFe_d t).differentiableAt, fun h => by simp at h, by rwa [show deriv Fe = rFn from funext fun t => (hFe_d t).deriv]⟩
  have hFe_eq : ∀ t ∈ Icc (0 : ℝ) 1, Fe t = sol.F (projI t) := fun t ht => by
    have h1 := sol.F_eq (projI t); rw [projI_coe ht] at h1
    rw [h1]; unfold Fe; congr 1; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    have hsm : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    unfold rFn; congr 1; refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hsu := prod_mem_Icc hsm hu
    simp [q, F1, Ce, extC1_eq_on hsu]
  have hCe_eq : ∀ t ∈ Icc (0 : ℝ) 1, Ce t = sol.C (projI t) := fun t ht => extC1_eq_on ht
  set Ge : ℝ → ℝ := fun t => h - (1 / 2 : ℝ) * ∫ s in t..(1 : ℝ), Fe s ^ 2 * Ce s
  have hfc_cd : ContDiff ℝ 1 (fun s : ℝ => Fe s ^ 2 * Ce s) := ((hFe_cd.of_le (by norm_num)).pow 2).mul hCe_cd
  have hGe_d : ∀ t : ℝ, HasDerivAt Ge ((1 / 2 : ℝ) * (Fe t ^ 2 * Ce t)) t := fun t => by
    have hswap : Ge = fun x => h + (1 / 2 : ℝ) * ∫ s in (1 : ℝ)..x, Fe s ^ 2 * Ce s := by
      funext x; unfold Ge; rw [intervalIntegral.integral_symm 1 x]; ring
    rw [hswap]
    exact ((hasDerivAt_const t h).add ((intervalIntegral.integral_hasDerivAt_right
      (hfc_cd.continuous.intervalIntegrable 1 t)
      (hfc_cd.continuous.stronglyMeasurableAtFilter _ _) hfc_cd.continuous.continuousAt).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  have hGe_cd : ContDiff ℝ 2 Ge := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hGe_d t).differentiableAt, fun h => by simp at h, ?_⟩
    rw [show deriv Ge = fun t => (1 / 2 : ℝ) * (Fe t ^ 2 * Ce t) from funext fun t => (hGe_d t).deriv]
    exact contDiff_const.mul hfc_cd
  have hGe_eq : ∀ t ∈ Icc (0 : ℝ) 1, Ge t = sol.G (projI t) := fun t ht => by
    have h1 := sol.G_eq (projI t); rw [projI_coe ht] at h1
    rw [h1]; unfold Ge; congr 2; refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.2] at hs
    have hsm : s ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hs.1, hs.2⟩
    rw [hFe_eq s hsm, hCe_eq s hsm]
  have hCe_d_eq : ∀ t ∈ Icc (0 : ℝ) 1, deriv Ce t = radialC' sol t := fun t ht => by
    have hd1 : HasDerivWithinAt Ce (deriv Ce t) (Icc 0 1) t :=
      ((hCe_cd.differentiable (by norm_num)).differentiableAt).hasDerivAt.hasDerivWithinAt
    have hd2 : HasDerivWithinAt Ce (radialC' sol t) (Icc 0 1) t :=
      (hCd t ht).congr hCe_eq (hCe_eq t ht)
    exact (hd1.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht)).symm.trans
      (hd2.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht))
  have hrFn_ode : ∀ t : ℝ, 4 * rFn t + 4 * t * rFn' t = q t := fun t => by
    have hprod_eq : ∀ x : ℝ, (1 / 4 : ℝ) * ∫ s in (0 : ℝ)..x, q s = x * rFn x := fun x => by
      unfold rFn
      have hs : x * ∫ u in (0 : ℝ)..1, q (x * u) = ∫ s in (0 : ℝ)..x, q s := by
        simp [intervalIntegral.mul_integral_comp_mul_left]
      linarith
    have hd_l : HasDerivAt (fun x => x * rFn x) (1 * rFn t + t * rFn' t) t :=
      (hasDerivAt_id t).mul (hrFn_d t)
    have hd_r : HasDerivAt (fun x => (1 / 4 : ℝ) * ∫ s in (0 : ℝ)..x, q s) ((1 / 4 : ℝ) * q t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hq_cd.continuous.intervalIntegrable 0 t)
        (hq_cd.continuous.stronglyMeasurableAtFilter _ _) hq_cd.continuous.continuousAt).const_mul (1 / 4 : ℝ)
    have hdeq : 1 * rFn t + t * rFn' t = (1 / 4 : ℝ) * q t :=
      (hd_l.congr_of_eventuallyEq (Eventually.of_forall fun x => hprod_eq x)).unique hd_r
    linarith
  have hFe_lap : ∀ z ∈ unitDisk,
      dx (dx (fun w => Fe (w.re ^ 2 + w.im ^ 2))) z + dy (dy (fun w => Fe (w.re ^ 2 + w.im ^ 2))) z =
        ((z.re ^ 2 + z.im ^ 2) * Ce (z.re ^ 2 + z.im ^ 2) ^ 2 +
          K ^ 2 / 2 * (Fe (z.re ^ 2 + z.im ^ 2) ^ 2 - 1)) * Fe (z.re ^ 2 + z.im ^ 2) := fun z hz => by
    have hdx_eq : dx (fun w : ℂ => Fe (w.re ^ 2 + w.im ^ 2)) = fun w => 2 * w.re * rFn (w.re ^ 2 + w.im ^ 2) := by
      funext w; rw [dx_radial (hFe_d _).differentiableAt, (hFe_d _).deriv]
    have hdy_eq : dy (fun w : ℂ => Fe (w.re ^ 2 + w.im ^ 2)) = fun w => 2 * w.im * rFn (w.re ^ 2 + w.im ^ 2) := by
      funext w; rw [dy_radial (hFe_d _).differentiableAt, (hFe_d _).deriv]
    rw [hdx_eq, hdy_eq]
    have hre_d : DifferentiableAt ℝ (fun w : ℂ => 2 * w.re) z := differentiableAt_const (2 : ℝ) |>.mul Complex.reCLM.differentiableAt
    have him_d : DifferentiableAt ℝ (fun w : ℂ => 2 * w.im) z := differentiableAt_const (2 : ℝ) |>.mul Complex.imCLM.differentiableAt
    have hr_d : DifferentiableAt ℝ (fun w : ℂ => rFn (w.re ^ 2 + w.im ^ 2)) z :=
      (hrFn_d _).differentiableAt.comp z ((Complex.reCLM.differentiableAt.pow 2).add (Complex.imCLM.differentiableAt.pow 2))
    rw [dx_mul hre_d hr_d, dy_mul him_d hr_d,
        dx_radial (hrFn_d _).differentiableAt, dy_radial (hrFn_d _).differentiableAt,
        (hrFn_d _).deriv,
        show dx (fun w : ℂ => 2 * w.re) z = 2 by
          unfold dx; rw [show (fun t : ℝ => 2 * (z + (t : ℂ)).re) = fun t => 2 * (z.re + t) by funext t; simp]
          simp,
        show dy (fun w : ℂ => 2 * w.im) z = 2 by
          unfold dy; rw [show (fun t : ℝ => 2 * (z + Complex.I * (t : ℂ)).im) = fun t => 2 * (z.im + t) by funext t; simp]
          simp]
    have ht_mem : z.re ^ 2 + z.im ^ 2 ∈ Icc (0 : ℝ) 1 := by
      rw [← norm_sq_eq_re_im]
      have hn : ‖z‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hz
      exact ⟨sq_nonneg _, by nlinarith [norm_nonneg z]⟩
    have hq_eq : q (z.re ^ 2 + z.im ^ 2) =
        ((z.re ^ 2 + z.im ^ 2) * Ce (z.re ^ 2 + z.im ^ 2) ^ 2 +
          K ^ 2 / 2 * (Fe (z.re ^ 2 + z.im ^ 2) ^ 2 - 1)) * Fe (z.re ^ 2 + z.im ^ 2) := by
      unfold q; rw [show F1 (z.re ^ 2 + z.im ^ 2) = sol.F (projI (z.re ^ 2 + z.im ^ 2)) from extC1_eq_on ht_mem,
        hFe_eq _ ht_mem]
    linarith [hrFn_ode (z.re ^ 2 + z.im ^ 2)]
  have hFe_bdry : ∀ z ∈ frontier unitDisk,
      z.re * dx (fun w => Fe (w.re ^ 2 + w.im ^ 2)) z +
        z.im * dy (fun w => Fe (w.re ^ 2 + w.im ^ 2)) z = 0 := fun z hz => by
    have hns : z.re ^ 2 + z.im ^ 2 = 1 := by
      rw [← norm_sq_eq_re_im]
      have hn : ‖z‖ = 1 := by simpa [unitDisk_frontier, mem_sphere_zero_iff_norm] using hz
      simp [hn]
    rw [dx_radial (hFe_d _).differentiableAt, dy_radial (hFe_d _).differentiableAt, (hFe_d _).deriv, hns]
    have hr1 : rFn 1 = 0 := by
      unfold rFn
      have hcon : ∫ u in (0 : ℝ)..1, q (1 * u) =
          ∫ u in (0 : ℝ)..1, (u * sol.C (projI u) ^ 2 + K ^ 2 / 2 * (sol.F (projI u) ^ 2 - 1)) * sol.F (projI u) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        rw [one_mul]; simp [q, F1, Ce, extC1_eq_on hu]
      rw [hcon, sol.F_bc, mul_zero]
    rw [hr1]; ring
  have hA0_curl : ∀ z ∈ unitDisk,
      dx (fun w => w.re * Ce (w.re ^ 2 + w.im ^ 2)) z -
        dy (fun w => -w.im * Ce (w.re ^ 2 + w.im ^ 2)) z = Ge (z.re ^ 2 + z.im ^ 2) := fun z hz => by
    have hc_d : DifferentiableAt ℝ Ce (z.re ^ 2 + z.im ^ 2) :=
      (hCe_cd.differentiable (by norm_num)).differentiableAt
    have hcr_d : DifferentiableAt ℝ (fun w : ℂ => Ce (w.re ^ 2 + w.im ^ 2)) z := by
      have hr : DifferentiableAt ℝ (fun w : ℂ => w.re ^ 2 + w.im ^ 2) z :=
        (Complex.reCLM.differentiableAt.pow 2).add (Complex.imCLM.differentiableAt.pow 2)
      exact (hc_d.hasFDerivAt.comp z hr.hasFDerivAt).differentiableAt
    have hre_d : DifferentiableAt ℝ (fun w : ℂ => w.re) z := Complex.reCLM.differentiableAt
    have him_d : DifferentiableAt ℝ (fun w : ℂ => -w.im) z := Complex.imCLM.differentiableAt.neg
    rw [dx_mul (f := fun w : ℂ => w.re) (g := fun w : ℂ => Ce (w.re ^ 2 + w.im ^ 2)) hre_d hcr_d,
        dy_mul (f := fun w : ℂ => -w.im) (g := fun w : ℂ => Ce (w.re ^ 2 + w.im ^ 2)) him_d hcr_d,
        dx_radial hc_d, dy_radial hc_d,
        show dx (fun w : ℂ => w.re) z = 1 by unfold dx; simp,
        show dy (fun w : ℂ => -w.im) z = -1 by unfold dy; simp]
    have ht_mem : z.re ^ 2 + z.im ^ 2 ∈ Icc (0 : ℝ) 1 := by
      rw [← norm_sq_eq_re_im]
      have hn : ‖z‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hz
      exact ⟨sq_nonneg _, by nlinarith [norm_nonneg z]⟩
    rw [hCe_d_eq _ ht_mem, hCe_eq _ ht_mem, hGe_eq _ ht_mem]
    linarith [hC_ode _ ht_mem]
  have hGe_bdry : ∀ z ∈ frontier unitDisk, Ge (z.re ^ 2 + z.im ^ 2) = h := fun z hz => by
    have hns : z.re ^ 2 + z.im ^ 2 = 1 := by
      rw [← norm_sq_eq_re_im]
      have hn : ‖z‖ = 1 := by simpa [unitDisk_frontier, mem_sphere_zero_iff_norm] using hz
      simp [hn]
    rw [hns]; unfold Ge; simp
  have hGe_lip : ∀ z₁ z₂ : ℂ,
      |(if ‖z₁‖ ≤ 1 then Ge (z₁.re ^ 2 + z₁.im ^ 2) - h else 0) -
        (if ‖z₂‖ ≤ 1 then Ge (z₂.re ^ 2 + z₂.im ^ 2) - h else 0)| ≤ (h / 2) * ‖z₁ - z₂‖ := by
    have hG_diff : ∀ s t : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
        |Ge s - Ge t| ≤ (h / 4) * |s - t| := fun s t hs ht => by
      have hsub : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
          |Ge b - Ge a| ≤ (h / 4) * (b - a) := fun a b ha hb hab => by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ => hGe_d x) ((continuous_const.mul hfc_cd.continuous).intervalIntegrable a b)
        rw [← hftc, ← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
        refine (intervalIntegral.integral_mono_on hab
          ((continuous_const.mul hfc_cd.continuous).norm.intervalIntegrable a b)
          (intervalIntegrable_const (c := h / 4)) fun x hx => ?_).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
        have hxm : x ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
        change ‖(1 / 2 : ℝ) * (Fe x ^ 2 * Ce x)‖ ≤ h / 4
        rw [hFe_eq x hxm, hCe_eq x hxm, Real.norm_eq_abs]
        have hfbd := sol.F_bd (projI x); have hcbd := sol.C_bd (projI x)
        have hδ : 2 * h ^ 2 / K ^ 2 ≤ 1 / 2 := by
          have hh2 : h ^ 2 ≤ K := by nlinarith [sq_nonneg h, hhK]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have hf2 : 0 ≤ sol.F (projI x) ^ 2 ∧ sol.F (projI x) ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith [hfbd.1, hfbd.2]⟩
        have hc0 : 0 ≤ sol.C (projI x) := by linarith [hcbd.1]
        rw [abs_of_nonneg (by positivity)]
        nlinarith [hcbd.2]
      rcases le_total s t with hst | hts
      · rw [abs_sub_comm, show |s - t| = t - s by rw [abs_sub_comm, abs_of_nonneg (by linarith)]]
        exact hsub s t hs ht hst
      · rw [show |s - t| = s - t from abs_of_nonneg (by linarith)]; exact hsub t s ht hs hts
    have hGe1 : Ge 1 = h := by unfold Ge; simp
    intro z₁ z₂
    set r₁ := min ‖z₁‖ 1; set r₂ := min ‖z₂‖ 1
    have hrew : ∀ z : ℂ, (if ‖z‖ ≤ 1 then Ge (z.re ^ 2 + z.im ^ 2) - h else 0) = Ge ((min ‖z‖ 1) ^ 2) - h := fun z => by
      by_cases hz : ‖z‖ ≤ 1
      · rw [ite_eq_left hz, min_eq_left hz, norm_sq_eq_re_im]
      · rw [ite_eq_right hz, min_eq_right (not_le.1 hz).le, one_pow, hGe1, sub_self]
    rw [hrew z₁, hrew z₂, show (Ge (r₁ ^ 2) - h) - (Ge (r₂ ^ 2) - h) = Ge (r₁ ^ 2) - Ge (r₂ ^ 2) by ring]
    have hr1m : r₁ ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [min_le_right ‖z₁‖ 1, le_min (norm_nonneg z₁) zero_le_one]⟩
    have hr2m : r₂ ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [min_le_right ‖z₂‖ 1, le_min (norm_nonneg z₂) zero_le_one]⟩
    calc |Ge (r₁ ^ 2) - Ge (r₂ ^ 2)|
        ≤ (h / 4) * |r₁ ^ 2 - r₂ ^ 2| := hG_diff _ _ hr1m hr2m
      _ = (h / 4) * ((r₁ + r₂) * |r₁ - r₂|) := by rw [show r₁ ^ 2 - r₂ ^ 2 = (r₁ + r₂) * (r₁ - r₂) by ring, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (h / 4) * (2 * |‖z₁‖ - ‖z₂‖|) := by
            have hsum : r₁ + r₂ ≤ 2 := by linarith [min_le_right ‖z₁‖ 1, min_le_right ‖z₂‖ 1]
            have hmin_l : |min ‖z₁‖ 1 - min ‖z₂‖ 1| ≤ |‖z₁‖ - ‖z₂‖| := by
              by_cases h1 : ‖z₁‖ ≤ 1 <;> by_cases h2 : ‖z₂‖ ≤ 1
              · rw [min_eq_left h1, min_eq_left h2]
              · rw [min_eq_left h1, min_eq_right (not_le.1 h2).le,
                    abs_of_nonpos (show ‖z₁‖ - 1 ≤ 0 by linarith),
                    abs_of_nonpos (show ‖z₁‖ - ‖z₂‖ ≤ 0 by linarith)]; linarith
              · rw [min_eq_right (not_le.1 h1).le, min_eq_left h2,
                    abs_of_nonneg (show 0 ≤ 1 - ‖z₂‖ by linarith),
                    abs_of_nonneg (show 0 ≤ ‖z₁‖ - ‖z₂‖ by linarith)]; linarith
              · rw [min_eq_right (not_le.1 h1).le, min_eq_right (not_le.1 h2).le, sub_self, abs_zero]; exact abs_nonneg _
            have hprod_le : (r₁ + r₂) * |r₁ - r₂| ≤ 2 * |‖z₁‖ - ‖z₂‖| :=
              mul_le_mul hsum hmin_l (abs_nonneg _) (by norm_num)
            exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ ≤ (h / 2) * ‖z₁ - z₂‖ := by
            have := mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z₁ z₂) (show 0 ≤ h / 2 by linarith)
            linarith
  exact ⟨Fe, Ge, Ce, hFe_cd, hGe_cd, hCe_cd, fun t ht => ⟨hFe_eq t ht, hGe_eq t ht, hCe_eq t ht⟩,
    hGe_d, hFe_lap, hFe_bdry, hA0_curl, hGe_bdry, hGe_lip⟩

/-- Helper: build a C^2 cutoff equal to 1 on closedBall 0 s₀ and 0 outside ball 0 s₁ (1 < s₀ < s₁). -/
lemma exists_disk_cutoff {s₀ s₁ : ℝ} (h0 : 0 < s₀) (h01 : s₀ < s₁) :
    ∃ κ : ℂ → ℝ, ContDiff ℝ 2 κ ∧
      (∀ z : ℂ, ‖z‖ ≤ s₀ → κ z = 1) ∧
      (∀ z : ℂ, s₁ ≤ ‖z‖ → κ z = 0) := by
  have hden : 0 < s₁ ^ 2 - s₀ ^ 2 := by nlinarith
  refine ⟨fun z => quinticCut (1 + 3 * ((z.re ^ 2 + z.im ^ 2) - s₀ ^ 2) / (s₁ ^ 2 - s₀ ^ 2)), ?_, ?_, ?_⟩
  · exact quinticCut_contDiff.comp (contDiff_const.add
      ((contDiff_const.mul ((((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))).sub contDiff_const)).div_const _))
  · intro z hz; apply quinticCut_eq_one
    rw [← norm_sq_eq_re_im]
    have : ‖z‖ ^ 2 - s₀ ^ 2 ≤ 0 := by nlinarith [norm_nonneg z]
    linarith [div_nonpos_of_nonpos_of_nonneg (show 3 * (‖z‖ ^ 2 - s₀ ^ 2) ≤ 0 by linarith) hden.le]
  · intro z hz; apply quinticCut_eq_zero
    rw [← norm_sq_eq_re_im]
    have : 3 ≤ 3 * (‖z‖ ^ 2 - s₀ ^ 2) / (s₁ ^ 2 - s₀ ^ 2) := (le_div_iff₀ hden).2 (by nlinarith [norm_nonneg z])
    linarith

/-- Helper: equality of directional derivatives from equality on a neighborhood. -/
lemma dx_congr_of_eqOn_nhds {f g : ℂ → ℝ} {z : ℂ} (hfg : f =ᶠ[𝓝 z] g) :
    dx f z = dx g z := by
  have ht : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add z
  change deriv (fun t : ℝ => f (z + (t : ℂ))) 0 = deriv (fun t : ℝ => g (z + (t : ℂ))) 0
  exact Filter.EventuallyEq.deriv_eq (ht.eventually hfg)

lemma dy_congr_of_eqOn_nhds {f g : ℂ → ℝ} {z : ℂ} (hfg : f =ᶠ[𝓝 z] g) :
    dy f z = dy g z := by
  have ht : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
    simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add z
  change deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0 = deriv (fun t : ℝ => g (z + Complex.I * (t : ℂ))) 0
  exact Filter.EventuallyEq.deriv_eq (ht.eventually hfg)

private lemma hasDerivAt_xR {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z + (t : ℂ))) (dx f z) 0 := by
  have h1 : HasFDerivAt f (fderiv ℝ f z) (z + ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, add_zero]; exact hf.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => z + (t : ℂ)) (1 : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z
  have h3 := h1.comp_hasDerivAt (x := (0 : ℝ)) h2
  rwa [← dx_eq_fderiv hf] at h3

private lemma hasDerivAt_yR {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z + Complex.I * (t : ℂ))) (dy f z) 0 := by
  have h1 : HasFDerivAt f (fderiv ℝ f z) (z + Complex.I * ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hf.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add z
  have h3 := h1.comp_hasDerivAt (x := (0 : ℝ)) h2
  rwa [← dy_eq_fderiv hf] at h3

/-- Lassoued-Mironescu energy decomposition inequality for a zero-free minimizer. -/
lemma lassoued_mironescu_ineq {K h : ℝ} {U : Field} (sol : RadialSol K h)
    {Fe Ge Ce χe ρe : ℂ → ℝ}
    (hmin : minimF K h U)
    (hf0_cd : ContDiff ℝ 2 Fe) (hB0_cd : ContDiff ℝ 2 Ge) (hCe_cd : ContDiff ℝ 1 Ce)
    (hχe_cd : ContDiff ℝ 2 χe) (hρe_cd : ContDiff ℝ 2 ρe)
    (hU_eq : ∀ z ∈ closure unitDisk, U.1 z = ((Fe z * ρe z : ℝ) : ℂ) * Complex.exp ((χe z : ℂ) * Complex.I))
    (hχ_nb : ∀ z ∈ closure unitDisk, U.1 =ᶠ[𝓝 z] fun w => ((Fe w * ρe w : ℝ) : ℂ) * Complex.exp ((χe w : ℂ) * Complex.I))
    (hf0_pos : ∀ z ∈ closure unitDisk, 0 < Fe z)
    (hρe_pos : ∀ z ∈ closure unitDisk, 0 < ρe z)
    (hFe_sol : ∀ z ∈ unitDisk, Fe z = sol.F (projI (z.re ^ 2 + z.im ^ 2)))
    (hCe_sol : ∀ z ∈ unitDisk, Ce z = sol.C (projI (z.re ^ 2 + z.im ^ 2)))
    (hGe_sol : ∀ z ∈ unitDisk, Ge z = sol.G (projI (z.re ^ 2 + z.im ^ 2)))
    (hFe_lap : ∀ z ∈ unitDisk, dx (dx Fe) z + dy (dy Fe) z =
      ((z.re ^ 2 + z.im ^ 2) * Ce z ^ 2 + K ^ 2 / 2 * (Fe z ^ 2 - 1)) * Fe z)
    (hFe_bdry : ∀ z ∈ frontier unitDisk, z.re * dx Fe z + z.im * dy Fe z = 0)
    (hA0_curl : ∀ z ∈ unitDisk, dx (fun w => w.re * Ce w) z - dy (fun w => -w.im * Ce w) z = Ge z)
    (hB0_grad : ∀ z ∈ unitDisk,
      dx Ge z = Fe z ^ 2 * (z.re * Ce z) ∧ -dy Ge z = Fe z ^ 2 * (-z.im * Ce z))
    (hGe_bdry : ∀ z ∈ frontier unitDisk, Ge z = h) :
    let A0x : ℂ → ℝ := fun z => -z.im * Ce z
    let A0y : ℂ → ℝ := fun z => z.re * Ce z
    let ψx : ℂ → ℝ := fun z => dx χe z - U.2.1 z + A0x z
    let ψy : ℂ → ℝ := fun z => dy χe z - U.2.2 z + A0y z
    let E₀ : ℝ := ∫ z in unitDisk,
      (Fe z ^ 2 * (dx ρe z ^ 2 + dy ρe z ^ 2) +
       Fe z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) +
       (magB U z - Ge z) ^ 2 +
       K ^ 2 / 4 * Fe z ^ 4 * (1 - ρe z ^ 2) ^ 2)
    E₀ + 2 * ∫ z in unitDisk, Fe z ^ 2 * (1 - ρe z ^ 2) * (A0x z * ψx z + A0y z * ψy z) ≤ 0 := by
  intro A0x A0y ψx ψy E₀
  have hU := hmin.1
  have hA0x_cd : ContDiff ℝ 1 A0x := Complex.imCLM.contDiff.neg.mul hCe_cd
  have hA0y_cd : ContDiff ℝ 1 A0y := Complex.reCLM.contDiff.mul hCe_cd
  have hψx_cd : ContDiff ℝ 1 ψx := ((contDiff_dx (n := 1) hχe_cd).sub (hU.2.1.of_le (by simp))).add hA0x_cd
  have hψy_cd : ContDiff ℝ 1 ψy := ((contDiff_dy (n := 1) hχe_cd).sub (hU.2.2.of_le (by simp))).add hA0y_cd
  have hle_rad := minim_le_radialField sol hmin
  have hdiff_le : 2 * ∫ z in unitDisk, (glG K h U z - glG K h (radialField sol) z) ≤ 0 := by
    have hiU : IntegrableOn (glG K h U) unitDisk volume := by
      have hc : Continuous (glG K h U) := by
        unfold glG
        exact ((((cont_covX hU).norm.pow 2).add ((cont_covY hU).norm.pow 2)).add
          (((contDiff_magB hU).continuous.sub continuous_const).pow 2)).add
          ((continuous_const.mul ((continuous_const.sub (hU.1.continuous.norm.pow 2)).pow 2)).div_const 4) |>.div_const 2
      exact (hc.continuousOn.integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure
    have hiW : IntegrableOn (glG K h (radialField sol)) unitDisk volume := by
      have hW_eq : EqOn (glG K h (radialField sol)) (fun z =>
          ((dx Fe z ^ 2 + dy Fe z ^ 2 + Fe z ^ 2 * (A0x z ^ 2 + A0y z ^ 2)) +
           (Ge z - h) ^ 2 + K ^ 2 / 4 * (1 - Fe z ^ 2) ^ 2) / 2) unitDisk := fun z hz => by
        have hnb : unitDisk ∈ 𝓝 z := unitDisk_isOpen.mem_nhds hz
        have h1e : (radialField sol).1 =ᶠ[𝓝 z] fun w => (Fe w : ℂ) :=
          Filter.eventually_of_mem hnb fun w hw => by simp [radialField, hFe_sol w hw]
        have h2e : (radialField sol).2.1 =ᶠ[𝓝 z] A0x :=
          Filter.eventually_of_mem hnb fun w hw => by simp [radialField, A0x, hCe_sol w hw]
        have h3e : (radialField sol).2.2 =ᶠ[𝓝 z] A0y :=
          Filter.eventually_of_mem hnb fun w hw => by simp [radialField, A0y, hCe_sol w hw]
        have hF_d : DifferentiableAt ℝ Fe z := (hf0_cd.differentiable (by norm_num)).differentiableAt
        have hx_c : deriv (fun t : ℝ => (radialField sol).1 (z + (t : ℂ))) 0 = (dx Fe z : ℂ) := by
          have ht : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
            simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add z
          rw [Filter.EventuallyEq.deriv_eq (show (fun t : ℝ => (radialField sol).1 (z + (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => (Fe (z + (t : ℂ)) : ℂ) from h1e.comp_tendsto ht)]
          exact (hasDerivAt_xR hF_d).ofReal_comp.deriv
        have hy_c : deriv (fun t : ℝ => (radialField sol).1 (z + Complex.I * (t : ℂ))) 0 = (dy Fe z : ℂ) := by
          have ht : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
            simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add z
          rw [Filter.EventuallyEq.deriv_eq (show (fun t : ℝ => (radialField sol).1 (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => (Fe (z + Complex.I * (t : ℂ)) : ℂ) from h1e.comp_tendsto ht)]
          exact (hasDerivAt_yR hF_d).ofReal_comp.deriv
        have hB_e : magB (radialField sol) z = Ge z := by
          unfold magB; rw [dx_congr_of_eqOn_nhds h3e, dy_congr_of_eqOn_nhds h2e]; exact hA0_curl z hz
        unfold glG covX covY
        rw [hx_c, hy_c, hB_e, h1e.eq_of_nhds, h2e.eq_of_nhds, h3e.eq_of_nhds]
        have hnx : ‖(dx Fe z : ℂ) - Complex.I * (A0x z : ℂ) * (Fe z : ℂ)‖ ^ 2 = dx Fe z ^ 2 + (Fe z * A0x z) ^ 2 := by
          rw [norm_sq_eq_re_im]; simp; ring
        have hny : ‖(dy Fe z : ℂ) - Complex.I * (A0y z : ℂ) * (Fe z : ℂ)‖ ^ 2 = dy Fe z ^ 2 + (Fe z * A0y z) ^ 2 := by
          rw [norm_sq_eq_re_im]; simp; ring
        rw [hnx, hny, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
      have hc : Continuous (fun z =>
          ((dx Fe z ^ 2 + dy Fe z ^ 2 + Fe z ^ 2 * (A0x z ^ 2 + A0y z ^ 2)) +
           (Ge z - h) ^ 2 + K ^ 2 / 4 * (1 - Fe z ^ 2) ^ 2) / 2) :=
        ((((((contDiff_dx (n := 1) hf0_cd).continuous.pow 2).add ((contDiff_dy (n := 1) hf0_cd).continuous.pow 2)).add
          ((hf0_cd.continuous.pow 2).mul ((hA0x_cd.continuous.pow 2).add (hA0y_cd.continuous.pow 2)))).add
          ((hB0_cd.continuous.sub continuous_const).pow 2)).add
          (continuous_const.mul ((continuous_const.sub (hf0_cd.continuous.pow 2)).pow 2))).div_const 2
      exact ((hc.continuousOn.integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure).congr_fun hW_eq.symm unitDisk_isOpen.measurableSet
    rw [integral_sub hiU hiW]
    unfold glE at hle_rad; linarith
  -- Pointwise algebraic decomposition on unitDisk
  have hpt : ∀ z ∈ unitDisk,
      2 * (glG K h U z - glG K h (radialField sol) z) =
        (Fe z ^ 2 * (dx ρe z ^ 2 + dy ρe z ^ 2) +
         Fe z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) +
         (magB U z - Ge z) ^ 2 +
         K ^ 2 / 4 * Fe z ^ 4 * (1 - ρe z ^ 2) ^ 2) +
        (dx Fe z * dx (fun w => Fe w * (ρe w ^ 2 - 1)) z + dy Fe z * dy (fun w => Fe w * (ρe w ^ 2 - 1)) z) +
        (Fe z ^ 2 * (ρe z ^ 2 - 1) * (A0x z ^ 2 + A0y z ^ 2) +
         K ^ 2 / 2 * (Fe z ^ 2 - 1) * Fe z ^ 2 * (ρe z ^ 2 - 1)) +
        2 * (Ge z - h) * (magB U z - Ge z) -
        2 * Fe z ^ 2 * ρe z ^ 2 * (A0x z * ψx z + A0y z * ψy z) := fun z hz => by
    have hnb : unitDisk ∈ 𝓝 z := unitDisk_isOpen.mem_nhds hz
    have hF_d : DifferentiableAt ℝ Fe z := (hf0_cd.differentiable (by norm_num)).differentiableAt
    have hρ_d : DifferentiableAt ℝ ρe z := (hρe_cd.differentiable (by norm_num)).differentiableAt
    have hχ_d : DifferentiableAt ℝ χe z := (hχe_cd.differentiable (by norm_num)).differentiableAt
    have hcov_x : ‖covX U z‖ ^ 2 = (dx Fe z * ρe z + Fe z * dx ρe z) ^ 2 + (Fe z * ρe z) ^ 2 * (ψx z - A0x z) ^ 2 := by
      have ht : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add z
      have hdx_r : HasDerivAt (fun t : ℝ => Fe (z + (t : ℂ)) * ρe (z + (t : ℂ))) (dx Fe z * ρe z + Fe z * dx ρe z) 0 :=
        dx_mul hF_d hρ_d ▸ hasDerivAt_xR (hF_d.mul hρ_d)
      have hdx_χ : HasDerivAt (fun t : ℝ => χe (z + (t : ℂ))) (dx χe z) 0 := hasDerivAt_xR hχ_d
      have hprod_d := hdx_r.ofReal_comp.mul ((hdx_χ.ofReal_comp.mul_const Complex.I).cexp)
      have hp_eq : deriv (fun t : ℝ => ((Fe (z + (t : ℂ)) * ρe (z + (t : ℂ)) : ℝ) : ℂ) * Complex.exp ((χe (z + (t : ℂ)) : ℂ) * Complex.I)) 0 = _ := hprod_d.deriv
      unfold covX; rw [Filter.EventuallyEq.deriv_eq (show (fun t : ℝ => U.1 (z + (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => ((Fe (z + (t : ℂ)) * ρe (z + (t : ℂ)) : ℝ) : ℂ) * Complex.exp ((χe (z + (t : ℂ)) : ℂ) * Complex.I) from (hχ_nb z (subset_closure hz)).comp_tendsto ht), hp_eq, hU_eq z (subset_closure hz)]
      simp only [Complex.ofReal_zero, add_zero]
      have hfac : ((dx Fe z * ρe z + Fe z * dx ρe z : ℝ) : ℂ) * Complex.exp ((χe z : ℂ) * Complex.I) +
            ((Fe z * ρe z : ℝ) : ℂ) * (Complex.exp ((χe z : ℂ) * Complex.I) * ((dx χe z : ℂ) * Complex.I)) -
            Complex.I * (U.2.1 z : ℂ) * (((Fe z * ρe z : ℝ) : ℂ) * Complex.exp ((χe z : ℂ) * Complex.I)) =
          (((dx Fe z * ρe z + Fe z * dx ρe z : ℝ) : ℂ) +
            Complex.I * ((Fe z * ρe z * (dx χe z - U.2.1 z) : ℝ) : ℂ)) * Complex.exp ((χe z : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_sq_eq_re_im]
      simp [ψx]; ring
    have hcov_y : ‖covY U z‖ ^ 2 = (dy Fe z * ρe z + Fe z * dy ρe z) ^ 2 + (Fe z * ρe z) ^ 2 * (ψy z - A0y z) ^ 2 := by
      have ht : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
        simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add z
      have hdy_r : HasDerivAt (fun t : ℝ => Fe (z + Complex.I * (t : ℂ)) * ρe (z + Complex.I * (t : ℂ)))
          (dy Fe z * ρe z + Fe z * dy ρe z) 0 :=
        dy_mul hF_d hρ_d ▸ hasDerivAt_yR (hF_d.mul hρ_d)
      have hdy_χ : HasDerivAt (fun t : ℝ => χe (z + Complex.I * (t : ℂ))) (dy χe z) 0 := hasDerivAt_yR hχ_d
      have hprod_d := hdy_r.ofReal_comp.mul ((hdy_χ.ofReal_comp.mul_const Complex.I).cexp)
      have hp_eq : deriv (fun t : ℝ => ((Fe (z + Complex.I * (t : ℂ)) * ρe (z + Complex.I * (t : ℂ)) : ℝ) : ℂ) * Complex.exp ((χe (z + Complex.I * (t : ℂ)) : ℂ) * Complex.I)) 0 = _ := hprod_d.deriv
      unfold covY; rw [Filter.EventuallyEq.deriv_eq (show (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => ((Fe (z + Complex.I * (t : ℂ)) * ρe (z + Complex.I * (t : ℂ)) : ℝ) : ℂ) * Complex.exp ((χe (z + Complex.I * (t : ℂ)) : ℂ) * Complex.I) from (hχ_nb z (subset_closure hz)).comp_tendsto ht), hp_eq, hU_eq z (subset_closure hz)]
      simp only [Complex.ofReal_zero, mul_zero, add_zero]
      have hfac : ((dy Fe z * ρe z + Fe z * dy ρe z : ℝ) : ℂ) * Complex.exp ((χe z : ℂ) * Complex.I) +
            ((Fe z * ρe z : ℝ) : ℂ) * (Complex.exp ((χe z : ℂ) * Complex.I) * ((dy χe z : ℂ) * Complex.I)) -
            Complex.I * (U.2.2 z : ℂ) * (((Fe z * ρe z : ℝ) : ℂ) * Complex.exp ((χe z : ℂ) * Complex.I)) =
          (((dy Fe z * ρe z + Fe z * dy ρe z : ℝ) : ℂ) +
            Complex.I * ((Fe z * ρe z * (dy χe z - U.2.2 z) : ℝ) : ℂ)) * Complex.exp ((χe z : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_sq_eq_re_im]
      simp [ψy]; ring
    have hW_val : 2 * glG K h (radialField sol) z =
        dx Fe z ^ 2 + dy Fe z ^ 2 + Fe z ^ 2 * (A0x z ^ 2 + A0y z ^ 2) + (Ge z - h) ^ 2 + K ^ 2 / 4 * (1 - Fe z ^ 2) ^ 2 := by
      have h1e : (radialField sol).1 =ᶠ[𝓝 z] fun w => (Fe w : ℂ) :=
        Filter.eventually_of_mem hnb fun w hw => by simp [radialField, hFe_sol w hw]
      have h2e : (radialField sol).2.1 =ᶠ[𝓝 z] A0x :=
        Filter.eventually_of_mem hnb fun w hw => by simp [radialField, A0x, hCe_sol w hw]
      have h3e : (radialField sol).2.2 =ᶠ[𝓝 z] A0y :=
        Filter.eventually_of_mem hnb fun w hw => by simp [radialField, A0y, hCe_sol w hw]
      have hx_c : deriv (fun t : ℝ => (radialField sol).1 (z + (t : ℂ))) 0 = (dx Fe z : ℂ) := by
        have ht : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add z
        rw [Filter.EventuallyEq.deriv_eq (show (fun t : ℝ => (radialField sol).1 (z + (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => (Fe (z + (t : ℂ)) : ℂ) from h1e.comp_tendsto ht)]
        exact (hasDerivAt_xR hF_d).ofReal_comp.deriv
      have hy_c : deriv (fun t : ℝ => (radialField sol).1 (z + Complex.I * (t : ℂ))) 0 = (dy Fe z : ℂ) := by
        have ht : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
          simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add z
        rw [Filter.EventuallyEq.deriv_eq (show (fun t : ℝ => (radialField sol).1 (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => (Fe (z + Complex.I * (t : ℂ)) : ℂ) from h1e.comp_tendsto ht)]
        exact (hasDerivAt_yR hF_d).ofReal_comp.deriv
      have hB_e : magB (radialField sol) z = Ge z := by
        unfold magB; rw [dx_congr_of_eqOn_nhds h3e, dy_congr_of_eqOn_nhds h2e]; exact hA0_curl z hz
      unfold glG covX covY; rw [hx_c, hy_c, hB_e, h1e.eq_of_nhds, h2e.eq_of_nhds, h3e.eq_of_nhds]
      have hnx : ‖(dx Fe z : ℂ) - Complex.I * (A0x z : ℂ) * (Fe z : ℂ)‖ ^ 2 = dx Fe z ^ 2 + (Fe z * A0x z) ^ 2 := by
        rw [norm_sq_eq_re_im]; simp; ring
      have hny : ‖(dy Fe z : ℂ) - Complex.I * (A0y z : ℂ) * (Fe z : ℂ)‖ ^ 2 = dy Fe z ^ 2 + (Fe z * A0y z) ^ 2 := by
        rw [norm_sq_eq_re_im]; simp; ring
      rw [hnx, hny, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    have hUn : ‖U.1 z‖ ^ 2 = Fe z ^ 2 * ρe z ^ 2 := by
      rw [hU_eq z (subset_closure hz), norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    have hdxf : dx (fun w => Fe w * (ρe w ^ 2 - 1)) z = dx Fe z * (ρe z ^ 2 - 1) + Fe z * (2 * ρe z * dx ρe z) := by
      have h1 : dx (fun w => ρe w ^ 2 - 1) z = 2 * ρe z * dx ρe z := by
        have hdρ := hasDerivAt_xR hρ_d
        have hsq := (hdρ.mul hdρ).sub_const 1
        change deriv (fun t : ℝ => ρe (z + (t : ℂ)) ^ 2 - 1) 0 = _
        rw [show (fun t : ℝ => ρe (z + (t : ℂ)) ^ 2 - 1) = fun t : ℝ => ρe (z + (t : ℂ)) * ρe (z + (t : ℂ)) - 1 by funext t; ring]
        have hsq_eq : deriv (fun t : ℝ => ρe (z + (t : ℂ)) * ρe (z + (t : ℂ)) - 1) 0 = _ := hsq.deriv
        rw [hsq_eq]; simp only [Complex.ofReal_zero, add_zero]; ring
      have hp := dx_mul (f := Fe) (g := fun w => ρe w ^ 2 - 1) hF_d ((hρ_d.pow 2).sub (differentiableAt_const _))
      rw [hp, h1]
    have hdyf : dy (fun w => Fe w * (ρe w ^ 2 - 1)) z = dy Fe z * (ρe z ^ 2 - 1) + Fe z * (2 * ρe z * dy ρe z) := by
      have h1 : dy (fun w => ρe w ^ 2 - 1) z = 2 * ρe z * dy ρe z := by
        have hdρ := hasDerivAt_yR hρ_d
        have hsq := (hdρ.mul hdρ).sub_const 1
        change deriv (fun t : ℝ => ρe (z + Complex.I * (t : ℂ)) ^ 2 - 1) 0 = _
        rw [show (fun t : ℝ => ρe (z + Complex.I * (t : ℂ)) ^ 2 - 1) = fun t : ℝ => ρe (z + Complex.I * (t : ℂ)) * ρe (z + Complex.I * (t : ℂ)) - 1 by funext t; ring]
        have hsq_eq : deriv (fun t : ℝ => ρe (z + Complex.I * (t : ℂ)) * ρe (z + Complex.I * (t : ℂ)) - 1) 0 = _ := hsq.deriv
        rw [hsq_eq]; simp only [Complex.ofReal_zero, mul_zero, add_zero]; ring
      have hp := dy_mul (f := Fe) (g := fun w => ρe w ^ 2 - 1) hF_d ((hρ_d.pow 2).sub (differentiableAt_const _))
      rw [hp, h1]
    rw [show 2 * (glG K h U z - glG K h (radialField sol) z) = 2 * glG K h U z - 2 * glG K h (radialField sol) z by ring,
        hW_val, show 2 * glG K h U z = ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 + (magB U z - h) ^ 2 + K ^ 2 * (1 - ‖U.1 z‖ ^ 2) ^ 2 / 4 by unfold glG; ring,
        hcov_x, hcov_y, hUn, hdxf, hdyf]
    ring
  -- IBP 1: ∫ (∇Fe · ∇(Fe(ρ^2 - 1)) + Fe(ρ^2 - 1)(|A0|^2 + (K^2/2)(Fe^2 - 1))Fe) = 0
  have hIBP1 : ∫ z in unitDisk,
      ((dx Fe z * dx (fun w => Fe w * (ρe w ^ 2 - 1)) z + dy Fe z * dy (fun w => Fe w * (ρe w ^ 2 - 1)) z) +
       (Fe z ^ 2 * (ρe z ^ 2 - 1) * (A0x z ^ 2 + A0y z ^ 2) +
        K ^ 2 / 2 * (Fe z ^ 2 - 1) * Fe z ^ 2 * (ρe z ^ 2 - 1))) = 0 := by
    set g1 : ℂ → ℝ := fun w => Fe w * (ρe w ^ 2 - 1)
    have hg1_cd : ContDiff ℝ 1 g1 := (hf0_cd.of_le (by norm_num)).mul (((hρe_cd.of_le (by norm_num)).pow 2).sub contDiff_const)
    have hx := ibp_dx_unitDisk (contDiff_dx (n := 1) hf0_cd) hg1_cd
    have hy := ibp_dy_unitDisk (contDiff_dy (n := 1) hf0_cd) hg1_cd
    have hix : IntegrableOn (fun z => dx Fe z * dx g1 z + dx (dx Fe) z * g1 z) unitDisk volume :=
      hint_unitDisk_of_cont (((contDiff_dx (n := 1) hf0_cd).continuous.mul (cont_dx_of_contDiff hg1_cd)).add
        ((contDiff_dx (n := 0) (contDiff_dx (n := 1) hf0_cd)).continuous.mul hg1_cd.continuous))
    have hiy : IntegrableOn (fun z => dy Fe z * dy g1 z + dy (dy Fe) z * g1 z) unitDisk volume :=
      hint_unitDisk_of_cont (((contDiff_dy (n := 1) hf0_cd).continuous.mul (cont_dy_of_contDiff hg1_cd)).add
        ((contDiff_dy (n := 0) (contDiff_dy (n := 1) hf0_cd)).continuous.mul hg1_cd.continuous))
    have hsum := congrArg₂ (· + ·) hx hy
    rw [← integral_add (f := fun z => dx Fe z * dx g1 z + dx (dx Fe) z * g1 z)
          (g := fun z => dy Fe z * dy g1 z + dy (dy Fe) z * g1 z) hix hiy] at hsum
    have hbd_zero : (∫ θ in (0 : ℝ)..(2 * Real.pi), dx Fe (Complex.exp ((θ : ℂ) * Complex.I)) * g1 (Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi), dy Fe (Complex.exp ((θ : ℂ) * Complex.I)) * g1 (Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ) = 0 := by
      have hce : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
      rw [← intervalIntegral.integral_add
        (f := fun θ : ℝ => dx Fe (Complex.exp ((θ : ℂ) * Complex.I)) * g1 (Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ)
        (g := fun θ : ℝ => dy Fe (Complex.exp ((θ : ℂ) * Complex.I)) * g1 (Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ)
        ((((contDiff_dx (n := 1) hf0_cd).continuous.mul hg1_cd.continuous).comp hce).mul Real.continuous_cos |>.intervalIntegrable _ _)
        ((((contDiff_dy (n := 1) hf0_cd).continuous.mul hg1_cd.continuous).comp hce).mul Real.continuous_sin |>.intervalIntegrable _ _)]
      have heq0 : ∀ θ : ℝ, dx Fe (Complex.exp ((θ : ℂ) * Complex.I)) * g1 (Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ +
          dy Fe (Complex.exp ((θ : ℂ) * Complex.I)) * g1 (Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ = 0 := fun θ => by
        have hfr : Complex.exp ((θ : ℂ) * Complex.I) ∈ frontier unitDisk := by
          rw [unitDisk_frontier, mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]
        have hb := hFe_bdry _ hfr
        have hre : (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by rw [Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have him : (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := by rw [Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        rw [hre, him] at hb; linear_combination g1 (Complex.exp ((θ : ℂ) * Complex.I)) * hb
      simp_rw [heq0]; exact intervalIntegral.integral_zero
    rw [hbd_zero] at hsum
    have hcon : EqOn (fun z => (dx Fe z * dx g1 z + dy Fe z * dy g1 z) +
          (Fe z ^ 2 * (ρe z ^ 2 - 1) * (A0x z ^ 2 + A0y z ^ 2) + K ^ 2 / 2 * (Fe z ^ 2 - 1) * Fe z ^ 2 * (ρe z ^ 2 - 1)))
        (fun z => (dx Fe z * dx g1 z + dx (dx Fe) z * g1 z) + (dy Fe z * dy g1 z + dy (dy Fe) z * g1 z)) unitDisk := fun z hz => by
      have hlap := hFe_lap z hz
      have hA2 : A0x z ^ 2 + A0y z ^ 2 = z.re ^ 2 * Ce z ^ 2 + z.im ^ 2 * Ce z ^ 2 := by unfold A0x A0y; ring
      have hA2' : A0x z ^ 2 + A0y z ^ 2 = (z.re ^ 2 + z.im ^ 2) * Ce z ^ 2 := by linarith
      dsimp only [g1]; rw [hA2']; linear_combination -(Fe z * (ρe z ^ 2 - 1)) * hlap
    rw [setIntegral_congr_fun unitDisk_isOpen.measurableSet hcon, hsum]
  -- IBP 2: ∫ 2(Ge - h)(magB U - Ge) = 2 ∫ Fe^2 (A0 · ψ)
  have hIBP2 : ∫ z in unitDisk, 2 * (Ge z - h) * (magB U z - Ge z) =
      2 * ∫ z in unitDisk, Fe z ^ 2 * (A0x z * ψx z + A0y z * ψy z) := by
    have hcurl_ψ : ∀ z ∈ unitDisk, magB U z - Ge z = dy ψx z - dx ψy z := fun z hz => by
      have hdx_d1 : DifferentiableAt ℝ (dx χe) z := ((contDiff_dx (n := 1) hχe_cd).differentiable (by norm_num)).differentiableAt
      have hdy_d1 : DifferentiableAt ℝ (dy χe) z := ((contDiff_dy (n := 1) hχe_cd).differentiable (by norm_num)).differentiableAt
      have hU1_d : DifferentiableAt ℝ U.2.1 z := (hU.2.1.differentiable (by simp)).differentiableAt
      have hU2_d : DifferentiableAt ℝ U.2.2 z := (hU.2.2.differentiable (by simp)).differentiableAt
      have hA1_d : DifferentiableAt ℝ A0x z := (hA0x_cd.differentiable (by norm_num)).differentiableAt
      have hA2_d : DifferentiableAt ℝ A0y z := (hA0y_cd.differentiable (by norm_num)).differentiableAt
      have hdy_ψx : dy ψx z = dy (dx χe) z - dy U.2.1 z + dy A0x z := by
        unfold ψx
        have h1 := dy_add (f := fun w => dx χe w + -U.2.1 w) (g := A0x) (hdx_d1.add hU1_d.neg) hA1_d
        have h2 := dy_add (f := dx χe) (g := fun w => -U.2.1 w) hdx_d1 hU1_d.neg
        rw [show (fun w => dx χe w - U.2.1 w + A0x w) = fun w => (dx χe w + -U.2.1 w) + A0x w by funext w; ring,
          h1, h2, show dy (fun w => -U.2.1 w) z = -dy U.2.1 z by unfold dy; exact deriv.neg]; ring
      have hdx_ψy : dx ψy z = dx (dy χe) z - dx U.2.2 z + dx A0y z := by
        unfold ψy
        have h1 := dx_add (f := fun w => dy χe w + -U.2.2 w) (g := A0y) (hdy_d1.add hU2_d.neg) hA2_d
        have h2 := dx_add (f := dy χe) (g := fun w => -U.2.2 w) hdy_d1 hU2_d.neg
        rw [show (fun w => dy χe w - U.2.2 w + A0y w) = fun w => (dy χe w + -U.2.2 w) + A0y w by funext w; ring,
          h1, h2, show dx (fun w => -U.2.2 w) z = -dx U.2.2 z by unfold dx; exact deriv.neg]; ring
      rw [hdy_ψx, hdx_ψy, dx_dy_comm_c2 hχe_cd z]; unfold magB; linarith [hA0_curl z hz]
    have hbd0 : ∀ z ∈ frontier unitDisk, Ge z - h = 0 := fun z hz => sub_eq_zero.2 (hGe_bdry z hz)
    have h1 := ibp_dy_unitDisk_zero (f := ψx) (g := fun z => Ge z - h) hψx_cd ((hB0_cd.of_le (by norm_num)).sub contDiff_const) hbd0
    have h2 := ibp_dx_unitDisk_zero (f := ψy) (g := fun z => Ge z - h) hψy_cd ((hB0_cd.of_le (by norm_num)).sub contDiff_const) hbd0
    have hdy_s : ∀ z, dy (fun w => Ge w - h) z = dy Ge z := fun z => by unfold dy; exact deriv_sub_const h
    have hdx_s : ∀ z, dx (fun w => Ge w - h) z = dx Ge z := fun z => by unfold dx; exact deriv_sub_const h
    simp_rw [hdy_s] at h1; simp_rw [hdx_s] at h2
    have hi1 : IntegrableOn (fun z => ψx z * dy Ge z) unitDisk volume :=
      hint_unitDisk_of_cont (hψx_cd.continuous.mul (contDiff_dy (n := 1) hB0_cd).continuous)
    have hi2 : IntegrableOn (fun z => dy ψx z * (Ge z - h)) unitDisk volume :=
      hint_unitDisk_of_cont ((cont_dy_of_contDiff hψx_cd).mul (hB0_cd.continuous.sub continuous_const))
    have hi3 : IntegrableOn (fun z => ψy z * dx Ge z) unitDisk volume :=
      hint_unitDisk_of_cont (hψy_cd.continuous.mul (contDiff_dx (n := 1) hB0_cd).continuous)
    have hi4 : IntegrableOn (fun z => dx ψy z * (Ge z - h)) unitDisk volume :=
      hint_unitDisk_of_cont ((cont_dx_of_contDiff hψy_cd).mul (hB0_cd.continuous.sub continuous_const))
    rw [integral_add (f := fun z => ψx z * dy Ge z) (g := fun z => dy ψx z * (Ge z - h)) hi1 hi2] at h1
    rw [integral_add (f := fun z => ψy z * dx Ge z) (g := fun z => dx ψy z * (Ge z - h)) hi3 hi4] at h2
    have hstep1 : ∫ z in unitDisk, 2 * (Ge z - h) * (magB U z - Ge z) =
        2 * ∫ z in unitDisk, (dy ψx z * (Ge z - h) - dx ψy z * (Ge z - h)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun unitDisk_isOpen.measurableSet fun z hz => by rw [hcurl_ψ z hz]; ring
    rw [hstep1, integral_sub (f := fun z => dy ψx z * (Ge z - h)) (g := fun z => dx ψy z * (Ge z - h)) hi2 hi4]
    have hdiff_ibp : (∫ z in unitDisk, dy ψx z * (Ge z - h)) - (∫ z in unitDisk, dx ψy z * (Ge z - h)) =
        ∫ z in unitDisk, (ψy z * dx Ge z - ψx z * dy Ge z) := by
      rw [integral_sub (f := fun z => ψy z * dx Ge z) (g := fun z => ψx z * dy Ge z) hi3 hi1]; linarith
    rw [hdiff_ibp]
    congr 1; refine setIntegral_congr_fun unitDisk_isOpen.measurableSet fun z hz => ?_
    obtain ⟨hxB, hyB⟩ := hB0_grad z hz; rw [hxB, show dy Ge z = -Fe z ^ 2 * (-z.im * Ce z) by linarith]; unfold A0x A0y; ring
  -- Combine everything
  have hi_E : IntegrableOn (fun z =>
      Fe z ^ 2 * (dx ρe z ^ 2 + dy ρe z ^ 2) +
      Fe z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) +
      (magB U z - Ge z) ^ 2 +
      K ^ 2 / 4 * Fe z ^ 4 * (1 - ρe z ^ 2) ^ 2) unitDisk volume :=
    hint_unitDisk_of_cont (((((hf0_cd.continuous.pow 2).mul (((contDiff_dx (n := 1) hρe_cd).continuous.pow 2).add ((contDiff_dy (n := 1) hρe_cd).continuous.pow 2))).add
      (((hf0_cd.continuous.pow 2).mul (hρe_cd.continuous.pow 2)).mul ((hψx_cd.continuous.pow 2).add (hψy_cd.continuous.pow 2)))).add
      (((contDiff_magB hU).continuous.sub hB0_cd.continuous).pow 2)).add
      ((continuous_const.mul (hf0_cd.continuous.pow 4)).mul ((continuous_const.sub (hρe_cd.continuous.pow 2)).pow 2)))
  have hi_I1 : IntegrableOn (fun z =>
      (dx Fe z * dx (fun w => Fe w * (ρe w ^ 2 - 1)) z + dy Fe z * dy (fun w => Fe w * (ρe w ^ 2 - 1)) z) +
      (Fe z ^ 2 * (ρe z ^ 2 - 1) * (A0x z ^ 2 + A0y z ^ 2) +
       K ^ 2 / 2 * (Fe z ^ 2 - 1) * Fe z ^ 2 * (ρe z ^ 2 - 1))) unitDisk volume := by
    have hg1_cd : ContDiff ℝ 1 (fun w => Fe w * (ρe w ^ 2 - 1)) :=
      (hf0_cd.of_le (by norm_num)).mul (((hρe_cd.of_le (by norm_num)).pow 2).sub contDiff_const)
    exact hint_unitDisk_of_cont ((((contDiff_dx (n := 1) hf0_cd).continuous.mul (cont_dx_of_contDiff hg1_cd)).add
      ((contDiff_dy (n := 1) hf0_cd).continuous.mul (cont_dy_of_contDiff hg1_cd))).add
      ((((hf0_cd.continuous.pow 2).mul ((hρe_cd.continuous.pow 2).sub continuous_const)).mul ((hA0x_cd.continuous.pow 2).add (hA0y_cd.continuous.pow 2))).add
       (((continuous_const.mul ((hf0_cd.continuous.pow 2).sub continuous_const)).mul (hf0_cd.continuous.pow 2)).mul ((hρe_cd.continuous.pow 2).sub continuous_const))))
  have hi_I2 : IntegrableOn (fun z => 2 * (Ge z - h) * (magB U z - Ge z)) unitDisk volume :=
    hint_unitDisk_of_cont ((continuous_const.mul (hB0_cd.continuous.sub continuous_const)).mul ((contDiff_magB hU).continuous.sub hB0_cd.continuous))
  have hi_cr : IntegrableOn (fun z => 2 * Fe z ^ 2 * ρe z ^ 2 * (A0x z * ψx z + A0y z * ψy z)) unitDisk volume :=
    hint_unitDisk_of_cont (((continuous_const.mul (hf0_cd.continuous.pow 2)).mul (hρe_cd.continuous.pow 2)).mul
      ((hA0x_cd.continuous.mul hψx_cd.continuous).add (hA0y_cd.continuous.mul hψy_cd.continuous)))
  have hcomb : 2 * ∫ z in unitDisk, (glG K h U z - glG K h (radialField sol) z) =
      E₀ + 2 * ∫ z in unitDisk, Fe z ^ 2 * (1 - ρe z ^ 2) * (A0x z * ψx z + A0y z * ψy z) := by
    have hE_add1 : IntegrableOn (fun z =>
        (Fe z ^ 2 * (dx ρe z ^ 2 + dy ρe z ^ 2) + Fe z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) +
          (magB U z - Ge z) ^ 2 + K ^ 2 / 4 * Fe z ^ 4 * (1 - ρe z ^ 2) ^ 2) +
        ((dx Fe z * dx (fun w => Fe w * (ρe w ^ 2 - 1)) z + dy Fe z * dy (fun w => Fe w * (ρe w ^ 2 - 1)) z) +
          (Fe z ^ 2 * (ρe z ^ 2 - 1) * (A0x z ^ 2 + A0y z ^ 2) +
            K ^ 2 / 2 * (Fe z ^ 2 - 1) * Fe z ^ 2 * (ρe z ^ 2 - 1)))) unitDisk volume := hi_E.add hi_I1
    have hE_add2 : IntegrableOn (fun z =>
        ((Fe z ^ 2 * (dx ρe z ^ 2 + dy ρe z ^ 2) + Fe z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) +
          (magB U z - Ge z) ^ 2 + K ^ 2 / 4 * Fe z ^ 4 * (1 - ρe z ^ 2) ^ 2) +
        ((dx Fe z * dx (fun w => Fe w * (ρe w ^ 2 - 1)) z + dy Fe z * dy (fun w => Fe w * (ρe w ^ 2 - 1)) z) +
          (Fe z ^ 2 * (ρe z ^ 2 - 1) * (A0x z ^ 2 + A0y z ^ 2) +
            K ^ 2 / 2 * (Fe z ^ 2 - 1) * Fe z ^ 2 * (ρe z ^ 2 - 1)))) +
        2 * (Ge z - h) * (magB U z - Ge z)) unitDisk volume := hE_add1.add hi_I2
    have hsplit_sub := integral_sub
      (f := fun z =>
        (Fe z ^ 2 * (dx ρe z ^ 2 + dy ρe z ^ 2) + Fe z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) +
          (magB U z - Ge z) ^ 2 + K ^ 2 / 4 * Fe z ^ 4 * (1 - ρe z ^ 2) ^ 2) +
        ((dx Fe z * dx (fun w => Fe w * (ρe w ^ 2 - 1)) z + dy Fe z * dy (fun w => Fe w * (ρe w ^ 2 - 1)) z) +
          (Fe z ^ 2 * (ρe z ^ 2 - 1) * (A0x z ^ 2 + A0y z ^ 2) +
            K ^ 2 / 2 * (Fe z ^ 2 - 1) * Fe z ^ 2 * (ρe z ^ 2 - 1))) +
        2 * (Ge z - h) * (magB U z - Ge z))
      (g := fun z => 2 * Fe z ^ 2 * ρe z ^ 2 * (A0x z * ψx z + A0y z * ψy z)) hE_add2 hi_cr
    have hsplit_add2 := integral_add
      (f := fun z =>
        (Fe z ^ 2 * (dx ρe z ^ 2 + dy ρe z ^ 2) + Fe z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) +
          (magB U z - Ge z) ^ 2 + K ^ 2 / 4 * Fe z ^ 4 * (1 - ρe z ^ 2) ^ 2) +
        ((dx Fe z * dx (fun w => Fe w * (ρe w ^ 2 - 1)) z + dy Fe z * dy (fun w => Fe w * (ρe w ^ 2 - 1)) z) +
          (Fe z ^ 2 * (ρe z ^ 2 - 1) * (A0x z ^ 2 + A0y z ^ 2) +
            K ^ 2 / 2 * (Fe z ^ 2 - 1) * Fe z ^ 2 * (ρe z ^ 2 - 1))))
      (g := fun z => 2 * (Ge z - h) * (magB U z - Ge z)) hE_add1 hi_I2
    have hsplit_add1 := integral_add
      (f := fun z =>
        Fe z ^ 2 * (dx ρe z ^ 2 + dy ρe z ^ 2) + Fe z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) +
          (magB U z - Ge z) ^ 2 + K ^ 2 / 4 * Fe z ^ 4 * (1 - ρe z ^ 2) ^ 2)
      (g := fun z =>
        (dx Fe z * dx (fun w => Fe w * (ρe w ^ 2 - 1)) z + dy Fe z * dy (fun w => Fe w * (ρe w ^ 2 - 1)) z) +
          (Fe z ^ 2 * (ρe z ^ 2 - 1) * (A0x z ^ 2 + A0y z ^ 2) +
            K ^ 2 / 2 * (Fe z ^ 2 - 1) * Fe z ^ 2 * (ρe z ^ 2 - 1))) hi_E hi_I1
    have hpt' : ∀ z ∈ unitDisk,
        2 * (glG K h U z - glG K h (radialField sol) z) =
          ((Fe z ^ 2 * (dx ρe z ^ 2 + dy ρe z ^ 2) + Fe z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) +
              (magB U z - Ge z) ^ 2 + K ^ 2 / 4 * Fe z ^ 4 * (1 - ρe z ^ 2) ^ 2) +
            ((dx Fe z * dx (fun w => Fe w * (ρe w ^ 2 - 1)) z + dy Fe z * dy (fun w => Fe w * (ρe w ^ 2 - 1)) z) +
              (Fe z ^ 2 * (ρe z ^ 2 - 1) * (A0x z ^ 2 + A0y z ^ 2) +
                K ^ 2 / 2 * (Fe z ^ 2 - 1) * Fe z ^ 2 * (ρe z ^ 2 - 1))) +
            2 * (Ge z - h) * (magB U z - Ge z)) -
          2 * Fe z ^ 2 * ρe z ^ 2 * (A0x z * ψx z + A0y z * ψy z) := fun z hz => by
      rw [hpt z hz]; ring
    rw [← integral_const_mul, setIntegral_congr_fun unitDisk_isOpen.measurableSet hpt',
        hsplit_sub, hsplit_add2, hsplit_add1, hIBP1, add_zero, hIBP2]
    have hi_a : IntegrableOn (fun z => Fe z ^ 2 * (A0x z * ψx z + A0y z * ψy z)) unitDisk volume :=
      hint_unitDisk_of_cont ((hf0_cd.continuous.pow 2).mul ((hA0x_cd.continuous.mul hψx_cd.continuous).add (hA0y_cd.continuous.mul hψy_cd.continuous)))
    have hdiff_cr : 2 * (∫ z in unitDisk, Fe z ^ 2 * (A0x z * ψx z + A0y z * ψy z)) -
        ∫ z in unitDisk, 2 * Fe z ^ 2 * ρe z ^ 2 * (A0x z * ψx z + A0y z * ψy z) =
        2 * ∫ z in unitDisk, Fe z ^ 2 * (1 - ρe z ^ 2) * (A0x z * ψx z + A0y z * ψy z) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hi_a.const_mul 2) hi_cr]
      refine setIntegral_congr_fun unitDisk_isOpen.measurableSet fun z _ => by ring
    linarith [hdiff_cr]
  linarith [hdiff_le, hcomb]


end SingleWellRefute
