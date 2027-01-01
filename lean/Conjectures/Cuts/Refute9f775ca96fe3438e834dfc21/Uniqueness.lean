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
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.UniquenessBase
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.UniquenessCross

namespace SingleWellRefute

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff Classical

/-- Main uniqueness theorem: any zero-free global minimizer for K ≥ 10^140 agrees radially with sol on unitDisk. -/
theorem minim_eq_radial_of_no_zeros {K h : ℝ} {U : Field} (sol : RadialSol K h)
    (hK : (10 : ℝ) ^ 140 ≤ K) (hh : 0 < h) (hhK : h ^ 4 ≤ K)
    (hmin : minimF K h U) (hzero : ∀ z ∈ closure unitDisk, U.1 z ≠ 0) :
    (∀ z ∈ unitDisk, ‖U.1 z‖ ^ 2 = sol.F (projI (z.re ^ 2 + z.im ^ 2)) ^ 2) ∧
    (∀ z ∈ unitDisk, magB U z = sol.G (projI (z.re ^ 2 + z.im ^ 2))) := by
  have hU := hmin.1
  have hK_pos : 0 < K := by linarith
  have hK_100 : (100 : ℝ) ≤ K := by linarith
  have hK_16 : (10 : ℝ) ^ 16 ≤ K := by linarith
  have hh_le_K : h ≤ K ^ ((1 : ℝ) / 4) := by
    by_contra hgt; push Not at hgt
    have hp := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 4 ≠ 0)
    rw [← Real.rpow_natCast (K ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hK_pos.le] at hp; norm_num at hp; linarith
  have hK14_ge : (10 : ℝ) ^ 35 ≤ K ^ ((1 : ℝ) / 4) := by
    have : ((10 : ℝ) ^ 35) ^ 4 ≤ (K ^ ((1 : ℝ) / 4)) ^ 4 := by
      rw [← Real.rpow_natCast (K ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hK_pos.le]; norm_num; linarith
    by_contra hgt; push Not at hgt
    linarith [pow_lt_pow_left₀ hgt (Real.rpow_pos_of_pos hK_pos _).le (by norm_num : 4 ≠ 0)]
  have h8 : 8 * h ≤ K := by
    have hK34 : (8 : ℝ) ≤ K ^ ((3 : ℝ) / 4) := by
      have h1 : (8 : ℝ) ^ 4 ≤ K ^ 3 := by
        calc (8 : ℝ) ^ 4 ≤ (10 : ℝ) ^ 140 := by norm_num
          _ ≤ K := hK
          _ ≤ K ^ 3 := by nlinarith [sq_nonneg K]
      by_contra hgt; push Not at hgt
      have hp := pow_lt_pow_left₀ hgt (Real.rpow_pos_of_pos hK_pos _).le (by norm_num : 4 ≠ 0)
      rw [← Real.rpow_natCast (K ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul hK_pos.le] at hp; norm_num at hp; linarith
    calc 8 * h ≤ K ^ ((3 : ℝ) / 4) * K ^ ((1 : ℝ) / 4) :=
          mul_le_mul hK34 hh_le_K hh.le (Real.rpow_pos_of_pos hK_pos _).le
      _ = K := by rw [← Real.rpow_add hK_pos]; norm_num
  have hnorm_le : ∀ z ∈ closure unitDisk, ‖U.1 z‖ ≤ 1 := minim_norm_le_one hK_pos.ne' hmin
  -- Step 1: C^2 radial background (Fe_r, Ge_r, Ce_r)
  obtain ⟨Fe_r, Ge_r, Ce_r, hFe_r_cd, hGe_r_cd, hCe_r_cd, hFGC_eq, hGe_d,
    hFe_lap_r, hFe_bdry_r, hA0_curl_r, hGe_bdry_r, hGe_lip⟩ := radial_background_ext sol hK hh hhK
  set f₀ : ℂ → ℝ := fun z => Fe_r (z.re ^ 2 + z.im ^ 2)
  set B₀ : ℂ → ℝ := fun z => Ge_r (z.re ^ 2 + z.im ^ 2)
  set Ce : ℂ → ℝ := fun z => Ce_r (z.re ^ 2 + z.im ^ 2)
  set A0x : ℂ → ℝ := fun z => -z.im * Ce z
  set A0y : ℂ → ℝ := fun z => z.re * Ce z
  have hr2_cd2 : ContDiff ℝ 2 (fun z : ℂ => z.re ^ 2 + z.im ^ 2) :=
    (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  have hf0_cd : ContDiff ℝ 2 f₀ := hFe_r_cd.comp hr2_cd2
  have hB0_cd : ContDiff ℝ 2 B₀ := hGe_r_cd.comp hr2_cd2
  have hCe_cd : ContDiff ℝ 1 Ce := hCe_r_cd.comp (hr2_cd2.of_le (by norm_num))
  have hA0x_cd : ContDiff ℝ 1 A0x := Complex.imCLM.contDiff.neg.mul hCe_cd
  have hA0y_cd : ContDiff ℝ 1 A0y := Complex.reCLM.contDiff.mul hCe_cd
  have hf0_bd : ∀ z ∈ closure unitDisk, 1 / 2 ≤ f₀ z ∧ f₀ z ≤ 1 ∧ |1 - f₀ z ^ 2| ≤ 4 * h ^ 2 / K ^ 2 := fun z hz => by
    have ht : z.re ^ 2 + z.im ^ 2 ∈ Icc (0 : ℝ) 1 := by
      rw [← norm_sq_eq_re_im]
      have hn : ‖z‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hz
      exact ⟨sq_nonneg _, by nlinarith [norm_nonneg z]⟩
    have hf := sol.F_bd (projI (z.re ^ 2 + z.im ^ 2))
    rw [show f₀ z = sol.F (projI (z.re ^ 2 + z.im ^ 2)) from (hFGC_eq _ ht).1]
    have hδ : 2 * h ^ 2 / K ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    refine ⟨by linarith [hf.1], hf.2, ?_⟩
    rw [abs_of_nonneg (by nlinarith [hf.1, hf.2])]
    have h1 : 1 - sol.F (projI (z.re ^ 2 + z.im ^ 2)) ≤ 2 * h ^ 2 / K ^ 2 := by linarith [hf.1]
    have h2 : 1 + sol.F (projI (z.re ^ 2 + z.im ^ 2)) ≤ 2 := by linarith [hf.2]
    rw [show 1 - sol.F (projI (z.re ^ 2 + z.im ^ 2)) ^ 2 =
          (1 - sol.F (projI (z.re ^ 2 + z.im ^ 2))) * (1 + sol.F (projI (z.re ^ 2 + z.im ^ 2))) by ring]
    exact (mul_le_mul h1 h2 (by linarith [hf.1]) (by positivity)).trans_eq (by ring)
  have hA0_bd : ∀ z ∈ closure unitDisk, A0x z ^ 2 + A0y z ^ 2 ≤ h ^ 2 / 4 := fun z hz => by
    have hn : ‖z‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hz
    have ht : z.re ^ 2 + z.im ^ 2 ∈ Icc (0 : ℝ) 1 := by
      rw [← norm_sq_eq_re_im]; exact ⟨sq_nonneg _, by nlinarith [norm_nonneg z]⟩
    have hc := sol.C_bd (projI (z.re ^ 2 + z.im ^ 2))
    rw [show A0x z ^ 2 + A0y z ^ 2 = (z.re ^ 2 + z.im ^ 2) * Ce z ^ 2 by unfold A0x A0y; ring,
        show Ce z = sol.C (projI (z.re ^ 2 + z.im ^ 2)) from (hFGC_eq _ ht).2.2]
    have hc2 : sol.C (projI (z.re ^ 2 + z.im ^ 2)) ^ 2 ≤ h ^ 2 / 4 := by nlinarith [hc.1, hc.2, hh]
    nlinarith [ht.1, ht.2, sq_nonneg (sol.C (projI (z.re ^ 2 + z.im ^ 2)))]
  have hB0_grad : ∀ z ∈ unitDisk, dx B₀ z = f₀ z ^ 2 * A0y z ∧ -dy B₀ z = f₀ z ^ 2 * A0x z := fun z _ => by
    constructor
    · rw [dx_radial (hGe_d _).differentiableAt, (hGe_d _).deriv]; unfold f₀ A0y Ce; ring
    · rw [dy_radial (hGe_d _).differentiableAt, (hGe_d _).deriv]; unfold f₀ A0x Ce; ring
  -- Step 2: Smooth phase χ and cutoff extensions χe, ρe
  obtain ⟨r₀, χ, hr₀_gt1, hne_r₀, hχ_cd, _, hU_polar⟩ := exists_smooth_phase hU.1 hzero
  have hf0_open : IsOpen {z : ℂ | 0 < f₀ z} := isOpen_lt continuous_const hf0_cd.continuous
  obtain ⟨εf, hεf_pos, hεf_sub⟩ := unitDisk_isCompact_closure.exists_thickening_subset_open hf0_open
    fun z hz => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hf0_bd z hz).1
  set r₁ := min r₀ (1 + εf / 2)
  have hr₁_gt1 : 1 < r₁ := lt_min hr₀_gt1 (by linarith)
  set s₀ := (2 + r₁) / 3
  set s₁ := (1 + 2 * r₁) / 3
  have hs0_gt1 : 1 < s₀ := by unfold s₀; linarith
  have hs01 : s₀ < s₁ := by unfold s₀ s₁; linarith
  have hs1_lt : s₁ < r₁ := by unfold s₁; linarith
  obtain ⟨κ, hκ_cd, hκ_one, hκ_zero⟩ := exists_disk_cutoff (by linarith : 0 < s₀) hs01
  set χe : ℂ → ℝ := fun z => κ z * χ z
  set ρe : ℂ → ℝ := fun z => κ z * (‖U.1 z‖ / f₀ z)
  have hmem_r₁ : ∀ z : ℂ, ‖z‖ < r₁ → z ∈ ball (0 : ℂ) r₀ ∧ 0 < f₀ z := fun z hz => by
    refine ⟨by rw [mem_ball_zero_iff]; exact lt_of_lt_of_le hz (min_le_left _ _), hεf_sub ?_⟩
    rw [Metric.mem_thickening_iff]
    by_cases h1 : ‖z‖ ≤ 1
    · exact ⟨z, by rw [unitDisk_closure, mem_closedBall_zero_iff]; exact h1, by simpa using hεf_pos⟩
    · push Not at h1
      refine ⟨(1 / ‖z‖ : ℝ) * z, ?_, ?_⟩
      · rw [unitDisk_closure, mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), one_div_mul_cancel (by linarith : ‖z‖ ≠ 0)]
      · rw [dist_eq_norm, show z - (1 / ‖z‖ : ℝ) * z = ((1 - 1 / ‖z‖ : ℝ) : ℂ) * z by push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one (by linarith)]; linarith),
            sub_mul, one_mul, one_div_mul_cancel (by linarith : ‖z‖ ≠ 0)]
        have : ‖z‖ < 1 + εf / 2 := lt_of_lt_of_le hz (min_le_right _ _)
        linarith
  have hχe_cd : ContDiff ℝ 2 χe := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : ‖z‖ < r₁
    · exact hκ_cd.contDiffAt.mul (hχ_cd.contDiffAt (isOpen_ball.mem_nhds (hmem_r₁ z hz).1))
    · have hgt : s₁ < ‖z‖ := lt_of_lt_of_le hs1_lt (not_lt.1 hz)
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt) fun w hw => by
          simp [χe, hκ_zero w hw.le])
  have hρe_cd : ContDiff ℝ 2 ρe := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : ‖z‖ < r₁
    · obtain ⟨hz0, hfp⟩ := hmem_r₁ z hz
      have hUn_cd : ContDiffAt ℝ 2 (fun w => ‖U.1 w‖) z := by
        have hns_pos : 0 < ‖U.1 z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (hne_r₀ z hz0))
        have hns_cd : ContDiffAt ℝ 2 (fun w => (U.1 w).re ^ 2 + (U.1 w).im ^ 2) z :=
          ((Complex.reCLM.contDiff.comp (hU.1.of_le (by simp))).pow 2 |>.add
           ((Complex.imCLM.contDiff.comp (hU.1.of_le (by simp))).pow 2)).contDiffAt
        have hsq_eq : (fun w => ‖U.1 w‖) = fun w => Real.sqrt ((U.1 w).re ^ 2 + (U.1 w).im ^ 2) :=
          funext fun w => by rw [← norm_sq_eq_re_im, Real.sqrt_sq (norm_nonneg _)]
        rw [hsq_eq]
        exact (Real.contDiffAt_sqrt (by rw [← norm_sq_eq_re_im]; exact hns_pos.ne')).comp z hns_cd
      exact hκ_cd.contDiffAt.mul (hUn_cd.div hf0_cd.contDiffAt hfp.ne')
    · have hgt : s₁ < ‖z‖ := lt_of_lt_of_le hs1_lt (not_lt.1 hz)
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt) fun w hw => by
          simp [ρe, hκ_zero w hw.le])
  have hχ_eq_cl : ∀ z ∈ closure unitDisk, χe =ᶠ[𝓝 z] χ ∧ ρe =ᶠ[𝓝 z] (fun w => ‖U.1 w‖ / f₀ w) := fun z hz => by
    have hlt : ‖z‖ < s₀ := lt_of_le_of_lt (by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hz) hs0_gt1
    refine ⟨Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hlt) fun w hw => by
      simp [χe, hκ_one w hw.le],
      Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hlt) fun w hw => by
      simp [ρe, hκ_one w hw.le]⟩
  have hU_eq_cl : ∀ z ∈ closure unitDisk, U.1 z = ((f₀ z * ρe z : ℝ) : ℂ) * Complex.exp ((χe z : ℂ) * Complex.I) := fun z hz => by
    have hlt : ‖z‖ < r₁ := lt_of_le_of_lt (by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hz) (hs0_gt1.trans (hs01.trans hs1_lt))
    obtain ⟨hz0, hfp⟩ := hmem_r₁ z hlt
    rw [(hχ_eq_cl z hz).1.eq_of_nhds, (hχ_eq_cl z hz).2.eq_of_nhds, mul_div_cancel₀ _ hfp.ne']
    exact hU_polar z hz0
  have hU_nb_cl : ∀ z ∈ closure unitDisk, U.1 =ᶠ[𝓝 z] fun w => ((f₀ w * ρe w : ℝ) : ℂ) * Complex.exp ((χe w : ℂ) * Complex.I) := fun z hz => by
    have hlt : ‖z‖ < s₀ := lt_of_le_of_lt (by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hz) hs0_gt1
    refine Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hlt) fun w hw => ?_
    have hw_r1 : ‖w‖ < r₁ := lt_trans hw (hs01.trans hs1_lt)
    obtain ⟨hw0, hfp⟩ := hmem_r₁ w hw_r1
    simp only [χe, ρe, hκ_one w hw.le, one_mul, mul_div_cancel₀ _ hfp.ne']
    exact hU_polar w hw0
  have hρe_pos_cl : ∀ z ∈ closure unitDisk, 0 < ρe z := fun z hz => by
    have hlt : ‖z‖ < r₁ := lt_of_le_of_lt (by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hz) (hs0_gt1.trans (hs01.trans hs1_lt))
    obtain ⟨hz0, hfp⟩ := hmem_r₁ z hlt
    rw [(hχ_eq_cl z hz).2.eq_of_nhds]
    exact div_pos (norm_pos_iff.2 (hne_r₀ z hz0)) hfp
  set ψx : ℂ → ℝ := fun z => dx χe z - U.2.1 z + A0x z
  set ψy : ℂ → ℝ := fun z => dy χe z - U.2.2 z + A0y z
  set E₀ : ℝ := ∫ z in unitDisk,
    (f₀ z ^ 2 * (dx ρe z ^ 2 + dy ρe z ^ 2) +
     f₀ z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) +
     (magB U z - B₀ z) ^ 2 +
     K ^ 2 / 4 * f₀ z ^ 4 * (1 - ρe z ^ 2) ^ 2)
  have hA0x_c := hA0x_cd.continuous; have hA0y_c := hA0y_cd.continuous
  have hψx_cd : ContDiff ℝ 1 ψx := ((contDiff_dx (n := 1) hχe_cd).sub (hU.2.1.of_le (by simp))).add hA0x_cd
  have hψy_cd : ContDiff ℝ 1 ψy := ((contDiff_dy (n := 1) hχe_cd).sub (hU.2.2.of_le (by simp))).add hA0y_cd
  have hE_nn : 0 ≤ E₀ := setIntegral_nonneg unitDisk_isOpen.measurableSet fun _ _ => by positivity
  -- Lassoued-Mironescu inequality
  have hLM : E₀ + 2 * ∫ z in unitDisk, f₀ z ^ 2 * (1 - ρe z ^ 2) * (A0x z * ψx z + A0y z * ψy z) ≤ 0 :=
    lassoued_mironescu_ineq sol hmin hf0_cd hB0_cd hCe_cd hχe_cd hρe_cd
      hU_eq_cl hU_nb_cl (fun z hz => by linarith [(hf0_bd z hz).1]) hρe_pos_cl
      (fun z hz => by
        have ht : z.re ^ 2 + z.im ^ 2 ∈ Icc (0 : ℝ) 1 := by
          rw [← norm_sq_eq_re_im]; have : ‖z‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hz
          exact ⟨sq_nonneg _, by nlinarith [norm_nonneg z]⟩
        exact (hFGC_eq _ ht).1)
      (fun z hz => by
        have ht : z.re ^ 2 + z.im ^ 2 ∈ Icc (0 : ℝ) 1 := by
          rw [← norm_sq_eq_re_im]; have : ‖z‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hz
          exact ⟨sq_nonneg _, by nlinarith [norm_nonneg z]⟩
        exact (hFGC_eq _ ht).2.2)
      (fun z hz => by
        have ht : z.re ^ 2 + z.im ^ 2 ∈ Icc (0 : ℝ) 1 := by
          rw [← norm_sq_eq_re_im]; have : ‖z‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hz
          exact ⟨sq_nonneg _, by nlinarith [norm_nonneg z]⟩
        exact (hFGC_eq _ ht).2.1)
      hFe_lap_r hFe_bdry_r hA0_curl_r hB0_grad hGe_bdry_r
  -- Prove E₀ = 0 by contradiction using Coulomb decomposition + clearing out + boxUnion_bound
  have hE0_eq : E₀ = 0 := by
    by_contra hE0_ne
    have hE0_pos : 0 < E₀ := lt_of_le_of_ne hE_nn (Ne.symm hE0_ne)
    -- Step 3: Coulomb field a = greenA (magB U - B₀) and potential φ
    set fB : ℂ → ℝ := fun z => magB U z - B₀ z
    have hfB_cd : ContDiff ℝ 2 fB := ((contDiff_top_magB hU).of_le (by simp)).sub hB0_cd
    set ax : ℂ → ℝ := greenAx fB
    set ay : ℂ → ℝ := greenAy fB
    obtain ⟨hψG_cd, hψG_dx, hψG_dy, _, _, hcurl_a⟩ := greenPsi_c2_and_pde hfB_cd
    have hax_cd : ContDiffOn ℝ 1 ax unitDisk := by
      have hf1 : ContDiffOn ℝ 1 (fun z => -(fderiv ℝ (greenPsi fB) z) Complex.I) unitDisk :=
        ((hψG_cd.fderiv_of_isOpen unitDisk_isOpen (m := 1) (by norm_num)).clm_apply contDiffOn_const).neg
      exact hf1.congr fun z hz => by
        dsimp only [ax, Pi.neg_apply]
        rw [← dy_eq_fderiv ((hψG_cd.contDiffAt (unitDisk_isOpen.mem_nhds hz)).differentiableAt (by norm_num))]
        linarith [hψG_dy z hz]
    have hay_cd : ContDiffOn ℝ 1 ay unitDisk := by
      have hf1 : ContDiffOn ℝ 1 (fun z => (fderiv ℝ (greenPsi fB) z) 1) unitDisk :=
        (hψG_cd.fderiv_of_isOpen unitDisk_isOpen (m := 1) (by norm_num)).clm_apply contDiffOn_const
      exact hf1.congr fun z hz => by
        dsimp only [ay]
        rw [← dx_eq_fderiv ((hψG_cd.contDiffAt (unitDisk_isOpen.mem_nhds hz)).differentiableAt (by norm_num))]
        exact (hψG_dx z hz).symm
    have hax_c := greenAx_continuousOn_closure hfB_cd.continuous.continuousOn
    have hay_c := greenAy_continuousOn_closure hfB_cd.continuous.continuousOn
    have ha_l2 : ∫ z in unitDisk, (ax z ^ 2 + ay z ^ 2) ≤ 4 * E₀ := by
      have h1 := greenA_l2_bound hfB_cd
      have h2 : ∫ z in unitDisk, fB z ^ 2 ≤ E₀ :=
        setIntegral_mono_on (hint_unitDisk_of_cont (hfB_cd.continuous.pow 2))
          (hint_unitDisk_of_cont (e0_cont hf0_cd hB0_cd hρe_cd hψx_cd hψy_cd hU))
          unitDisk_isOpen.measurableSet fun z _ => by
            linarith only [show 0 ≤ f₀ z ^ 2 * (dx ρe z ^ 2 + dy ρe z ^ 2) by positivity,
              show 0 ≤ f₀ z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) by positivity,
              show 0 ≤ K ^ 2 / 4 * f₀ z ^ 4 * (1 - ρe z ^ 2) ^ 2 by positivity]
      linarith only [h1, h2]
    set ωx : ℂ → ℝ := fun z => ψx z + ax z
    set ωy : ℂ → ℝ := fun z => ψy z + ay z
    have hωx_cd : ContDiffOn ℝ 1 ωx unitDisk := (hψx_cd.contDiffOn).add hax_cd
    have hωy_cd : ContDiffOn ℝ 1 ωy unitDisk := (hψy_cd.contDiffOn).add hay_cd
    have hωx_c : ContinuousOn ωx (closure unitDisk) := hψx_cd.continuous.continuousOn.add hax_c
    have hωy_c : ContinuousOn ωy (closure unitDisk) := hψy_cd.continuous.continuousOn.add hay_c
    have hcurl_ω : ∀ z ∈ unitDisk, dx ωy z = dy ωx z := fun z hz => by
      have h1 : dx ψy z - dy ψx z = -fB z := by
        have hdx_d1 : DifferentiableAt ℝ (dx χe) z := ((contDiff_dx (n := 1) hχe_cd).differentiable (by norm_num)).differentiableAt
        have hdy_d1 : DifferentiableAt ℝ (dy χe) z := ((contDiff_dy (n := 1) hχe_cd).differentiable (by norm_num)).differentiableAt
        have hU1_d : DifferentiableAt ℝ U.2.1 z := (hU.2.1.differentiable (by simp)).differentiableAt
        have hU2_d : DifferentiableAt ℝ U.2.2 z := (hU.2.2.differentiable (by simp)).differentiableAt
        have hA1_d : DifferentiableAt ℝ A0x z := (hA0x_cd.differentiable (by norm_num)).differentiableAt
        have hA2_d : DifferentiableAt ℝ A0y z := (hA0y_cd.differentiable (by norm_num)).differentiableAt
        have hdy_ψx : dy ψx z = dy (dx χe) z - dy U.2.1 z + dy A0x z := by
          unfold ψx
          rw [show (fun w => dx χe w - U.2.1 w + A0x w) = fun w => (dx χe w + -U.2.1 w) + A0x w by funext w; ring,
            dy_add (f := fun w => dx χe w + -U.2.1 w) (g := A0x) (hdx_d1.add hU1_d.neg) hA1_d,
            dy_add (f := dx χe) (g := fun w => -U.2.1 w) hdx_d1 hU1_d.neg,
            show dy (fun w => -U.2.1 w) z = -dy U.2.1 z by unfold dy; exact deriv.neg]; ring
        have hdx_ψy : dx ψy z = dx (dy χe) z - dx U.2.2 z + dx A0y z := by
          unfold ψy
          rw [show (fun w => dy χe w - U.2.2 w + A0y w) = fun w => (dy χe w + -U.2.2 w) + A0y w by funext w; ring,
            dx_add (f := fun w => dy χe w + -U.2.2 w) (g := A0y) (hdy_d1.add hU2_d.neg) hA2_d,
            dx_add (f := dy χe) (g := fun w => -U.2.2 w) hdy_d1 hU2_d.neg,
            show dx (fun w => -U.2.2 w) z = -dx U.2.2 z by unfold dx; exact deriv.neg]; ring
        rw [hdx_ψy, hdy_ψx, dx_dy_comm_c2 hχe_cd z]; unfold fB magB; linarith [hA0_curl_r z hz]
      have h2 := hcurl_a z hz
      have hdx_ωy : dx ωy z = dx ψy z + dx ay z :=
        dx_add ((hψy_cd.differentiable (by norm_num)).differentiableAt)
          ((hay_cd.contDiffAt (unitDisk_isOpen.mem_nhds hz)).differentiableAt (by norm_num))
      have hdy_ωx : dy ωx z = dy ψx z + dy ax z :=
        dy_add ((hψx_cd.differentiable (by norm_num)).differentiableAt)
          ((hax_cd.contDiffAt (unitDisk_isOpen.mem_nhds hz)).differentiableAt (by norm_num))
      linarith
    set φ : ℂ → ℝ := fun z => ∫ t in (0 : ℝ)..1, (z.re * ωx ((t : ℂ) * z) + z.im * ωy ((t : ℂ) * z))
    have hφ_fderiv : ∀ z ∈ unitDisk, HasFDerivAt φ (ωx z • Complex.reCLM + ωy z • Complex.imCLM) z :=
      fun z hz => homotopy_hasFDerivAt_c1 hωx_cd hωy_cd hcurl_ω hz
    have hφ_dx : ∀ z ∈ unitDisk, dx φ z = ωx z := fun z hz => by
      rw [dx_eq_fderiv (hφ_fderiv z hz).differentiableAt, (hφ_fderiv z hz).fderiv]; simp
    have hφ_dy : ∀ z ∈ unitDisk, dy φ z = ωy z := fun z hz => by
      rw [dy_eq_fderiv (hφ_fderiv z hz).differentiableAt, (hφ_fderiv z hz).fderiv]; simp
    have hφ_cd2 : ContDiffOn ℝ 2 φ unitDisk := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen unitDisk_isOpen]
      refine ⟨fun z hz => (hφ_fderiv z hz).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      refine ((hωx_cd.smul contDiffOn_const).add (hωy_cd.smul contDiffOn_const)).congr fun z hz =>
        (hφ_fderiv z hz).fderiv
    -- Step 4: Bad-cell cover S_bad (d = 1 / (2 K)) and S_big (3x3 dilation)
    set d : ℝ := 1 / (2 * K)
    have hd_pos : 0 < d := by positivity
    have hd_le1 : d ≤ 1 := by unfold d; rw [div_le_one (by positivity)]; linarith
    set Mg : ℕ := Nat.ceil (1 / d) + 2
    set gridBox : Finset (ℤ × ℤ) := Finset.Icc (-(Mg : ℤ)) Mg ×ˢ Finset.Icc (-(Mg : ℤ)) Mg
    set S_bad : Finset (ℤ × ℤ) := gridBox.filter fun p =>
      ∃ z ∈ closure unitDisk, (p.1 : ℝ) * d ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * d ∧
        (p.2 : ℝ) * d ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * d ∧ ‖U.1 z‖ < 1 / 2
    have hS_bad_cover : ∀ z ∈ closure unitDisk, ‖U.1 z‖ < 1 / 2 →
        ∃ p ∈ S_bad, (p.1 : ℝ) * d ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * d ∧
          (p.2 : ℝ) * d ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * d := fun z hz hlt => by
      set i : ℤ := ⌊z.re / d⌋; set j : ℤ := ⌊z.im / d⌋
      have hzr : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans (by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hz)
      have hzi : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans (by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hz)
      have hbd_i : -(Mg : ℤ) ≤ i ∧ i ≤ Mg := by
        have h1 : -(1 / d) ≤ z.re / d := by rw [← neg_div]; exact div_le_div_of_nonneg_right (abs_le.1 hzr).1 hd_pos.le
        have h2 : z.re / d ≤ 1 / d := div_le_div_of_nonneg_right (abs_le.1 hzr).2 hd_pos.le
        have hc : 1 / d ≤ (Nat.ceil (1 / d) : ℝ) := Nat.le_ceil _
        have hMg : (Nat.ceil (1 / d) : ℝ) + 2 = (Mg : ℝ) := by push_cast [Mg]; ring
        constructor
        · exact_mod_cast (show -(Mg : ℝ) ≤ (i : ℝ) by linarith [Int.sub_one_lt_floor (z.re / d)])
        · exact_mod_cast (show (i : ℝ) ≤ (Mg : ℝ) by linarith [Int.floor_le (z.re / d)])
      have hbd_j : -(Mg : ℤ) ≤ j ∧ j ≤ Mg := by
        have h1 : -(1 / d) ≤ z.im / d := by rw [← neg_div]; exact div_le_div_of_nonneg_right (abs_le.1 hzi).1 hd_pos.le
        have h2 : z.im / d ≤ 1 / d := div_le_div_of_nonneg_right (abs_le.1 hzi).2 hd_pos.le
        have hc : 1 / d ≤ (Nat.ceil (1 / d) : ℝ) := Nat.le_ceil _
        have hMg : (Nat.ceil (1 / d) : ℝ) + 2 = (Mg : ℝ) := by push_cast [Mg]; ring
        constructor
        · exact_mod_cast (show -(Mg : ℝ) ≤ (j : ℝ) by linarith [Int.sub_one_lt_floor (z.im / d)])
        · exact_mod_cast (show (j : ℝ) ≤ (Mg : ℝ) by linarith [Int.floor_le (z.im / d)])
      have hx1 : (i : ℝ) * d ≤ z.re := (le_div_iff₀ hd_pos).1 (Int.floor_le _)
      have hx2 : z.re ≤ ((i : ℝ) + 1) * d := (div_le_iff₀ hd_pos).1 (Int.lt_floor_add_one _).le
      have hy1 : (j : ℝ) * d ≤ z.im := (le_div_iff₀ hd_pos).1 (Int.floor_le _)
      have hy2 : z.im ≤ ((j : ℝ) + 1) * d := (div_le_iff₀ hd_pos).1 (Int.lt_floor_add_one _).le
      exact ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 hbd_i, Finset.mem_Icc.2 hbd_j⟩,
        z, hz, hx1, hx2, hy1, hy2, hlt⟩, hx1, hx2, hy1, hy2⟩
    -- Clearing-out multiplicity bound (each point lies in at most 25 balls ball z_p (1/K))
    have hpot_int : IntegrableOn (fun w => K ^ 2 / 4 * f₀ w ^ 4 * (1 - ρe w ^ 2) ^ 2) unitDisk volume :=
      hint_unitDisk_of_cont ((continuous_const.mul (hf0_cd.continuous.pow 4)).mul ((continuous_const.sub (hρe_cd.continuous.pow 2)).pow 2))
    have hpotU_int : IntegrableOn (fun w => K ^ 2 * (1 - ‖U.1 w‖ ^ 2) ^ 2 / 8) unitDisk volume :=
      hint_unitDisk_of_cont ((continuous_const.mul ((continuous_const.sub (hU.1.continuous.norm.pow 2)).pow 2)).div_const 8)
    have hmult_le : ∀ (f : ℂ → ℝ), (∀ w ∈ unitDisk, 0 ≤ f w) → IntegrableOn f unitDisk volume →
        ∀ (zp : ℤ × ℤ → ℂ), (∀ p ∈ S_bad, (p.1 : ℝ) * d ≤ (zp p).re ∧ (zp p).re ≤ ((p.1 : ℝ) + 1) * d ∧
          (p.2 : ℝ) * d ≤ (zp p).im ∧ (zp p).im ≤ ((p.2 : ℝ) + 1) * d) →
        ∑ p ∈ S_bad, ∫ w in unitDisk ∩ ball (zp p) (1 / K), f w ≤ 25 * ∫ w in unitDisk, f w := by
      intro f hf_nn hf_int zp hzp
      have heq_ind : ∀ p ∈ S_bad, ∫ w in unitDisk ∩ ball (zp p) (1 / K), f w =
          ∫ w in unitDisk, (ball (zp p) (1 / K)).indicator f w := fun p _ => by
        rw [← integral_indicator (unitDisk_isOpen.measurableSet.inter measurableSet_ball),
            ← integral_indicator unitDisk_isOpen.measurableSet]
        congr 1; funext w
        by_cases hw : w ∈ unitDisk
        · by_cases hb : w ∈ ball (zp p) (1 / K)
          · rw [Set.indicator_of_mem (show w ∈ unitDisk ∩ ball (zp p) (1 / K) from ⟨hw, hb⟩),
                Set.indicator_of_mem hw, Set.indicator_of_mem hb]
          · rw [Set.indicator_of_notMem (show w ∉ unitDisk ∩ ball (zp p) (1 / K) from fun h => hb h.2),
                Set.indicator_of_mem hw, Set.indicator_of_notMem hb]
        · rw [Set.indicator_of_notMem (show w ∉ unitDisk ∩ ball (zp p) (1 / K) from fun h => hw h.1),
              Set.indicator_of_notMem hw]
      rw [Finset.sum_congr rfl heq_ind,
          ← setIntegral_finset_sum_eq S_bad (fun p => (ball (zp p) (1 / K)).indicator f)
            (fun p _ => hf_int.indicator measurableSet_ball),
          ← integral_const_mul]
      refine setIntegral_mono_on
        (integrableOn_finset_sum_eq S_bad (fun p => (ball (zp p) (1 / K)).indicator f)
          (fun p _ => hf_int.indicator measurableSet_ball))
        (hf_int.const_mul 25) unitDisk_isOpen.measurableSet fun w hw => ?_
      set Iw := Finset.Icc (⌊w.re / d⌋ - 2) (⌊w.re / d⌋ + 2)
      set Jw := Finset.Icc (⌊w.im / d⌋ - 2) (⌊w.im / d⌋ + 2)
      have hsum_le : ∑ p ∈ S_bad, (ball (zp p) (1 / K)).indicator f w ≤
          ∑ p ∈ S_bad.filter (fun p => w ∈ ball (zp p) (1 / K)), f w := by
        rw [Finset.sum_filter (s := S_bad) (p := fun p => w ∈ ball (zp p) (1 / K)) (f := fun _ => f w)]
        refine Finset.sum_le_sum fun p _ => by
          by_cases hb : w ∈ ball (zp p) (1 / K)
          · rw [Set.indicator_of_mem hb, ite_eq_left hb]
          · rw [Set.indicator_of_notMem hb, ite_eq_right hb]
      have hsub_box : S_bad.filter (fun p => w ∈ ball (zp p) (1 / K)) ⊆ Iw ×ˢ Jw := fun p hp => by
        obtain ⟨hpS, hwb⟩ := Finset.mem_filter.1 hp
        obtain ⟨hx1, hx2, hy1, hy2⟩ := hzp p hpS
        have hdn : ‖w - zp p‖ < 2 * d := by
          have : 1 / K = 2 * d := by unfold d; field_simp [hK_pos.ne']
          rw [← this]; simpa [mem_ball, dist_eq_norm] using hwb
        have hxr := (Complex.abs_re_le_norm (w - zp p)).trans_lt hdn
        have hyi := (Complex.abs_im_le_norm (w - zp p)).trans_lt hdn
        rw [Complex.sub_re, abs_lt] at hxr; rw [Complex.sub_im, abs_lt] at hyi
        refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩
        · have h1 : w.re / d - 3 < (p.1 : ℝ) := by rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]; linarith only [hxr.2, hx2]
          have h2 : (⌊w.re / d⌋ - 3 : ℝ) < (p.1 : ℝ) := by linarith only [h1, Int.floor_le (w.re / d)]
          have h3 : ⌊w.re / d⌋ - 3 < p.1 := by exact_mod_cast h2
          omega
        · have h1 : (p.1 : ℝ) < w.re / d + 2 := by rw [← sub_lt_iff_lt_add, lt_div_iff₀ hd_pos]; linarith only [hxr.1, hx1]
          have h2 : (p.1 : ℝ) < (⌊w.re / d⌋ + 3 : ℝ) := by linarith only [h1, Int.lt_floor_add_one (w.re / d)]
          have h3 : p.1 < ⌊w.re / d⌋ + 3 := by exact_mod_cast h2
          omega
        · have h1 : w.im / d - 3 < (p.2 : ℝ) := by rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]; linarith only [hyi.2, hy2]
          have h2 : (⌊w.im / d⌋ - 3 : ℝ) < (p.2 : ℝ) := by linarith only [h1, Int.floor_le (w.im / d)]
          have h3 : ⌊w.im / d⌋ - 3 < p.2 := by exact_mod_cast h2
          omega
        · have h1 : (p.2 : ℝ) < w.im / d + 2 := by rw [← sub_lt_iff_lt_add, lt_div_iff₀ hd_pos]; linarith only [hyi.1, hy1]
          have h2 : (p.2 : ℝ) < (⌊w.im / d⌋ + 3 : ℝ) := by linarith only [h1, Int.lt_floor_add_one (w.im / d)]
          have h3 : p.2 < ⌊w.im / d⌋ + 3 := by exact_mod_cast h2
          omega
      have hcard_box : (Iw ×ˢ Jw).card ≤ 25 := by
        rw [Finset.card_product]
        have h1 : Iw.card = 5 := by unfold Iw; simp [Int.card_Icc]; omega
        have h2 : Jw.card = 5 := by unfold Jw; simp [Int.card_Icc]; omega
        rw [h1, h2]
      calc ∑ p ∈ S_bad, (ball (zp p) (1 / K)).indicator f w
          ≤ ∑ p ∈ S_bad.filter (fun p => w ∈ ball (zp p) (1 / K)), f w := hsum_le
        _ = ((S_bad.filter (fun p => w ∈ ball (zp p) (1 / K))).card : ℝ) * f w := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 25 * f w := mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hsub_box).trans hcard_box) (hf_nn w hw)
    have hS_bad_E0 : (S_bad.card : ℝ) ≤ 5 * 10 ^ 15 * E₀ := by
      set zp : ℤ × ℤ → ℂ := fun p => if hp : p ∈ S_bad then (Finset.mem_filter.1 hp).2.choose else 0
      have hzp : ∀ p ∈ S_bad, zp p ∈ closure unitDisk ∧ (p.1 : ℝ) * d ≤ (zp p).re ∧ (zp p).re ≤ ((p.1 : ℝ) + 1) * d ∧
          (p.2 : ℝ) * d ≤ (zp p).im ∧ (zp p).im ≤ ((p.2 : ℝ) + 1) * d ∧ ‖U.1 (zp p)‖ < 1 / 2 := fun p hp => by
        simp only [zp, dite_eq_left hp]; exact (Finset.mem_filter.1 hp).2.choose_spec
      have hper : ∀ p ∈ S_bad, (1 : ℝ) / (2 * 10 ^ 14) ≤
          ∫ w in unitDisk ∩ ball (zp p) (1 / K), K ^ 2 / 4 * f₀ w ^ 4 * (1 - ρe w ^ 2) ^ 2 := fun p hp => by
        obtain ⟨hzcl, _, _, _, _, hlow⟩ := hzp p hp
        have hco := clearing_out hK_16 hh hhK hmin hzcl hlow
        have hfin_b : IsFiniteMeasure (volume.restrict (unitDisk ∩ ball (zp p) (1 / K))) :=
          ⟨by rw [Measure.restrict_apply_univ]
              exact lt_of_le_of_lt (measure_mono (inter_subset_left.trans subset_closure)) unitDisk_isCompact_closure.measure_lt_top⟩
        have hpt_p : ∀ w ∈ unitDisk ∩ ball (zp p) (1 / K),
            K ^ 2 * (1 - ‖U.1 w‖ ^ 2) ^ 2 / 8 ≤ 4 / K + K ^ 2 / 4 * f₀ w ^ 4 * (1 - ρe w ^ 2) ^ 2 := fun w hw =>
          pot_pointwise_bound hK_pos hhK
            (by rw [hU_eq_cl w (subset_closure hw.1), norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
                    Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring)
            (hf0_bd w (subset_closure hw.1)).2.2
        have hadd_i : IntegrableOn (fun w => 4 / K + K ^ 2 / 4 * f₀ w ^ 4 * (1 - ρe w ^ 2) ^ 2)
            (unitDisk ∩ ball (zp p) (1 / K)) volume :=
          (integrable_const (4 / K)).add (hpot_int.mono_set inter_subset_left)
        have hmono := setIntegral_mono_on (hpotU_int.mono_set inter_subset_left) hadd_i
          (unitDisk_isOpen.measurableSet.inter measurableSet_ball) hpt_p
        rw [integral_add (f := fun _ => 4 / K) (g := fun w => K ^ 2 / 4 * f₀ w ^ 4 * (1 - ρe w ^ 2) ^ 2)
              (integrable_const (4 / K)) (hpot_int.mono_set inter_subset_left),
            setIntegral_const, smul_eq_mul, mul_comm] at hmono
        have hvol_le : volume.real (unitDisk ∩ ball (zp p) (1 / K)) ≤ 4 / K ^ 2 := by
          have h1 := measureReal_mono (inter_subset_right : unitDisk ∩ ball (zp p) (1 / K) ⊆ ball (zp p) (1 / K))
            (lt_of_le_of_lt (measure_mono (μ := volume) ball_subset_closedBall)
              (isCompact_closedBall (zp p) (1 / K)).measure_lt_top).ne
          rw [volume_real_ball (zp p) (by positivity)] at h1
          calc volume.real (unitDisk ∩ ball (zp p) (1 / K))
              ≤ Real.pi * (1 / K) ^ 2 := h1
            _ ≤ 4 * (1 / K) ^ 2 := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg _)
            _ = 4 / K ^ 2 := by ring
        have herr : 4 / K * volume.real (unitDisk ∩ ball (zp p) (1 / K)) ≤ 1 / (2 * 10 ^ 14) :=
          (mul_le_mul_of_nonneg_left hvol_le (by positivity)).trans
            ((show 4 / K * (4 / K ^ 2) = 16 / K ^ 3 by ring).le.trans (sixteen_le_inv_two_e14 hK_16))
        linarith only [hco, hmono, herr]
      have hsum_lo : (S_bad.card : ℝ) / (2 * 10 ^ 14) ≤
          ∑ p ∈ S_bad, ∫ w in unitDisk ∩ ball (zp p) (1 / K), K ^ 2 / 4 * f₀ w ^ 4 * (1 - ρe w ^ 2) ^ 2 := by
        calc (S_bad.card : ℝ) / (2 * 10 ^ 14) = ∑ _p ∈ S_bad, (1 : ℝ) / (2 * 10 ^ 14) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ _ := Finset.sum_le_sum hper
      have hsum_hi := hmult_le (fun w => K ^ 2 / 4 * f₀ w ^ 4 * (1 - ρe w ^ 2) ^ 2)
        (fun w _ => by positivity) hpot_int zp
        (fun p hp => ⟨(hzp p hp).2.1, (hzp p hp).2.2.1, (hzp p hp).2.2.2.1, (hzp p hp).2.2.2.2.1⟩)
      have hpot_le_E0 : ∫ w in unitDisk, K ^ 2 / 4 * f₀ w ^ 4 * (1 - ρe w ^ 2) ^ 2 ≤ E₀ :=
        int_pot_le_E0 hf0_cd hB0_cd hρe_cd hψx_cd hψy_cd hU
      linarith only [hsum_lo, hsum_hi, hpot_le_E0]
    have hS_bad_h : (S_bad.card : ℝ) ≤ 2 * 10 ^ 16 * (h ^ 2 + 1) := by
      set zp : ℤ × ℤ → ℂ := fun p => if hp : p ∈ S_bad then (Finset.mem_filter.1 hp).2.choose else 0
      have hzp : ∀ p ∈ S_bad, zp p ∈ closure unitDisk ∧ (p.1 : ℝ) * d ≤ (zp p).re ∧ (zp p).re ≤ ((p.1 : ℝ) + 1) * d ∧
          (p.2 : ℝ) * d ≤ (zp p).im ∧ (zp p).im ≤ ((p.2 : ℝ) + 1) * d ∧ ‖U.1 (zp p)‖ < 1 / 2 := fun p hp => by
        simp only [zp, dite_eq_left hp]; exact (Finset.mem_filter.1 hp).2.choose_spec
      have hsum_lo : (S_bad.card : ℝ) / 10 ^ 14 ≤
          ∑ p ∈ S_bad, ∫ w in unitDisk ∩ ball (zp p) (1 / K), K ^ 2 * (1 - ‖U.1 w‖ ^ 2) ^ 2 / 8 := by
        calc (S_bad.card : ℝ) / 10 ^ 14 = ∑ _p ∈ S_bad, (1 : ℝ) / 10 ^ 14 := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ _ := Finset.sum_le_sum fun p hp => clearing_out hK_16 hh hhK hmin (hzp p hp).1 (hzp p hp).2.2.2.2.2
      have hsum_hi := hmult_le (fun w => K ^ 2 * (1 - ‖U.1 w‖ ^ 2) ^ 2 / 8)
        (fun w _ => by positivity) hpotU_int zp (fun p hp =>
          ⟨(hzp p hp).2.1, (hzp p hp).2.2.1, (hzp p hp).2.2.2.1, (hzp p hp).2.2.2.2.1⟩)
      have hpot_le_h : ∫ w in unitDisk, K ^ 2 * (1 - ‖U.1 w‖ ^ 2) ^ 2 / 8 ≤ h ^ 2 / 2 := by
        have hglG_c : Continuous (glG K h U) := by
          unfold glG
          exact ((((cont_covX hU).norm.pow 2).add ((cont_covY hU).norm.pow 2)).add
            (((contDiff_magB hU).continuous.sub continuous_const).pow 2)).add
            ((continuous_const.mul ((continuous_const.sub (hU.1.continuous.norm.pow 2)).pow 2)).div_const 4) |>.div_const 2
        have h1 : ∫ w in unitDisk, K ^ 2 * (1 - ‖U.1 w‖ ^ 2) ^ 2 / 8 ≤ glE K h U :=
          setIntegral_mono_on hpotU_int (hint_unitDisk_of_cont hglG_c)
            unitDisk_isOpen.measurableSet fun w _ => by
              unfold glG
              linarith only [sq_nonneg ‖covX U w‖, sq_nonneg ‖covY U w‖, sq_nonneg (magB U w - h)]
        exact h1.trans (minim_energy_le hmin)
      linarith only [hsum_lo, hsum_hi, hpot_le_h, sq_nonneg h]
    -- 3x3 dilation S_big of S_bad
    set shifts : Finset (ℤ × ℤ) := Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1
    set S_big : Finset (ℤ × ℤ) := S_bad.biUnion fun p => shifts.image fun q => (p.1 + q.1, p.2 + q.2)
    have hS_big_card : (S_big.card : ℝ) ≤ 9 * (S_bad.card : ℝ) := by
      have hsh_card : shifts.card = 9 := by unfold shifts; decide
      have h1 : S_big.card ≤ ∑ p ∈ S_bad, (shifts.image fun q => (p.1 + q.1, p.2 + q.2)).card :=
        Finset.card_biUnion_le
      have h2 : ∑ p ∈ S_bad, (shifts.image fun q => (p.1 + q.1, p.2 + q.2)).card ≤ S_bad.card * 9 := by
        calc _ ≤ ∑ _p ∈ S_bad, shifts.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ = S_bad.card * 9 := by rw [Finset.sum_const, smul_eq_mul, hsh_card]
      exact_mod_cast (h1.trans h2).trans_eq (mul_comm _ _)
    have hS_big_bd : ∀ p ∈ S_big, |(p.1 : ℝ) * d| ≤ 2 ∧ |(p.2 : ℝ) * d| ≤ 2 := fun p hp => by
      obtain ⟨b, hb, hp'⟩ := Finset.mem_biUnion.1 hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨_, z, hz, hx1, hx2, hy1, hy2, _⟩ := Finset.mem_filter.1 hb
      have hq1 := Finset.mem_Icc.1 (Finset.mem_product.1 hq).1
      have hq2 := Finset.mem_Icc.1 (Finset.mem_product.1 hq).2
      have hd_sm : d ≤ 1 / 4 := by
        unfold d; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hK_100]
      exact bad_dilated_bd hd_pos hd_sm hz hx1 hx2 hy1 hy2 hq1 hq2
    exact e0_cross_contradiction hh hhK hU hK_pos hK_100 hh_le_K hK14_ge h8 hnorm_le
      hGe_r_cd hGe_lip hf0_cd hA0x_c hA0y_c hρe_cd hψx_cd hψy_cd hf0_bd hA0_bd hB0_grad hU_eq_cl
      hax_c hay_c rfl ha_l2 hφ_fderiv hφ_cd2 hE0_pos hLM S_bad S_big hS_bad_cover
      (fun p hp q hq1l hq1u hq2l hq2u => Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2 ⟨q,
        Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hq1l, hq1u⟩, Finset.mem_Icc.2 ⟨hq2l, hq2u⟩⟩, rfl⟩⟩)
      hS_bad_E0 hS_bad_h hS_big_card hS_big_bd
  -- Step 6: Extract pointwise equalities from E₀ = 0
  set Efn : ℂ → ℝ := fun z =>
    f₀ z ^ 2 * (dx ρe z ^ 2 + dy ρe z ^ 2) +
    f₀ z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) +
    (magB U z - B₀ z) ^ 2 +
    K ^ 2 / 4 * f₀ z ^ 4 * (1 - ρe z ^ 2) ^ 2
  have hEfn_c : Continuous Efn :=
    ((((hf0_cd.continuous.pow 2).mul (((contDiff_dx (n := 1) hρe_cd).continuous.pow 2).add ((contDiff_dy (n := 1) hρe_cd).continuous.pow 2))).add
      (((hf0_cd.continuous.pow 2).mul (hρe_cd.continuous.pow 2)).mul ((hψx_cd.continuous.pow 2).add (hψy_cd.continuous.pow 2)))).add
      (((contDiff_magB hU).continuous.sub hB0_cd.continuous).pow 2)).add
      ((continuous_const.mul (hf0_cd.continuous.pow 4)).mul ((continuous_const.sub (hρe_cd.continuous.pow 2)).pow 2))
  have hpow4_nn : ∀ x : ℝ, 0 ≤ x ^ 4 := fun x => by
    have : x ^ 4 = (x ^ 2) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have hEfn_zero : ∀ z ∈ unitDisk, Efn z = 0 :=
    eq_zero_of_cont_nonneg_int_zero hEfn_c (fun z _ => by
      exact add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
        (sq_nonneg _))
        (mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg K) (by norm_num)) (hpow4_nn _)) (sq_nonneg _))) hE0_eq
  constructor
  · intro z hz
    have h0 := hEfn_zero z hz
    have ht : z.re ^ 2 + z.im ^ 2 ∈ Icc (0 : ℝ) 1 := by
      rw [← norm_sq_eq_re_im]
      have hzn : ‖z‖ < 1 := by rwa [unitDisk, mem_ball_zero_iff] at hz
      exact ⟨sq_nonneg _, by nlinarith only [hzn, norm_nonneg z]⟩
    have hpot0 : K ^ 2 / 4 * f₀ z ^ 4 * (1 - ρe z ^ 2) ^ 2 = 0 :=
      (zero_of_sum4_zero
        (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (sq_nonneg _)
        (mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg K) (by norm_num)) (hpow4_nn _)) (sq_nonneg (1 - ρe z ^ 2)))
        h0).2
    have hfp : 0 < f₀ z := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hf0_bd z (subset_closure hz)).1
    have hρ1 : 1 - ρe z ^ 2 = 0 := by
      rcases mul_eq_zero.1 hpot0 with h1 | h2
      · exfalso
        have hpos : 0 < K ^ 2 / 4 * f₀ z ^ 4 :=
          mul_pos (div_pos (pow_pos hK_pos 2) (by norm_num)) (pow_pos hfp 4)
        exact absurd h1 hpos.ne'
      · exact sq_eq_zero_iff.1 h2
    have hρsq : ρe z ^ 2 = 1 := (sub_eq_zero.1 hρ1).symm
    have hUn : ‖U.1 z‖ ^ 2 = f₀ z ^ 2 * ρe z ^ 2 := by
      rw [hU_eq_cl z (subset_closure hz), norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    rw [hUn, hρsq, mul_one]; exact congrArg (· ^ 2) (hFGC_eq _ ht).1
  · intro z hz
    have h0 := hEfn_zero z hz
    have ht : z.re ^ 2 + z.im ^ 2 ∈ Icc (0 : ℝ) 1 := by
      rw [← norm_sq_eq_re_im]
      have hzn : ‖z‖ < 1 := by rwa [unitDisk, mem_ball_zero_iff] at hz
      exact ⟨sq_nonneg _, by nlinarith only [hzn, norm_nonneg z]⟩
    have hB0 : (magB U z - B₀ z) ^ 2 = 0 :=
      (zero_of_sum4_zero
        (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (sq_nonneg _)
        (mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (hpow4_nn _)) (sq_nonneg _))
        h0).1
    have hBeq : magB U z = B₀ z := sub_eq_zero.1 (sq_eq_zero_iff.1 hB0)
    rw [hBeq]; exact (hFGC_eq _ ht).2.1

end SingleWellRefute
