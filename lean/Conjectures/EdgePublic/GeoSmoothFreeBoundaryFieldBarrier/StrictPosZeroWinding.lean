import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CarlemanUCP
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.GridCohomology
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir1Aux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosBarrier
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosCone
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosZeroAux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosZeroTaylor

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace StrictPos

open EL IntProj GridCohom

/-! ### Part 1: Phase winding of a dominant anti-holomorphic term `D * conj(w)^m` -/

private lemma phase_mul_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hfz : f z ≠ 0) (hgz : g z ≠ 0) :
    phaseX (fun w => f w * g w) z = phaseX f z + phaseX g z ∧
    phaseY (fun w => f w * g w) z = phaseY f z + phaseY g z := by
  have hgen : ∀ (e : ℂ),
      ((f z * g z).re * (fderiv ℝ (fun w => f w * g w) z e).im -
        (f z * g z).im * (fderiv ℝ (fun w => f w * g w) z e).re) /
        ((f z * g z).re ^ 2 + (f z * g z).im ^ 2) =
      ((f z).re * (fderiv ℝ f z e).im - (f z).im * (fderiv ℝ f z e).re) / ((f z).re ^ 2 + (f z).im ^ 2) +
      ((g z).re * (fderiv ℝ g z e).im - (g z).im * (fderiv ℝ g z e).re) / ((g z).re ^ 2 + (g z).im ^ 2) :=
    fun e => by
      have hm := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
      have hfd : fderiv ℝ (fun w => f w * g w) z e = f z * fderiv ℝ g z e + g z * fderiv ℝ f z e := by
        change fderiv ℝ (f * g) z e = _; rw [hm]; simp [smul_eq_mul]
      rw [hfd]
      have hnf : (f z).re ^ 2 + (f z).im ^ 2 ≠ 0 := normSq_ne_zero_of_ne hfz
      have hng : (g z).re ^ 2 + (g z).im ^ 2 ≠ 0 := normSq_ne_zero_of_ne hgz
      have hnm : (f z * g z).re ^ 2 + (f z * g z).im ^ 2 =
          ((f z).re ^ 2 + (f z).im ^ 2) * ((g z).re ^ 2 + (g z).im ^ 2) := by
        simp only [Complex.mul_re, Complex.mul_im]; ring
      rw [hnm]; simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
      field_simp [hnf, hng]; ring
  have hd_re : ∀ {h : ℂ → ℂ}, DifferentiableAt ℝ h z →
      dx (fun w => (h w).re) z = (fderiv ℝ h z 1).re ∧
      dy (fun w => (h w).re) z = (fderiv ℝ h z Complex.I).re := fun {h} hh => by
    have hr := Complex.reCLM.hasFDerivAt.comp z hh.hasFDerivAt
    exact ⟨by rw [show dx (fun w => (h w).re) z = fderiv ℝ (Complex.reCLM ∘ h) z 1 from dx_eq_fderiv hr.differentiableAt, hr.fderiv]; rfl,
           by rw [show dy (fun w => (h w).re) z = fderiv ℝ (Complex.reCLM ∘ h) z Complex.I from dy_eq_fderiv hr.differentiableAt, hr.fderiv]; rfl⟩
  have hd_im : ∀ {h : ℂ → ℂ}, DifferentiableAt ℝ h z →
      dx (fun w => (h w).im) z = (fderiv ℝ h z 1).im ∧
      dy (fun w => (h w).im) z = (fderiv ℝ h z Complex.I).im := fun {h} hh => by
    have hi := Complex.imCLM.hasFDerivAt.comp z hh.hasFDerivAt
    exact ⟨by rw [show dx (fun w => (h w).im) z = fderiv ℝ (Complex.imCLM ∘ h) z 1 from dx_eq_fderiv hi.differentiableAt, hi.fderiv]; rfl,
           by rw [show dy (fun w => (h w).im) z = fderiv ℝ (Complex.imCLM ∘ h) z Complex.I from dy_eq_fderiv hi.differentiableAt, hi.fderiv]; rfl⟩
  have hfg_re_x : dx (fun w => (f w * g w).re) z = (fderiv ℝ (fun w => f w * g w) z 1).re := (hd_re (hf.mul hg)).1
  have hfg_im_x : dx (fun w => (f w * g w).im) z = (fderiv ℝ (fun w => f w * g w) z 1).im := (hd_im (hf.mul hg)).1
  have hfg_re_y : dy (fun w => (f w * g w).re) z = (fderiv ℝ (fun w => f w * g w) z Complex.I).re := (hd_re (hf.mul hg)).2
  have hfg_im_y : dy (fun w => (f w * g w).im) z = (fderiv ℝ (fun w => f w * g w) z Complex.I).im := (hd_im (hf.mul hg)).2
  constructor
  · dsimp [phaseX]
    rw [hfg_re_x, hfg_im_x, (hd_re hf).1, (hd_im hf).1, (hd_re hg).1, (hd_im hg).1]
    exact hgen 1
  · dsimp [phaseY]
    rw [hfg_re_y, hfg_im_y, (hd_re hf).2, (hd_im hf).2, (hd_re hg).2, (hd_im hg).2]
    exact hgen Complex.I

private lemma phase_conj_pow_eq (z₀ : ℂ) (D : ℂ) (hD : D ≠ 0) :
    ∀ (m : ℕ) {z : ℂ}, z ≠ z₀ →
      phaseX (fun w => D * (starRingEnd ℂ (w - z₀)) ^ m) z = -(m : ℝ) * etaX z₀ z ∧
      phaseY (fun w => D * (starRingEnd ℂ (w - z₀)) ^ m) z = -(m : ℝ) * etaY z₀ z := by
  intro m
  induction m with
  | zero =>
    intro z _
    have hx : dx (fun _ : ℂ => D.im) z = 0 := by rw [dx_eq_fderiv (differentiableAt_const _)]; simp
    have hy : dy (fun _ : ℂ => D.im) z = 0 := by rw [dy_eq_fderiv (differentiableAt_const _)]; simp
    have hxr : dx (fun _ : ℂ => D.re) z = 0 := by rw [dx_eq_fderiv (differentiableAt_const _)]; simp
    have hyr : dy (fun _ : ℂ => D.re) z = 0 := by rw [dy_eq_fderiv (differentiableAt_const _)]; simp
    simp [phaseX, phaseY, hx, hy, hxr, hyr]
  | succ m ih =>
    intro z hz
    let g₁ : ℂ → ℂ := fun w => D * (starRingEnd ℂ (w - z₀)) ^ m
    let g₂ : ℂ → ℂ := fun w => starRingEnd ℂ (w - z₀)
    have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
    have hconj_ne : starRingEnd ℂ (z - z₀) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hsub
    have hg1_ne : g₁ z ≠ 0 := mul_ne_zero hD (pow_ne_zero m hconj_ne)
    have hg2_ne : g₂ z ≠ 0 := hconj_ne
    have hconj_d : DifferentiableAt ℝ g₂ z :=
      (Complex.conjCLE.contDiff.comp (contDiff_id.sub contDiff_const)).differentiable smTop_ne_zero z
    have hg1_d : DifferentiableAt ℝ g₁ z :=
      (contDiff_const.mul ((Complex.conjCLE.contDiff.comp (contDiff_id.sub contDiff_const)).pow m)).differentiable smTop_ne_zero z
    have heq : (fun w => D * (starRingEnd ℂ (w - z₀)) ^ (m + 1)) = fun w => g₁ w * g₂ w :=
      funext fun w => by dsimp [g₁, g₂]; rw [pow_succ]; ring
    have hg2_p : phaseX g₂ z = -etaX z₀ z ∧ phaseY g₂ z = -etaY z₀ z := by
      have hre_x : dx (fun w => (g₂ w).re) z = 1 := by
        have hd : HasFDerivAt (fun w : ℂ => w.re - z₀.re) Complex.reCLM z := (Complex.reCLM.hasFDerivAt (x := z)).sub_const _
        have : (fun w => (g₂ w).re) = fun w => w.re - z₀.re := funext fun w => by simp [g₂]
        rw [this, dx_eq_fderiv hd.differentiableAt, hd.fderiv]; rfl
      have him_x : dx (fun w => (g₂ w).im) z = 0 := by
        have hd : HasFDerivAt (fun w : ℂ => -(w.im - z₀.im)) (-Complex.imCLM) z := ((Complex.imCLM.hasFDerivAt (x := z)).sub_const _).neg
        have : (fun w => (g₂ w).im) = fun w => -(w.im - z₀.im) := funext fun w => by simp [g₂]; ring
        rw [this, dx_eq_fderiv hd.differentiableAt, hd.fderiv]; simp
      have hre_y : dy (fun w => (g₂ w).re) z = 0 := by
        have hd : HasFDerivAt (fun w : ℂ => w.re - z₀.re) Complex.reCLM z := (Complex.reCLM.hasFDerivAt (x := z)).sub_const _
        have : (fun w => (g₂ w).re) = fun w => w.re - z₀.re := funext fun w => by simp [g₂]
        rw [this, dy_eq_fderiv hd.differentiableAt, hd.fderiv]; simp
      have him_y : dy (fun w => (g₂ w).im) z = -1 := by
        have hd : HasFDerivAt (fun w : ℂ => -(w.im - z₀.im)) (-Complex.imCLM) z := ((Complex.imCLM.hasFDerivAt (x := z)).sub_const _).neg
        have : (fun w => (g₂ w).im) = fun w => -(w.im - z₀.im) := funext fun w => by simp [g₂]; ring
        rw [this, dy_eq_fderiv hd.differentiableAt, hd.fderiv]; simp
      constructor
      · dsimp [phaseX, etaX]; rw [hre_x, him_x]; simp [g₂, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      · dsimp [phaseY, etaY]; rw [hre_y, him_y]; simp [g₂, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have ⟨hx, hy⟩ := phase_mul_add hg1_d hconj_d hg1_ne hg2_ne
    have ⟨ihx, ihy⟩ := ih hz
    rw [heq]; exact ⟨by rw [hx, ihx, hg2_p.1]; push_cast; ring, by rw [hy, ihy, hg2_p.2]; push_cast; ring⟩

lemma phase_winding_of_dominant {z₀ : ℂ} {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P)
    {m : ℕ} {C D : ℂ} (hCD : ‖C‖ < ‖D‖)
    {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (hrem : ∀ w : ℂ, ‖w‖ ≤ R → ‖P (z₀ + w) - (C * w ^ m + D * (starRingEnd ℂ w) ^ m)‖ ≤ K * ‖w‖ ^ (m + 1)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      (∀ z ∈ Metric.closedBall z₀ r, z ≠ z₀ → P z ≠ 0) ∧
      (∀ ζ : ℂ → ℝ, ContDiff ℝ smTop ζ →
        (∀ z : ℂ, ‖z - z₀‖ ≤ r / 2 → ζ z = 1) →
        (∀ z : ℂ, 3 * r / 4 ≤ ‖z - z₀‖ → ζ z = 0) →
        ∫ z, (-(phaseY P z) * dx ζ z + phaseX P z * dy ζ z) = 2 * Real.pi * (-(m : ℝ))) := by
  let gap : ℝ := ‖D‖ - ‖C‖
  have hgap : 0 < gap := sub_pos.mpr hCD
  let r : ℝ := min R (gap / (2 * (K + 1)))
  have hr_pos : 0 < r := lt_min hR (by positivity)
  have hr_le_R : r ≤ R := min_le_left _ _
  have hKr : K * r ≤ gap / 2 := by
    have h1 : r ≤ gap / (2 * (K + 1)) := min_le_right _ _
    calc K * r ≤ (K + 1) * r := mul_le_mul_of_nonneg_right (by linarith only []) hr_pos.le
      _ ≤ (K + 1) * (gap / (2 * (K + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = gap / 2 := by field_simp [(by positivity : K + 1 ≠ 0)]
  have hH_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, z ∈ Metric.closedBall z₀ r → z ≠ z₀ →
      ((1 - t : ℝ) : ℂ) * (D * (starRingEnd ℂ (z - z₀)) ^ m) + (t : ℂ) * P z ≠ 0 := by
    intro t ht z hzr hz0
    let w : ℂ := z - z₀
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz0)
    have hwr : ‖w‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hzr
    have hmain : ‖D * (starRingEnd ℂ w) ^ m‖ = ‖D‖ * ‖w‖ ^ m := by
      rw [norm_mul, norm_pow, Complex.norm_conj]
    have herr : ‖((t : ℂ) * (C * w ^ m + (P (z₀ + w) - (C * w ^ m + D * (starRingEnd ℂ w) ^ m))))‖ ≤
        (‖C‖ + K * r) * ‖w‖ ^ m := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have ht1 := mul_le_of_le_one_left (norm_nonneg (C * w ^ m + (P (z₀ + w) - (C * w ^ m + D * (starRingEnd ℂ w) ^ m)))) ht.2
      have htri := norm_add_le (C * w ^ m) (P (z₀ + w) - (C * w ^ m + D * (starRingEnd ℂ w) ^ m))
      have hrm := hrem w (hwr.trans hr_le_R)
      have hpow : ‖w‖ ^ (m + 1) ≤ r * ‖w‖ ^ m := by
        rw [pow_succ']; exact mul_le_mul_of_nonneg_right hwr (pow_nonneg hwn.le m)
      calc _ ≤ ‖C * w ^ m‖ + ‖P (z₀ + w) - (C * w ^ m + D * (starRingEnd ℂ w) ^ m)‖ := ht1.trans htri
        _ ≤ ‖C‖ * ‖w‖ ^ m + K * ‖w‖ ^ (m + 1) := by rw [norm_mul, norm_pow]; linarith only [hrm]
        _ ≤ ‖C‖ * ‖w‖ ^ m + K * (r * ‖w‖ ^ m) := by linarith only [mul_le_mul_of_nonneg_left hpow hK]
        _ = (‖C‖ + K * r) * ‖w‖ ^ m := by ring
    have heq : ((1 - t : ℝ) : ℂ) * (D * (starRingEnd ℂ w) ^ m) + (t : ℂ) * P z =
        D * (starRingEnd ℂ w) ^ m + (t : ℂ) * (C * w ^ m + (P (z₀ + w) - (C * w ^ m + D * (starRingEnd ℂ w) ^ m))) := by
      rw [show z₀ + w = z by dsimp [w]; ring]; push_cast; ring
    have hlow : (gap / 2) * ‖w‖ ^ m ≤ ‖D * (starRingEnd ℂ w) ^ m +
        (t : ℂ) * (C * w ^ m + (P (z₀ + w) - (C * w ^ m + D * (starRingEnd ℂ w) ^ m)))‖ := by
      have htri := norm_sub_le (D * (starRingEnd ℂ w) ^ m +
          (t : ℂ) * (C * w ^ m + (P (z₀ + w) - (C * w ^ m + D * (starRingEnd ℂ w) ^ m))))
        ((t : ℂ) * (C * w ^ m + (P (z₀ + w) - (C * w ^ m + D * (starRingEnd ℂ w) ^ m))))
      simp only [add_sub_cancel_right] at htri
      have : (gap / 2) * ‖w‖ ^ m ≤ (‖D‖ - ‖C‖ - K * r) * ‖w‖ ^ m :=
        mul_le_mul_of_nonneg_right (by dsimp [gap]; linarith only [hKr]) (pow_nonneg hwn.le m)
      linarith only [htri, hmain, herr, this]
    rw [heq]; exact norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (half_pos hgap) (pow_pos hwn m)) hlow)
  have hD_ne : D ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg C) hCD)
  refine ⟨r, hr_pos, hr_le_R, fun z hzr hz0 => by
    have := hH_ne 1 ⟨zero_le_one, le_rfl⟩ z hzr hz0; simpa using this, fun ζ hζ hζ_in hζ_out => ?_⟩
  let H : ℝ → ℂ → ℂ := fun t z => ((1 - t : ℝ) : ℂ) * (D * (starRingEnd ℂ (z - z₀)) ^ m) + (t : ℂ) * P z
  have hH_cd : ContDiff ℝ smTop (Function.uncurry H) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)).mul
      (contDiff_const.mul ((Complex.conjCLE.contDiff.comp (contDiff_snd.sub contDiff_const)).pow m))).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (hP.comp contDiff_snd))
  have hhom := phase_homotopy_inv hr_pos hH_cd
    (fun t ht z hlo hhi => hH_ne t ht z (by rwa [Metric.mem_closedBall, dist_eq_norm])
      (fun he => by rw [he, sub_self, norm_zero] at hlo; linarith only [hlo, hr_pos]))
    hζ
    (fun z hz => by
      have hcl : z ∈ closure (Metric.ball z₀ (r / 2)) := by
        rw [closure_ball z₀ (half_pos hr_pos).ne', Metric.mem_closedBall, dist_eq_norm]; exact hz
      have hdx_eq : ∀ w ∈ Metric.ball z₀ (r / 2), dx ζ w = 0 := fun w hw => by
        have hev : ζ =ᶠ[nhds w] fun _ => 1 :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun u hu =>
            hζ_in u (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hu).le)
        rw [dx_eq_fderiv (hζ.differentiable smTop_ne_zero w), hev.fderiv_eq]; simp
      have hdy_eq : ∀ w ∈ Metric.ball z₀ (r / 2), dy ζ w = 0 := fun w hw => by
        have hev : ζ =ᶠ[nhds w] fun _ => 1 :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun u hu =>
            hζ_in u (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hu).le)
        rw [dy_eq_fderiv (hζ.differentiable smTop_ne_zero w), hev.fderiv_eq]; simp
      exact ⟨(isClosed_eq (contDiff_dx hζ).continuous continuous_const).closure_subset_iff.mpr hdx_eq hcl,
             (isClosed_eq (contDiff_dy hζ).continuous continuous_const).closure_subset_iff.mpr hdy_eq hcl⟩)
    hζ_out
  have hH1 : H 1 = P := funext fun z => by simp [H]
  have hH0 : H 0 = fun z => D * (starRingEnd ℂ (z - z₀)) ^ m := funext fun z => by simp [H]
  rw [hH1, hH0] at hhom
  rw [hhom]
  have hcongr : (fun z => -(phaseY (fun w => D * (starRingEnd ℂ (w - z₀)) ^ m) z) * dx ζ z +
        phaseX (fun w => D * (starRingEnd ℂ (w - z₀)) ^ m) z * dy ζ z) =
      fun z => (-(m : ℝ)) * (-(etaY z₀ z) * dx ζ z + etaX z₀ z * dy ζ z) := funext fun z => by
    by_cases hz : z = z₀
    · have h0 : dx ζ z = 0 ∧ dy ζ z = 0 := by
        have hev : ζ =ᶠ[nhds z] fun _ => 1 :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds z (half_pos hr_pos)) fun w hw =>
            hζ_in w (by rw [← dist_eq_norm, ← hz]; exact (Metric.mem_ball.mp hw).le)
        exact ⟨by rw [dx_eq_fderiv (hζ.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp,
               by rw [dy_eq_fderiv (hζ.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp⟩
      simp [h0.1, h0.2]
    · obtain ⟨hx, hy⟩ := phase_conj_pow_eq z₀ D hD_ne m hz
      rw [hx, hy]; ring
  rw [hcongr, integral_const_mul, eta_cutoff_integral z₀ hr_pos hζ hζ_in hζ_out, mul_comm]

/-! ### Part 2: Exact radial flux identity linking `B` and winding number -/

lemma boundary_flux_eq_winding {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {h : ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hH : ∀ z ∈ closure Ω, H z = h)
    (hU : okS U) (hel : LocalEL Ω k a s q H U)
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall z₀ r ⊆ Ω)
    (hne : ∀ z ∈ Metric.closedBall z₀ r, z ≠ z₀ → U.1 z ≠ 0)
    {d_star : ℤ}
    (hwind : ∀ ζ : ℂ → ℝ, ContDiff ℝ smTop ζ →
      (∀ z : ℂ, ‖z - z₀‖ ≤ r / 2 → ζ z = 1) →
      (∀ z : ℂ, 3 * r / 4 ≤ ‖z - z₀‖ → ζ z = 0) →
      ∫ z, (-(phaseY U.1 z) * dx ζ z + phaseX U.1 z * dy ζ z) = 2 * Real.pi * (d_star : ℝ))
    {ζ : ℂ → ℝ} (hζ : ContDiff ℝ smTop ζ)
    (hζ_in : ∀ z : ℂ, ‖z - z₀‖ ≤ r / 2 → ζ z = 1)
    (hζ_out : ∀ z : ℂ, 3 * r / 4 ≤ ‖z - z₀‖ → ζ z = 0) :
    ∫ z in Ω, (B U z * ζ z + (dx (fun w => a w * B U w) z * dx ζ z +
        dy (fun w => a w * B U w) z * dy ζ z) / (k z * ‖U.1 z‖ ^ 2)) =
      2 * Real.pi * (d_star : ℝ) := by
  let b : ℂ → ℝ := fun w => a w * B U w
  let S_bad : Set ℂ := Metric.sphere z₀ (r / 2) ∪ Metric.sphere z₀ (3 * r / 4)
  have hbad_null : volume S_bad = 0 :=
    measure_union_null (Measure.addHaar_sphere volume z₀ (r / 2)) (Measure.addHaar_sphere volume z₀ (3 * r / 4))
  have hae_pt : ∀ᵐ z ∂(volume.restrict Ω),
      B U z * ζ z + (dx b z * dx ζ z + dy b z * dy ζ z) / (k z * ‖U.1 z‖ ^ 2) =
      (dx (fun w => U.2.2 w * ζ w) z - dy (fun w => U.2.1 w * ζ w) z) +
      (-(phaseY U.1 z) * dx ζ z + phaseX U.1 z * dy ζ z) := by
    have hnot_bad : ∀ᵐ z ∂(volume.restrict Ω), z ∉ S_bad :=
      Measure.restrict_le_self.absolutelyContinuous.ae_le (compl_mem_ae_iff.mpr hbad_null)
    filter_upwards [ae_restrict_mem hΩ.1.measurableSet, hnot_bad] with z hz hznb
    have hprod_x : dx (fun w => U.2.2 w * ζ w) z = dx U.2.2 z * ζ z + U.2.2 z * dx ζ z := by
      have hfd := (hU.2.2.differentiable smTop_ne_zero z).hasFDerivAt.mul (hζ.differentiable smTop_ne_zero z).hasFDerivAt
      rw [show dx (fun w => U.2.2 w * ζ w) z = fderiv ℝ (U.2.2 * ζ) z 1 from dx_eq_fderiv hfd.differentiableAt,
          hfd.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          ← dx_eq_fderiv (hU.2.2.differentiable smTop_ne_zero z), ← dx_eq_fderiv (hζ.differentiable smTop_ne_zero z)]; ring
    have hprod_y : dy (fun w => U.2.1 w * ζ w) z = dy U.2.1 z * ζ z + U.2.1 z * dy ζ z := by
      have hfd := (hU.2.1.differentiable smTop_ne_zero z).hasFDerivAt.mul (hζ.differentiable smTop_ne_zero z).hasFDerivAt
      rw [show dy (fun w => U.2.1 w * ζ w) z = fderiv ℝ (U.2.1 * ζ) z Complex.I from dy_eq_fderiv hfd.differentiableAt,
          hfd.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          ← dy_eq_fderiv (hU.2.1.differentiable smTop_ne_zero z), ← dy_eq_fderiv (hζ.differentiable smTop_ne_zero z)]; ring
    by_cases hann : r / 2 < ‖z - z₀‖ ∧ ‖z - z₀‖ < 3 * r / 4
    · have hPz : U.1 z ≠ 0 := hne z (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith only [hann.2, hr]))
        (fun he => by rw [he, sub_self, norm_zero] at hann; linarith only [hann.1, hr])
      have hk_ne : k z ≠ 0 := (hc.2.2.2.2.2 z (subset_closure hz)).1.ne'
      have hns : (U.1 z).re ^ 2 + (U.1 z).im ^ 2 = ‖U.1 z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      have hP2_ne : ‖U.1 z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hPz)
      have hev : (fun w => Yfield a H U w) =ᶠ[nhds z] fun w => b w - h :=
        Filter.eventually_of_mem (hΩ.1.mem_nhds hz) fun w hw => by dsimp [Yfield, b]; rw [hH w (subset_closure hw)]
      have hdb_x : dx b z = -k z * (starRingEnd ℂ (U.1 z) * covY U z).im := by
        have h1 := hel.hdxY z hz
        rw [show dx (Yfield a H U) z = dx b z by
          rw [dx_eq_fderiv ((contDiff_Yfield hc hU).differentiable smTop_ne_zero z), hev.fderiv_eq,
              fderiv_sub_const, ← dx_eq_fderiv ((hc.2.1.mul (contDiff_B hU)).differentiable smTop_ne_zero z)]] at h1
        exact h1
      have hdb_y : dy b z = k z * (starRingEnd ℂ (U.1 z) * covX U z).im := by
        have h1 := hel.hdyY z hz
        rw [show dy (Yfield a H U) z = dy b z by
          rw [dy_eq_fderiv ((contDiff_Yfield hc hU).differentiable smTop_ne_zero z), hev.fderiv_eq,
              fderiv_sub_const, ← dy_eq_fderiv ((hc.2.1.mul (contDiff_B hU)).differentiable smTop_ne_zero z)]] at h1
        exact h1
      have himX : (starRingEnd ℂ (U.1 z) * covX U z).im = ‖U.1 z‖ ^ 2 * (phaseX U.1 z - U.2.1 z) := by
        have hdr : deriv (fun t : ℝ => U.1 (z + (t : ℂ))) 0 =
            ⟨dx (fun w => (U.1 w).re) z, dx (fun w => (U.1 w).im) z⟩ := by
          rw [deriv_x_eq_fderiv (hU.1.differentiable smTop_ne_zero z)]
          apply Complex.ext
          · rw [dx_eq_fderiv ((contDiff_re hU.1).differentiable smTop_ne_zero z)]
            exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) (Complex.reCLM.hasFDerivAt.comp z (hU.1.differentiable smTop_ne_zero z).hasFDerivAt).fderiv).symm
          · rw [dx_eq_fderiv ((contDiff_im hU.1).differentiable smTop_ne_zero z)]
            exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) (Complex.imCLM.hasFDerivAt.comp z (hU.1.differentiable smTop_ne_zero z).hasFDerivAt).fderiv).symm
        dsimp [covX, phaseX]; rw [hdr, hns]
        simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
          Complex.sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        field_simp [hP2_ne]; rw [← hns]; ring
      have himY : (starRingEnd ℂ (U.1 z) * covY U z).im = ‖U.1 z‖ ^ 2 * (phaseY U.1 z - U.2.2 z) := by
        have hdr : deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) 0 =
            ⟨dy (fun w => (U.1 w).re) z, dy (fun w => (U.1 w).im) z⟩ := by
          rw [deriv_y_eq_fderiv (hU.1.differentiable smTop_ne_zero z)]
          apply Complex.ext
          · rw [dy_eq_fderiv ((contDiff_re hU.1).differentiable smTop_ne_zero z)]
            exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) (Complex.reCLM.hasFDerivAt.comp z (hU.1.differentiable smTop_ne_zero z).hasFDerivAt).fderiv).symm
          · rw [dy_eq_fderiv ((contDiff_im hU.1).differentiable smTop_ne_zero z)]
            exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) (Complex.imCLM.hasFDerivAt.comp z (hU.1.differentiable smTop_ne_zero z).hasFDerivAt).fderiv).symm
        dsimp [covY, phaseY]; rw [hdr, hns]
        simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
          Complex.sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        field_simp [hP2_ne]; rw [← hns]; ring
      rw [hprod_x, hprod_y, hdb_x, hdb_y, himX, himY]; dsimp [B]
      field_simp [hk_ne, hP2_ne]; ring
    · have hdz : dx ζ z = 0 ∧ dy ζ z = 0 := by
        by_cases h1 : ‖z - z₀‖ ≤ r / 2
        · have hne1 : ‖z - z₀‖ ≠ r / 2 := fun he => hznb (Or.inl (by rwa [Metric.mem_sphere, dist_eq_norm]))
          have hlt : ‖z - z₀‖ < r / 2 := lt_of_le_of_ne h1 hne1
          have hev : ζ =ᶠ[nhds z] fun _ => 1 :=
            Filter.eventually_of_mem ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hlt)
              fun w hw => hζ_in w hw.le
          exact ⟨by rw [dx_eq_fderiv (hζ.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp,
                 by rw [dy_eq_fderiv (hζ.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp⟩
        · have h2 : 3 * r / 4 ≤ ‖z - z₀‖ := by by_contra hlt; exact hann ⟨lt_of_not_ge h1, lt_of_not_ge hlt⟩
          have hne2 : ‖z - z₀‖ ≠ 3 * r / 4 := fun he => hznb (Or.inr (by rwa [Metric.mem_sphere, dist_eq_norm]))
          have hgt : 3 * r / 4 < ‖z - z₀‖ := lt_of_le_of_ne h2 (Ne.symm hne2)
          have hev : ζ =ᶠ[nhds z] fun _ => 0 :=
            Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hgt)
              fun w hw => hζ_out w hw.le
          exact ⟨by rw [dx_eq_fderiv (hζ.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp,
                 by rw [dy_eq_fderiv (hζ.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp⟩
      rw [hprod_x, hprod_y, hdz.1, hdz.2]; dsimp [B]; ring
  -- Integrate `hpt` over `Ω`
  have hfr_x : ∀ z ∈ frontier Ω, U.2.2 z * ζ z = 0 := fun z hz => by
    have hgt : 3 * r / 4 ≤ ‖z - z₀‖ := by
      by_contra hlt; push Not at hlt
      exact hz.2 (by rw [hΩ.1.interior_eq]; exact hsub (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith only [hlt, hr])))
    rw [hζ_out z hgt, mul_zero]
  have hfr_y : ∀ z ∈ frontier Ω, U.2.1 z * ζ z = 0 := fun z hz => by
    have hgt : 3 * r / 4 ≤ ‖z - z₀‖ := by
      by_contra hlt; push Not at hlt
      exact hz.2 (by rw [hΩ.1.interior_eq]; exact hsub (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith only [hlt, hr])))
    rw [hζ_out z hgt, mul_zero]
  have hi_dx : IntegrableOn (dx (fun w => U.2.2 w * ζ w)) Ω volume :=
    intOn_of_contOn_compact hΩ.2.2.1 (contDiff_dx (hU.2.2.mul hζ)).continuous.continuousOn
  have hi_dy : IntegrableOn (dy (fun w => U.2.1 w * ζ w)) Ω volume :=
    intOn_of_contOn_compact hΩ.2.2.1 (contDiff_dy (hU.2.1.mul hζ)).continuous.continuousOn
  have hi_w : IntegrableOn (fun z => -(phaseY U.1 z) * dx ζ z + phaseX U.1 z * dy ζ z) Ω volume := by
    let ann : Set ℂ := {z : ℂ | r / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * r / 4}
    have hann_c : IsCompact ann := (isCompact_closedBall z₀ (3 * r / 4)).of_isClosed_subset
      ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
       (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
      (fun z hz => by rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.2)
    have hcd : ContinuousOn (fun z => -(phaseY U.1 z) * dx ζ z + phaseX U.1 z * dy ζ z) ann := fun z hz =>
      ((((phaseY_contDiffAt hU.1 (hne z (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith only [hz.2, hr]))
        (fun he => by have h0 := hz.1; rw [he, sub_self, norm_zero] at h0; linarith only [h0, hr]))).continuousAt.neg.mul
        (contDiff_dx hζ).continuous.continuousAt).add
       ((phaseX_contDiffAt hU.1 (hne z (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith only [hz.2, hr]))
        (fun he => by have h0 := hz.1; rw [he, sub_self, norm_zero] at h0; linarith only [h0, hr]))).continuousAt.mul
        (contDiff_dy hζ).continuous.continuousAt))).continuousWithinAt
    obtain ⟨M, hM⟩ := hann_c.exists_bound_of_continuousOn hcd
    have hm_ann : MeasurableSet ann := hann_c.isClosed.measurableSet
    have hnot_bad : ∀ᵐ z ∂(volume.restrict Ω), z ∉ S_bad :=
      Measure.restrict_le_self.absolutelyContinuous.ae_le (compl_mem_ae_iff.mpr hbad_null)
    have hzero_out : ∀ᵐ z ∂(volume.restrict Ω), z ∉ ann → -(phaseY U.1 z) * dx ζ z + phaseX U.1 z * dy ζ z = 0 :=
      hnot_bad.mono fun z hznb hza => by
        have hdz : dx ζ z = 0 ∧ dy ζ z = 0 := by
          by_cases h1 : ‖z - z₀‖ < r / 2
          · have hev : ζ =ᶠ[nhds z] fun _ => 1 :=
              Filter.eventually_of_mem ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds h1)
                fun w hw => hζ_in w hw.le
            exact ⟨by rw [dx_eq_fderiv (hζ.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp,
                   by rw [dy_eq_fderiv (hζ.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp⟩
          · have hgt : 3 * r / 4 < ‖z - z₀‖ := by
              by_contra hle; exact hza ⟨le_of_not_gt h1, le_of_not_gt hle⟩
            have hev : ζ =ᶠ[nhds z] fun _ => 0 :=
              Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hgt)
                fun w hw => hζ_out w hw.le
            exact ⟨by rw [dx_eq_fderiv (hζ.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp,
                   by rw [dy_eq_fderiv (hζ.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp⟩
        simp [hdz.1, hdz.2]
    have hbd : ∀ᵐ z ∂(volume.restrict Ω), ‖-(phaseY U.1 z) * dx ζ z + phaseX U.1 z * dy ζ z‖ ≤ max M 0 :=
      hzero_out.mono fun z hz => by
        by_cases hza : z ∈ ann
        · exact (hM z hza).trans (le_max_left _ _)
        · rw [hz hza, norm_zero]; exact le_max_right _ _
    have h_ind_aesm : AEStronglyMeasurable (ann.indicator fun z => -(phaseY U.1 z) * dx ζ z + phaseX U.1 z * dy ζ z) volume :=
      (aestronglyMeasurable_indicator_iff hm_ann).mpr (hcd.aestronglyMeasurable hm_ann)
    have haesm : AEStronglyMeasurable (fun z => -(phaseY U.1 z) * dx ζ z + phaseX U.1 z * dy ζ z) (volume.restrict Ω) :=
      (h_ind_aesm.mono_measure Measure.restrict_le_self).congr
        (hzero_out.mono fun z hz => by
          by_cases hza : z ∈ ann
          · rw [Set.indicator_of_mem hza]
          · rw [Set.indicator_of_notMem hza]; exact (hz hza).symm)
    exact (integrableOn_const (C := max M 0) (lt_of_le_of_lt (measure_mono subset_closure) hΩ.2.2.1.measure_lt_top).ne).mono' haesm hbd
  have hsum_add := MeasureTheory.integral_add (hi_dx.sub hi_dy) hi_w
  have hsum_sub := MeasureTheory.integral_sub hi_dx hi_dy
  dsimp only [Pi.add_apply, Pi.sub_apply] at hsum_add hsum_sub
  rw [integral_congr_ae hae_pt, hsum_add, hsum_sub,
      integral_dx_eq_zero hΩ (hU.2.2.mul hζ) hfr_x,
      integral_dy_eq_zero hΩ (hU.2.1.mul hζ) hfr_y, sub_self, zero_add]
  have heq_u : ∫ z in Ω, (-(phaseY U.1 z) * dx ζ z + phaseX U.1 z * dy ζ z) =
      ∫ z, (-(phaseY U.1 z) * dx ζ z + phaseX U.1 z * dy ζ z) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      have hgt : 3 * r / 4 < ‖z - z₀‖ := by
        by_contra hle; push Not at hle
        exact hz (hsub (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith only [hle, hr])))
      have hev : ζ =ᶠ[nhds z] fun _ => 0 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hgt)
          fun w hw => hζ_out w hw.le
      simp [dx_eq_fderiv (hζ.differentiable smTop_ne_zero z), dy_eq_fderiv (hζ.differentiable smTop_ne_zero z), hev.fderiv_eq]
  rw [heq_u, hwind ζ hζ hζ_in hζ_out]

end StrictPos
end GeoFreeBdy
