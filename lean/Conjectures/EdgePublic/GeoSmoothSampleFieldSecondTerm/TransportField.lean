import Mathlib
import Conjectures.EdgePublic.GeoMovingDiscOscillation.MP2DivCurl
import Conjectures.EdgePublic.GeoSmoothSampleFieldSecondTerm.TransportBogovskii

open MeasureTheory Filter Topology

namespace GeoSampleMI1

open GeoFreeBdy GeoFreeBdy.IntReg GeoMovingDisc

/-- Radial stream function `ψ(x) = ∫_0^1 ((x.im - z.im) W01(z + s(x - z)) - (x.re - z.re) W02(z + s(x - z))) ds`. -/
noncomputable def psiStream (z : ℂ) (d : ℝ) (z_far : ℂ) (r_far h m : ℝ) (x : ℂ) : ℝ :=
  ∫ s in Set.Icc (0 : ℝ) 1,
    ((x.im - z.im) * w01 z d z_far r_far h m (z + (s : ℂ) * (x - z)) -
     (x.re - z.re) * w02 z d z_far r_far h m (z + (s : ℂ) * (x - z)))

/-- Smooth radial cutoff equal to `1` on `closedBall z (d / 4)` and `0` outside `ball z (d / 2)`. -/
noncomputable def chiD (z : ℂ) (d : ℝ) (x : ℂ) : ℝ :=
  radCut (1 / 4) (1 / 2) ((x - z) / (d : ℂ))

/-- Final zeroed transport vector field `W = W₀ - ∇^⊥ (chiD * psiStream)`. -/
noncomputable def wTrans1 (z : ℂ) (d : ℝ) (z_far : ℂ) (r_far h m : ℝ) (x : ℂ) : ℝ :=
  w01 z d z_far r_far h m x - dy (fun u => chiD z d u * psiStream z d z_far r_far h m u) x

noncomputable def wTrans2 (z : ℂ) (d : ℝ) (z_far : ℂ) (r_far h m : ℝ) (x : ℂ) : ℝ :=
  w02 z d z_far r_far h m x + dx (fun u => chiD z d u * psiStream z d z_far r_far h m u) x

/-- Target Jacobian `J(x) = 1 + (2 π m / h) (xiDens z_far r_far x - pDens z d x)`. -/
noncomputable def jTarget (z : ℂ) (d : ℝ) (z_far : ℂ) (r_far h m : ℝ) (x : ℂ) : ℝ :=
  1 + (2 * Real.pi * m / h) * (xiDens z_far r_far x - pDens z d x)

lemma contDiff_psiStream {z z_far : ℂ} {d r_far h m : ℝ} (hd : 0 < d) (hr : 0 < r_far) (hdr : d ≤ r_far / 8) :
    ContDiff ℝ smTop (psiStream z d z_far r_far h m) := by
  have hcd := contDiff_w0 (z := z) (z_far := z_far) (h := h) (m := m) hd hr hdr
  have hlin : ContDiff ℝ smTop (fun q : ℂ × ℝ => z + (q.2 : ℂ) * (q.1 - z)) :=
    contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul (contDiff_fst.sub contDiff_const))
  have hker : ContDiffOn ℝ smTop
      (fun q : ℂ × ℝ => (q.1.im - z.im) * w01 z d z_far r_far h m (z + (q.2 : ℂ) * (q.1 - z)) -
        (q.1.re - z.re) * w02 z d z_far r_far h m (z + (q.2 : ℂ) * (q.1 - z))) (Set.univ ×ˢ Set.univ) :=
    ((((Complex.imCLM.contDiff.comp contDiff_fst).sub contDiff_const).mul (hcd.2.2.2.2.1.comp hlin)).sub
     (((Complex.reCLM.contDiff.comp contDiff_fst).sub contDiff_const).mul (hcd.2.2.2.2.2.comp hlin))).contDiffOn
  exact (param_setIntegral_smooth isCompact_Icc measurableSet_Icc measure_Icc_lt_top.ne isOpen_univ (Set.subset_univ _) hker).1

/-- On `ball z (d / 2)` (where `div W₀ = 0`), `∇^⊥ psiStream = W₀`. -/
lemma grad_perp_psiStream_eq_w0 {z z_far : ℂ} {d r_far h m : ℝ} (hd : 0 < d) (hr : 0 < r_far)
    (hdr : d ≤ r_far / 8) (hzf_lo : 4 * r_far ≤ ‖z_far - z‖)
    {x : ℂ} (hx : ‖x - z‖ < d / 2) :
    dy (psiStream z d z_far r_far h m) x = w01 z d z_far r_far h m x ∧
    dx (psiStream z d z_far r_far h m) x = -w02 z d z_far r_far h m x := by
  have hcd := contDiff_w0 (z := z) (z_far := z_far) (h := h) (m := m) hd hr hdr
  have hlin : ContDiff ℝ smTop (fun q : ℂ × ℝ => z + (q.2 : ℂ) * (q.1 - z)) :=
    contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul (contDiff_fst.sub contDiff_const))
  let F : ℂ → ℝ → ℝ := fun u s =>
    (u.im - z.im) * w01 z d z_far r_far h m (z + (s : ℂ) * (u - z)) -
    (u.re - z.re) * w02 z d z_far r_far h m (z + (s : ℂ) * (u - z))
  have hker : ContDiffOn ℝ smTop (fun q : ℂ × ℝ => F q.1 q.2) (Set.univ ×ˢ Set.univ) :=
    ((((Complex.imCLM.contDiff.comp contDiff_fst).sub contDiff_const).mul (hcd.2.2.2.2.1.comp hlin)).sub
     (((Complex.reCLM.contDiff.comp contDiff_fst).sub contDiff_const).mul (hcd.2.2.2.2.2.comp hlin))).contDiffOn
  have hpar := param_setIntegral_smooth (K := Set.Icc (0 : ℝ) 1) isCompact_Icc measurableSet_Icc measure_Icc_lt_top.ne isOpen_univ (Set.subset_univ _) hker
  -- Divergence of `W0` vanishes on `ball z (d / 2)`!
  have hdiv0 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      dx (w01 z d z_far r_far h m) (z + (s : ℂ) * (x - z)) +
      dy (w02 z d z_far r_far h m) (z + (s : ℂ) * (x - z)) = 0 := fun s hs => by
    rw [div_w0_eq hd hr hdr]
    have hnorm : ‖(z + (s : ℂ) * (x - z)) - z‖ < d / 2 := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hx
    have hp0 : pDens z d (z + (s : ℂ) * (x - z)) = 0 := pDens_zero_of_le hd hnorm.le
    have hxi0 : xiDens z_far r_far (z + (s : ℂ) * (x - z)) = 0 := by
      apply xiDens_zero_of_ge hr
      have ht : ‖z_far - z‖ ≤ ‖(z + (s : ℂ) * (x - z)) - z_far‖ + ‖(z + (s : ℂ) * (x - z)) - z‖ := by
        calc ‖z_far - z‖ = ‖((z + (s : ℂ) * (x - z)) - z) - ((z + (s : ℂ) * (x - z)) - z_far)‖ := by congr 1; ring
          _ ≤ ‖(z + (s : ℂ) * (x - z)) - z‖ + ‖(z + (s : ℂ) * (x - z)) - z_far‖ := norm_sub_le _ _
          _ = _ := add_comm _ _
      linarith only [ht, hzf_lo, hnorm, hdr, hr]
    rw [hp0, hxi0]; ring
  have hscale_comp : ∀ (f : ℂ → ℝ) (hf : ContDiff ℝ smTop f) (s : ℝ),
      dx (fun u => f (z + (s : ℂ) * (u - z))) x = s * dx f (z + (s : ℂ) * (x - z)) ∧
      dy (fun u => f (z + (s : ℂ) * (u - z))) x = s * dy f (z + (s : ℂ) * (x - z)) := fun f hf s => by
    have heq : (fun u => f (z + (s : ℂ) * (u - z))) = fun u => f (s • u + (z - (s : ℂ) * z)) :=
      funext fun u => by rw [Complex.real_smul]; congr 1; ring
    have heqx : s • x + (z - (s : ℂ) * z) = z + (s : ℂ) * (x - z) := by rw [Complex.real_smul]; ring
    rw [heq, dx_affine_eq hf s _, dy_affine_eq hf s _]; dsimp only; rw [heqx]; exact ⟨rfl, rfl⟩
  have hdt_comp : ∀ (f : ℂ → ℝ) (hf : ContDiff ℝ smTop f) (s : ℝ),
      HasDerivAt (fun t : ℝ => t * f (z + (t : ℂ) * (x - z)))
        (f (z + (s : ℂ) * (x - z)) +
         s * ((x.re - z.re) * dx f (z + (s : ℂ) * (x - z)) +
              (x.im - z.im) * dy f (z + (s : ℂ) * (x - z)))) s := fun f hf s => by
    have hline : HasDerivAt (fun t : ℝ => z + (t : ℂ) * (x - z)) (x - z) s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (x - z)).const_add z
    have hcomp := (hf.differentiable smTop_ne_zero _).hasFDerivAt.comp_hasDerivAt s hline
    have hcomp' : HasDerivAt (fun t : ℝ => f (z + (t : ℂ) * (x - z)))
        ((x.re - z.re) * dx f (z + (s : ℂ) * (x - z)) + (x.im - z.im) * dy f (z + (s : ℂ) * (x - z))) s := by
      refine hcomp.congr_deriv ?_
      rw [clm_complex_real_eq (fderiv ℝ f (z + (s : ℂ) * (x - z)))]
      simp only [add_apply, smul_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, smul_eq_mul, Complex.sub_re, Complex.sub_im,
        ← dx_eq_fderiv (hf.differentiable smTop_ne_zero _),
        ← dy_eq_fderiv (hf.differentiable smTop_ne_zero _)]; ring
    exact ((hasDerivAt_id s).mul hcomp').congr_deriv (by dsimp only [id]; ring)
  constructor
  · change dy (fun u => ∫ s in Set.Icc (0 : ℝ) 1, F u s) x = _
    rw [hpar.2.2 x, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hpt : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        dy (fun u => F u s) x =
        w01 z d z_far r_far h m (z + (s : ℂ) * (x - z)) +
          s * ((x.re - z.re) * dx (w01 z d z_far r_far h m) (z + (s : ℂ) * (x - z)) +
               (x.im - z.im) * dy (w01 z d z_far r_far h m) (z + (s : ℂ) * (x - z))) := fun s hs => by
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hsub_cd1 : ContDiff ℝ smTop (fun u : ℂ => w01 z d z_far r_far h m (z + (s : ℂ) * (u - z))) :=
        hcd.2.2.2.2.1.comp (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
      have hsub_cd2 : ContDiff ℝ smTop (fun u : ℂ => w02 z d z_far r_far h m (z + (s : ℂ) * (u - z))) :=
        hcd.2.2.2.2.2.comp (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
      have hF_eq : (fun u => F u s) =
          fun u => (u.im - z.im) * w01 z d z_far r_far h m (z + (s : ℂ) * (u - z)) +
            (-1) * ((u.re - z.re) * w02 z d z_far r_far h m (z + (s : ℂ) * (u - z))) :=
        funext fun u => by dsimp [F]; ring
      have him_cd : ContDiff ℝ smTop (fun u : ℂ => u.im - z.im) := Complex.imCLM.contDiff.sub contDiff_const
      have hre_cd : ContDiff ℝ smTop (fun u : ℂ => u.re - z.re) := Complex.reCLM.contDiff.sub contDiff_const
      rw [hF_eq, congrFun (dy_add_eq (him_cd.mul hsub_cd1) (contDiff_const.mul (hre_cd.mul hsub_cd2))) x,
          congrFun (dy_const_mul_eq (-1) (hre_cd.mul hsub_cd2)) x,
          congrFun (dy_mul_eq him_cd hsub_cd1) x,
          congrFun (dy_mul_eq hre_cd hsub_cd2) x]
      have hy_im : dy (fun u : ℂ => u.im - z.im) x = 1 := by
        have : (fun t : ℝ => (x + Complex.I * (t : ℂ)).im - z.im) = fun t => x.im - z.im + t := funext fun t => by simp; ring
        dsimp only [dy]; rw [this]; exact ((hasDerivAt_id (0 : ℝ)).const_add (x.im - z.im)).deriv
      have hy_re : dy (fun u : ℂ => u.re - z.re) x = 0 := by
        have : (fun t : ℝ => (x + Complex.I * (t : ℂ)).re - z.re) = fun _ => x.re - z.re := funext fun t => by simp
        dsimp only [dy]; rw [this, deriv_const]
      rw [hy_im, hy_re, (hscale_comp _ hcd.2.2.2.2.1 s).2, (hscale_comp _ hcd.2.2.2.2.2 s).2]
      have hd0 := hdiv0 s hs
      linear_combination -(s * (x.re - z.re)) * hd0
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => s * w01 z d z_far r_far h m (z + (s : ℂ) * (x - z)))
      (f' := fun s => dy (fun u => F u s) x)
      (fun s hs => (hdt_comp _ hcd.2.2.2.2.1 s).congr_deriv (hpt s hs).symm)
      ((((hcd.2.2.2.2.1.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).add
        (continuous_id.mul ((continuous_const.mul ((contDiff_dx hcd.2.2.2.2.1).continuous.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).add
         (continuous_const.mul ((contDiff_dy hcd.2.2.2.2.1).continuous.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))))))).intervalIntegrable 0 1).congr
        (fun s hs => (hpt s (Set.uIoc_subset_uIcc hs)).symm))
    rw [hftc]; simp
  · change dx (fun u => ∫ s in Set.Icc (0 : ℝ) 1, F u s) x = _
    rw [hpar.2.1 x, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hpt : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        dx (fun u => F u s) x =
        -(w02 z d z_far r_far h m (z + (s : ℂ) * (x - z)) +
          s * ((x.re - z.re) * dx (w02 z d z_far r_far h m) (z + (s : ℂ) * (x - z)) +
               (x.im - z.im) * dy (w02 z d z_far r_far h m) (z + (s : ℂ) * (x - z)))) := fun s hs => by
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hsub_cd1 : ContDiff ℝ smTop (fun u : ℂ => w01 z d z_far r_far h m (z + (s : ℂ) * (u - z))) :=
        hcd.2.2.2.2.1.comp (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
      have hsub_cd2 : ContDiff ℝ smTop (fun u : ℂ => w02 z d z_far r_far h m (z + (s : ℂ) * (u - z))) :=
        hcd.2.2.2.2.2.comp (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
      have hF_eq : (fun u => F u s) =
          fun u => (u.im - z.im) * w01 z d z_far r_far h m (z + (s : ℂ) * (u - z)) +
            (-1) * ((u.re - z.re) * w02 z d z_far r_far h m (z + (s : ℂ) * (u - z))) :=
        funext fun u => by dsimp [F]; ring
      have him_cd : ContDiff ℝ smTop (fun u : ℂ => u.im - z.im) := Complex.imCLM.contDiff.sub contDiff_const
      have hre_cd : ContDiff ℝ smTop (fun u : ℂ => u.re - z.re) := Complex.reCLM.contDiff.sub contDiff_const
      rw [hF_eq, congrFun (dx_add_eq (him_cd.mul hsub_cd1) (contDiff_const.mul (hre_cd.mul hsub_cd2))) x,
          congrFun (dx_const_mul_eq (-1) (hre_cd.mul hsub_cd2)) x,
          congrFun (dx_mul_eq him_cd hsub_cd1) x,
          congrFun (dx_mul_eq hre_cd hsub_cd2) x]
      have hx_im : dx (fun u : ℂ => u.im - z.im) x = 0 := by
        have : (fun t : ℝ => (x + (t : ℂ)).im - z.im) = fun _ => x.im - z.im := funext fun t => by simp
        dsimp only [dx]; rw [this, deriv_const]
      have hx_re : dx (fun u : ℂ => u.re - z.re) x = 1 := by
        have : (fun t : ℝ => (x + (t : ℂ)).re - z.re) = fun t => x.re - z.re + t := funext fun t => by simp; ring
        dsimp only [dx]; rw [this]; exact ((hasDerivAt_id (0 : ℝ)).const_add (x.re - z.re)).deriv
      rw [hx_im, hx_re, (hscale_comp _ hcd.2.2.2.2.1 s).1, (hscale_comp _ hcd.2.2.2.2.2 s).1]
      have hd0 := hdiv0 s hs
      linear_combination (s * (x.im - z.im)) * hd0
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => -(s * w02 z d z_far r_far h m (z + (s : ℂ) * (x - z))))
      (f' := fun s => dx (fun u => F u s) x)
      (fun s hs => (hdt_comp _ hcd.2.2.2.2.2 s).neg.congr_deriv (hpt s hs).symm)
      (((((hcd.2.2.2.2.2.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).add
        (continuous_id.mul ((continuous_const.mul ((contDiff_dx hcd.2.2.2.2.2).continuous.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).add
         (continuous_const.mul ((contDiff_dy hcd.2.2.2.2.2).continuous.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))))))).neg).intervalIntegrable 0 1).congr
        (fun s hs => (hpt s (Set.uIoc_subset_uIcc hs)).symm))
    rw [hftc]; simp

/-- Main `(MT4)` export: smooth transport vector field `(W1, W2)` and target Jacobian `J`
    with universal constants `C_W, C_J` independent of `z, d, h, m` (and even `Ω`). -/
lemma exists_transport_field :
    ∃ (C_W C_J : ℝ), 1 ≤ C_W ∧ 1 ≤ C_J ∧
      ∀ {z z_far : ℂ} {d r_far h m : ℝ},
        0 < d → 0 < r_far → d ≤ r_far / 8 →
        4 * r_far ≤ ‖z_far - z‖ → ‖z_far - z‖ ≤ 64 * r_far →
        0 < h → |m| ≤ 1 →
        let W1 := wTrans1 z d z_far r_far h m
        let W2 := wTrans2 z d z_far r_far h m
        let J := jTarget z d z_far r_far h m
        let r := fun x : ℂ => d + ‖x - z‖
        let η := fun x : ℂ => 1 / (h * (d + ‖x - z‖) ^ 2)
        ContDiff ℝ smTop W1 ∧ ContDiff ℝ smTop W2 ∧ ContDiff ℝ smTop J ∧
        (∀ x : ℂ, dx W1 x + dy W2 x = J x - 1) ∧
        (∀ x ∈ Metric.ball z (d / 4), W1 x = 0 ∧ W2 x = 0) ∧
        (∀ x : ℂ, x ∉ hullSet z d z_far r_far → W1 x = 0 ∧ W2 x = 0 ∧ J x = 1) ∧
        (∀ x : ℂ,
          |W1 x| ≤ C_W * r x * η x ∧ |W2 x| ≤ C_W * r x * η x ∧
          |dx W1 x| ≤ C_W * η x ∧ |dy W1 x| ≤ C_W * η x ∧
          |dx W2 x| ≤ C_W * η x ∧ |dy W2 x| ≤ C_W * η x ∧
          |dx (dx W1) x| ≤ C_W * η x / r x ∧ |dx (dy W1) x| ≤ C_W * η x / r x ∧
          |dy (dx W1) x| ≤ C_W * η x / r x ∧ |dy (dy W1) x| ≤ C_W * η x / r x ∧
          |dx (dx W2) x| ≤ C_W * η x / r x ∧ |dx (dy W2) x| ≤ C_W * η x / r x ∧
          |dy (dx W2) x| ≤ C_W * η x / r x ∧ |dy (dy W2) x| ≤ C_W * η x / r x) ∧
        (∀ x : ℂ,
          |J x - 1| ≤ C_J * η x ∧
          |dx J x| ≤ C_J * η x / r x ∧ |dy J x| ≤ C_J * η x / r x ∧
          |dx (dx J) x| ≤ C_J * η x / r x ^ 2 ∧ |dx (dy J) x| ≤ C_J * η x / r x ^ 2 ∧
          |dy (dx J) x| ≤ C_J * η x / r x ^ 2 ∧ |dy (dy J) x| ≤ C_J * η x / r x ^ 2) := by
  obtain ⟨Mp, hMp1, hMp⟩ := exists_c3_bounds_of_support (R := 1) contDiff_phiAnn fun u hu => phiAnn_zero_of_ge hu.le
  obtain ⟨Mxi, hMxi1, hMxi⟩ := exists_c3_bounds_of_support (R := 1) contDiff_phiDisc fun u hu => phiDisc_zero_of_ge hu.le
  obtain ⟨Mchi, hMchi1, hMchi⟩ := exists_c3_bounds_of_support (R := 1 / 2) (contDiff_radCut (1 / 4) (1 / 2))
    fun u hu => radCut_zero_of_ge (by norm_num) (by norm_num) hu.le
  obtain ⟨C_w0, hCw0_1, hCw0⟩ := c3Bound_w0
  let C_W : ℝ := C_w0 + 2000 * Mchi * C_w0
  let C_J : ℝ := max 1 (2 * Real.pi * (16 * Mp + 66 ^ 4 * Mxi))
  refine ⟨C_W, C_J, by dsimp [C_W]; nlinarith only [hMchi1, hCw0_1], le_max_left _ _, ?_⟩
  intro z z_far d r_far h m hd hr hdr hzf_lo hzf_hi hh hm
  dsimp only
  have hcd0 := contDiff_w0 (z := z) (z_far := z_far) (h := h) (m := m) hd hr hdr
  have hchi_cd : ContDiff ℝ smTop (chiD z d) :=
    (contDiff_radCut (1 / 4) (1 / 2)).comp ((contDiff_id.sub contDiff_const).div_const _)
  have hpsi_cd := contDiff_psiStream (z := z) (z_far := z_far) (h := h) (m := m) hd hr hdr
  have hcp_cd : ContDiff ℝ smTop (fun u => chiD z d u * psiStream z d z_far r_far h m u) :=
    hchi_cd.mul hpsi_cd
  have hW1_cd : ContDiff ℝ smTop (wTrans1 z d z_far r_far h m) := hcd0.2.2.2.2.1.sub (contDiff_dy hcp_cd)
  have hW2_cd : ContDiff ℝ smTop (wTrans2 z d z_far r_far h m) := hcd0.2.2.2.2.2.add (contDiff_dx hcp_cd)
  have hJ_cd : ContDiff ℝ smTop (jTarget z d z_far r_far h m) :=
    contDiff_const.add (contDiff_const.mul ((contDiff_xiDens z_far r_far).sub (contDiff_pDens z d)))
  have hdiv : ∀ x : ℂ, dx (wTrans1 z d z_far r_far h m) x + dy (wTrans2 z d z_far r_far h m) x =
      jTarget z d z_far r_far h m x - 1 := fun x => by
    have h1 : dx (wTrans1 z d z_far r_far h m) x =
        dx (w01 z d z_far r_far h m) x - dx (dy (fun u => chiD z d u * psiStream z d z_far r_far h m u)) x := by
      have heq : wTrans1 z d z_far r_far h m =
          fun u => w01 z d z_far r_far h m u + (-1) * dy (fun v => chiD z d v * psiStream z d z_far r_far h m v) u :=
        funext fun u => by dsimp [wTrans1]; ring
      rw [heq, congrFun (dx_add_eq hcd0.2.2.2.2.1 (contDiff_const.mul (contDiff_dy hcp_cd))) x,
          congrFun (dx_const_mul_eq (-1) (contDiff_dy hcp_cd)) x]; ring
    have h2 : dy (wTrans2 z d z_far r_far h m) x =
        dy (w02 z d z_far r_far h m) x + dy (dx (fun u => chiD z d u * psiStream z d z_far r_far h m u)) x :=
      congrFun (dy_add_eq hcd0.2.2.2.2.2 (contDiff_dx hcp_cd)) x
    have hsym := GeoMovingDisc.dx_dy_comm hcp_cd x
    rw [h1, h2, hsym]
    have hd0 := div_w0_eq (z := z) (z_far := z_far) (h := h) (m := m) hd hr hdr x
    dsimp [jTarget]; linarith only [hd0]
  have hzero_in : ∀ x ∈ Metric.ball z (d / 4),
      wTrans1 z d z_far r_far h m x = 0 ∧ wTrans2 z d z_far r_far h m x = 0 := fun x hx => by
    have hlt : ‖x - z‖ < d / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hev : (fun u => chiD z d u * psiStream z d z_far r_far h m u) =ᶠ[𝓝 x]
        psiStream z d z_far r_far h m :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun u hu => by
        have hu' : ‖u - z‖ < d / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
        have h1 : ‖(u - z) / (d : ℂ)‖ ≤ 1 / 4 := by
          rw [norm_div, Complex.norm_of_nonneg hd.le, div_le_iff₀ hd]; linarith only [hu']
        dsimp [chiD]; rw [radCut_one_of_le (by norm_num) (by norm_num) h1, one_mul]
    have htx : Tendsto (fun t : ℝ => x + (t : ℂ)) (𝓝 0) (𝓝 x) := by
      have hc : ContinuousAt (fun t : ℝ => x + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
      simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
    have hty : Tendsto (fun t : ℝ => x + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 x) := by
      have hc : ContinuousAt (fun t : ℝ => x + Complex.I * (t : ℂ)) 0 :=
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
    have hdx_eq : dx (fun u => chiD z d u * psiStream z d z_far r_far h m u) x = dx (psiStream z d z_far r_far h m) x := by
      dsimp only [dx]; exact (hev.comp_tendsto htx).deriv_eq
    have hdy_eq : dy (fun u => chiD z d u * psiStream z d z_far r_far h m u) x = dy (psiStream z d z_far r_far h m) x := by
      dsimp only [dy]; exact (hev.comp_tendsto hty).deriv_eq
    obtain ⟨gp1, gp2⟩ := grad_perp_psiStream_eq_w0 (h := h) (m := m) (x := x) hd hr hdr hzf_lo (by linarith only [hlt, hd])
    dsimp [wTrans1, wTrans2]; rw [hdx_eq, hdy_eq, gp1, gp2]; constructor <;> ring
  have hzero_out : ∀ x : ℂ, x ∉ hullSet z d z_far r_far →
      wTrans1 z d z_far r_far h m x = 0 ∧ wTrans2 z d z_far r_far h m x = 0 ∧ jTarget z d z_far r_far h m x = 1 := fun x hx => by
    obtain ⟨hw01, hw02⟩ := w0_zero_of_notMem_hull (h := h) (m := m) hd hr hdr hx
    have hgt_d : d < ‖x - z‖ := by
      by_contra hle; push Not at hle
      exact hx (closedBall_subset_hullSet z_far hr.le (by simpa [Metric.mem_closedBall, dist_eq_norm] using hle))
    have hgt_r : r_far < ‖x - z_far‖ := by
      by_contra hle; push Not at hle
      exact hx (farBall_subset_hullSet hd.le z_far r_far (by simpa [Metric.mem_closedBall, dist_eq_norm] using hle))
    have hopen : IsOpen {u : ℂ | d / 2 < ‖u - z‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have hev : (fun u => chiD z d u * psiStream z d z_far r_far h m u) =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem (hopen.mem_nhds (show d / 2 < ‖x - z‖ by linarith only [hgt_d, hd])) fun u hu => by
        have h1 : 1 / 2 ≤ ‖(u - z) / (d : ℂ)‖ := by
          rw [norm_div, Complex.norm_of_nonneg hd.le, le_div_iff₀ hd]; linarith only [show d / 2 < ‖u - z‖ from hu]
        dsimp [chiD]; rw [radCut_zero_of_ge (by norm_num) (by norm_num) h1, zero_mul]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [wTrans1]; rw [hw01, dy_zero_of_ev_zero hev]; ring
    · dsimp [wTrans2]; rw [hw02, dx_zero_of_ev_zero hev]; ring
    · dsimp [jTarget]; rw [pDens_zero_of_ge hd hgt_d.le, xiDens_zero_of_ge hr hgt_r.le]; ring
  -- `C^3` bound on `chiD * psiStream` everywhere on `ℂ`!
  have hcp_bd : ∀ x : ℂ,
      C3BoundAt (fun u => chiD z d u * psiStream z d z_far r_far h m u) x
        (2000 * Mchi * C_w0 / h)
        (2000 * Mchi * C_w0 / (h * (d + ‖x - z‖)))
        (2000 * Mchi * C_w0 / (h * (d + ‖x - z‖) ^ 2))
        (2000 * Mchi * C_w0 / (h * (d + ‖x - z‖) ^ 3)) := fun x => by
    have hrx_pos : 0 < d + ‖x - z‖ := by linarith only [hd, norm_nonneg (x - z)]
    by_cases hfar : d / 2 < ‖x - z‖
    · have hopen : IsOpen {u : ℂ | d / 2 < ‖u - z‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      have hf : (fun u => chiD z d u * psiStream z d z_far r_far h m u) =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (hopen.mem_nhds hfar) fun u hu => by
          have h1 : 1 / 2 ≤ ‖(u - z) / (d : ℂ)‖ := by
            rw [norm_div, Complex.norm_of_nonneg hd.le, le_div_iff₀ hd]; linarith only [show d / 2 < ‖u - z‖ from hu]
          dsimp [chiD]; rw [radCut_zero_of_ge (by norm_num) (by norm_num) h1, zero_mul]
      have h1x : dx (fun u => chiD z d u * psiStream z d z_far r_far h m u) =ᶠ[𝓝 x] 0 :=
        hf.eventually_nhds.mono fun w hw => dx_zero_of_ev_zero hw
      have h1y : dy (fun u => chiD z d u * psiStream z d z_far r_far h m u) =ᶠ[𝓝 x] 0 :=
        hf.eventually_nhds.mono fun w hw => dy_zero_of_ev_zero hw
      have h2xx : dx (dx (fun u => chiD z d u * psiStream z d z_far r_far h m u)) =ᶠ[𝓝 x] 0 :=
        h1x.eventually_nhds.mono fun w hw => dx_zero_of_ev_zero hw
      have h2xy : dx (dy (fun u => chiD z d u * psiStream z d z_far r_far h m u)) =ᶠ[𝓝 x] 0 :=
        h1y.eventually_nhds.mono fun w hw => dx_zero_of_ev_zero hw
      have h2yx : dy (dx (fun u => chiD z d u * psiStream z d z_far r_far h m u)) =ᶠ[𝓝 x] 0 :=
        h1x.eventually_nhds.mono fun w hw => dy_zero_of_ev_zero hw
      have h2yy : dy (dy (fun u => chiD z d u * psiStream z d z_far r_far h m u)) =ᶠ[𝓝 x] 0 :=
        h1y.eventually_nhds.mono fun w hw => dy_zero_of_ev_zero hw
      dsimp only [C3BoundAt]
      have hf0 : chiD z d x * psiStream z d z_far r_far h m x = 0 := hf.self_of_nhds
      rw [hf0, h1x.self_of_nhds, h1y.self_of_nhds,
          h2xx.self_of_nhds, h2xy.self_of_nhds, h2yx.self_of_nhds, h2yy.self_of_nhds,
          dx_zero_of_ev_zero h2xx, dx_zero_of_ev_zero h2xy, dx_zero_of_ev_zero h2yx, dx_zero_of_ev_zero h2yy,
          dy_zero_of_ev_zero h2xx, dy_zero_of_ev_zero h2xy, dy_zero_of_ev_zero h2yx, dy_zero_of_ev_zero h2yy]
      simp only [Pi.zero_apply, abs_zero]
      have hmc : 0 ≤ Mchi := by linarith only [hMchi1]
      have hcw : 0 ≤ C_w0 := by linarith only [hCw0_1]
      refine ⟨by positivity, by positivity, by positivity,
        by positivity, by positivity, by positivity, by positivity,
        by positivity, by positivity, by positivity, by positivity,
        by positivity, by positivity, by positivity, by positivity⟩
    · have hx_le : ‖x - z‖ ≤ d / 2 := not_lt.mp hfar
      have hrx_le : d + ‖x - z‖ ≤ 2 * d := by linarith only [hx_le, hd]
      have hmono : ∀ {f : ℂ → ℝ} {A0 A1 A2 A3 B0 B1 B2 B3 : ℝ},
          C3BoundAt f x A0 A1 A2 A3 → A0 ≤ B0 → A1 ≤ B1 → A2 ≤ B2 → A3 ≤ B3 → C3BoundAt f x B0 B1 B2 B3 :=
        fun h k0 k1 k2 k3 => ⟨h.1.trans k0, h.2.1.trans k1, h.2.2.1.trans k1,
          h.2.2.2.1.trans k2, h.2.2.2.2.1.trans k2, h.2.2.2.2.2.1.trans k2, h.2.2.2.2.2.2.1.trans k2,
          h.2.2.2.2.2.2.2.1.trans k3, h.2.2.2.2.2.2.2.2.1.trans k3, h.2.2.2.2.2.2.2.2.2.1.trans k3, h.2.2.2.2.2.2.2.2.2.2.1.trans k3,
          h.2.2.2.2.2.2.2.2.2.2.2.1.trans k3, h.2.2.2.2.2.2.2.2.2.2.2.2.1.trans k3, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans k3, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans k3⟩
      -- `C^3` bound on `chiD z d` at `x`: `Mchi`, `Mchi/d`, `Mchi/d^2`, `Mchi/d^3`!
      have hchi_eq : chiD z d = fun u => radCut (1 / 4) (1 / 2) (d⁻¹ • u + (-z / (d : ℂ))) :=
        funext fun u => by
          dsimp [chiD]; congr 1
          rw [Complex.ofReal_inv]; field_simp [Complex.ofReal_ne_zero.mpr hd.ne']; ring
      have hchi_c3 : C3BoundAt (chiD z d) x Mchi (Mchi / d) (Mchi / d ^ 2) (Mchi / d ^ 3) := by
        rw [hchi_eq]
        have h := c3Bound_affine_comp (contDiff_radCut (1 / 4) (1 / 2)) (inv_nonneg.mpr hd.le) (-z / (d : ℂ)) x (hMchi _)
        refine hmono h le_rfl (by ring_nf; rfl) (by ring_nf; rfl) (by ring_nf; rfl)
      -- `C^3` bound on `psiStream` at `x`: `C_w0/h`, `4 C_w0/(h d)`, `6 C_w0/(h d^2)`, `8 C_w0/(h d^3)`!
      let F : ℂ → ℝ → ℝ := fun u s =>
        (u.im - z.im) * w01 z d z_far r_far h m (z + (s : ℂ) * (u - z)) +
        (-1) * ((u.re - z.re) * w02 z d z_far r_far h m (z + (s : ℂ) * (u - z)))
      have hlin : ContDiff ℝ smTop (fun q : ℂ × ℝ => z + (q.2 : ℂ) * (q.1 - z)) :=
        contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul (contDiff_fst.sub contDiff_const))
      have hF_cd : ContDiffOn ℝ smTop (fun q : ℂ × ℝ => F q.1 q.2) (Set.univ ×ˢ Set.univ) :=
        ((((Complex.imCLM.contDiff.comp contDiff_fst).sub contDiff_const).mul (hcd0.2.2.2.2.1.comp hlin)).add
         (contDiff_const.mul (((Complex.reCLM.contDiff.comp contDiff_fst).sub contDiff_const).mul (hcd0.2.2.2.2.2.comp hlin)))).contDiffOn
      have hF_pt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          C3BoundAt (fun u => F u s) x
            (C_w0 / h) (4 * C_w0 / (h * d)) (6 * C_w0 / (h * d ^ 2)) (8 * C_w0 / (h * d ^ 3)) := fun s hs => by
        have hcomp_bd : ∀ {g : ℂ → ℝ}, ContDiff ℝ smTop g →
            C3BoundAt g (z + (s : ℂ) * (x - z))
              (C_w0 / (h * d)) (C_w0 / (h * d ^ 2)) (C_w0 / (h * d ^ 3)) (C_w0 / (h * d ^ 4)) →
            C3BoundAt (fun u => g (z + (s : ℂ) * (u - z))) x
              (C_w0 / (h * d)) (C_w0 / (h * d ^ 2)) (C_w0 / (h * d ^ 3)) (C_w0 / (h * d ^ 4)) := fun {g} hg hgb => by
          have heq : (fun u => g (z + (s : ℂ) * (u - z))) = fun u => g (s • u + (z - (s : ℂ) * z)) :=
            funext fun u => by rw [Complex.real_smul]; congr 1; ring
          have heqx : s • x + (z - (s : ℂ) * z) = z + (s : ℂ) * (x - z) := by rw [Complex.real_smul]; ring
          have hs1 : s ≤ 1 := hs.2
          have hs2 : s ^ 2 ≤ 1 := by nlinarith only [hs.1, hs.2]
          have hs3 : s ^ 3 ≤ 1 := by nlinarith only [hs.1, hs.2, hs2]
          have hgx := contDiff_dx hg; have hgy := contDiff_dy hg
          have hgxx := contDiff_dx hgx; have hgxy := contDiff_dx hgy
          have hgyx := contDiff_dy hgx; have hgyy := contDiff_dy hgy
          have ha_cd : ContDiff ℝ smTop (fun u : ℂ => s • u + (z - (s : ℂ) * z)) :=
            ((contDiff_const (c := s)).smul contDiff_id).add contDiff_const
          have hgx_c : ContDiff ℝ smTop (fun u : ℂ => dx g (s • u + (z - (s : ℂ) * z))) := hgx.comp ha_cd
          have hgy_c : ContDiff ℝ smTop (fun u : ℂ => dy g (s • u + (z - (s : ℂ) * z))) := hgy.comp ha_cd
          have hgxx_c : ContDiff ℝ smTop (fun u : ℂ => dx (dx g) (s • u + (z - (s : ℂ) * z))) := hgxx.comp ha_cd
          have hgxy_c : ContDiff ℝ smTop (fun u : ℂ => dx (dy g) (s • u + (z - (s : ℂ) * z))) := hgxy.comp ha_cd
          have hgyx_c : ContDiff ℝ smTop (fun u : ℂ => dy (dx g) (s • u + (z - (s : ℂ) * z))) := hgyx.comp ha_cd
          have hgyy_c : ContDiff ℝ smTop (fun u : ℂ => dy (dy g) (s • u + (z - (s : ℂ) * z))) := hgyy.comp ha_cd
          rcases hgb with ⟨b0, bx, by_, b2xx, b2xy, b2yx, b2yy, b3xxx, b3xxy, b3xyx, b3xyy, b3yxx, b3yxy, b3yyx, b3yyy⟩
          have hm1 : ∀ v B : ℝ, 0 ≤ B → |v| ≤ B → |s * v| ≤ B := fun v B _ hv => by
            rw [abs_mul, abs_of_nonneg hs.1]; exact (mul_le_of_le_one_left (abs_nonneg v) hs1).trans hv
          have hm2 : ∀ v B : ℝ, 0 ≤ B → |v| ≤ B → |s * (s * v)| ≤ B := fun v B _ hv => by
            rw [show s * (s * v) = s ^ 2 * v by ring, abs_mul, abs_of_nonneg (sq_nonneg s)]
            exact (mul_le_of_le_one_left (abs_nonneg v) hs2).trans hv
          have hm3 : ∀ v B : ℝ, 0 ≤ B → |v| ≤ B → |s * (s * (s * v))| ≤ B := fun v B _ hv => by
            rw [show s * (s * (s * v)) = s ^ 3 * v by ring, abs_mul, abs_of_nonneg (pow_nonneg hs.1 3)]
            exact (mul_le_of_le_one_left (abs_nonneg v) hs3).trans hv
          rw [heq]; dsimp only [C3BoundAt]
          rw [dx_affine_eq hg s _, dy_affine_eq hg s _,
              dx_const_mul_eq s hgx_c, dx_affine_eq hgx s _,
              dx_const_mul_eq s hgy_c, dx_affine_eq hgy s _,
              dy_const_mul_eq s hgx_c, dy_affine_eq hgx s _,
              dy_const_mul_eq s hgy_c, dy_affine_eq hgy s _,
              dx_const_mul_eq s (contDiff_const.mul hgxx_c), dx_const_mul_eq s hgxx_c, dx_affine_eq hgxx s _,
              dx_const_mul_eq s (contDiff_const.mul hgxy_c), dx_const_mul_eq s hgxy_c, dx_affine_eq hgxy s _,
              dx_const_mul_eq s (contDiff_const.mul hgyx_c), dx_const_mul_eq s hgyx_c, dx_affine_eq hgyx s _,
              dx_const_mul_eq s (contDiff_const.mul hgyy_c), dx_const_mul_eq s hgyy_c, dx_affine_eq hgyy s _,
              dy_const_mul_eq s (contDiff_const.mul hgxx_c), dy_const_mul_eq s hgxx_c, dy_affine_eq hgxx s _,
              dy_const_mul_eq s (contDiff_const.mul hgxy_c), dy_const_mul_eq s hgxy_c, dy_affine_eq hgxy s _,
              dy_const_mul_eq s (contDiff_const.mul hgyx_c), dy_const_mul_eq s hgyx_c, dy_affine_eq hgyx s _,
              dy_const_mul_eq s (contDiff_const.mul hgyy_c), dy_const_mul_eq s hgyy_c, dy_affine_eq hgyy s _]
          dsimp only
          rw [heqx]
          have hcw : 0 ≤ C_w0 := by linarith only [hCw0_1]
          exact ⟨b0, hm1 _ _ (by positivity) bx, hm1 _ _ (by positivity) by_,
            hm2 _ _ (by positivity) b2xx, hm2 _ _ (by positivity) b2xy, hm2 _ _ (by positivity) b2yx, hm2 _ _ (by positivity) b2yy,
            hm3 _ _ (by positivity) b3xxx, hm3 _ _ (by positivity) b3xxy, hm3 _ _ (by positivity) b3xyx, hm3 _ _ (by positivity) b3xyy,
            hm3 _ _ (by positivity) b3yxx, hm3 _ _ (by positivity) b3yxy, hm3 _ _ (by positivity) b3yyx, hm3 _ _ (by positivity) b3yyy⟩
        have hw0_s := hCw0 hd hr hdr hzf_hi hh hm (z + (s : ℂ) * (x - z))
        have hds : d ≤ d + ‖(z + (s : ℂ) * (x - z)) - z‖ := by linarith only [norm_nonneg ((z + (s : ℂ) * (x - z)) - z)]
        have hcw : 0 ≤ C_w0 := by linarith only [hCw0_1]
        have hmon_d : ∀ {g : ℂ → ℝ},
            C3BoundAt g (z + (s : ℂ) * (x - z))
              (C_w0 / (h * (d + ‖(z + (s : ℂ) * (x - z)) - z‖)))
              (C_w0 / (h * (d + ‖(z + (s : ℂ) * (x - z)) - z‖) ^ 2))
              (C_w0 / (h * (d + ‖(z + (s : ℂ) * (x - z)) - z‖) ^ 3))
              (C_w0 / (h * (d + ‖(z + (s : ℂ) * (x - z)) - z‖) ^ 4)) →
            C3BoundAt g (z + (s : ℂ) * (x - z))
              (C_w0 / (h * d)) (C_w0 / (h * d ^ 2)) (C_w0 / (h * d ^ 3)) (C_w0 / (h * d ^ 4)) := fun hg =>
          ⟨hg.1.trans (div_le_div_of_nonneg_left hcw (by positivity) (mul_le_mul_of_nonneg_left hds hh.le)),
           hg.2.1.trans (div_le_div_of_nonneg_left hcw (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hds 2) hh.le)),
           hg.2.2.1.trans (div_le_div_of_nonneg_left hcw (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hds 2) hh.le)),
           hg.2.2.2.1.trans (div_le_div_of_nonneg_left hcw (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hds 3) hh.le)),
           hg.2.2.2.2.1.trans (div_le_div_of_nonneg_left hcw (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hds 3) hh.le)),
           hg.2.2.2.2.2.1.trans (div_le_div_of_nonneg_left hcw (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hds 3) hh.le)),
           hg.2.2.2.2.2.2.1.trans (div_le_div_of_nonneg_left hcw (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hds 3) hh.le)),
           hg.2.2.2.2.2.2.2.1.trans (div_le_div_of_nonneg_left hcw (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hds 4) hh.le)),
           hg.2.2.2.2.2.2.2.2.1.trans (div_le_div_of_nonneg_left hcw (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hds 4) hh.le)),
           hg.2.2.2.2.2.2.2.2.2.1.trans (div_le_div_of_nonneg_left hcw (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hds 4) hh.le)),
           hg.2.2.2.2.2.2.2.2.2.2.1.trans (div_le_div_of_nonneg_left hcw (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hds 4) hh.le)),
           hg.2.2.2.2.2.2.2.2.2.2.2.1.trans (div_le_div_of_nonneg_left hcw (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hds 4) hh.le)),
           hg.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (div_le_div_of_nonneg_left hcw (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hds 4) hh.le)),
           hg.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (div_le_div_of_nonneg_left hcw (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hds 4) hh.le)),
           hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (div_le_div_of_nonneg_left hcw (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hds 4) hh.le))⟩
        have hb1 := hcomp_bd hcd0.2.2.2.2.1 (hmon_d hw0_s.1)
        have hb2 := hcomp_bd hcd0.2.2.2.2.2 (hmon_d hw0_s.2)
        have hsub1_cd : ContDiff ℝ smTop (fun u : ℂ => w01 z d z_far r_far h m (z + (s : ℂ) * (u - z))) :=
          hcd0.2.2.2.2.1.comp (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
        have hsub2_cd : ContDiff ℝ smTop (fun u : ℂ => w02 z d z_far r_far h m (z + (s : ℂ) * (u - z))) :=
          hcd0.2.2.2.2.2.comp (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
        have hp1 := c3Bound_mul_prod (Complex.imCLM.contDiff.sub contDiff_const) hsub1_cd
          (by positivity) zero_le_one le_rfl le_rfl (by positivity) (by positivity) (by positivity) (by positivity)
          (hmono (c3Bound_im_sub z x) hx_le le_rfl le_rfl le_rfl) hb1
        have hp2 := c3Bound_const_mul ((Complex.reCLM.contDiff.sub contDiff_const).mul hsub2_cd) (-1)
          (c3Bound_mul_prod (Complex.reCLM.contDiff.sub contDiff_const) hsub2_cd
            (by positivity) zero_le_one le_rfl le_rfl (by positivity) (by positivity) (by positivity) (by positivity)
            (hmono (c3Bound_re_sub z x) hx_le le_rfl le_rfl le_rfl) hb2)
        have hsum := c3Bound_add ((Complex.imCLM.contDiff.sub contDiff_const).mul hsub1_cd)
          (contDiff_const.mul ((Complex.reCLM.contDiff.sub contDiff_const).mul hsub2_cd)) hp1 hp2
        refine hmono hsum ?_ ?_ ?_ ?_
        · rw [abs_neg, abs_one, one_mul]; field_simp [hh.ne', hd.ne']; ring_nf; rfl
        · rw [abs_neg, abs_one, one_mul]
          calc _ = 3 * (C_w0 / (h * d)) := by field_simp [hh.ne', hd.ne']; ring
            _ ≤ 4 * (C_w0 / (h * d)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = 4 * C_w0 / (h * d) := by ring
        · rw [abs_neg, abs_one, one_mul]
          calc _ = 5 * (C_w0 / (h * d ^ 2)) := by field_simp [hh.ne', hd.ne']; ring
            _ ≤ 6 * (C_w0 / (h * d ^ 2)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = 6 * C_w0 / (h * d ^ 2) := by ring
        · rw [abs_neg, abs_one, one_mul]
          calc _ = 7 * (C_w0 / (h * d ^ 3)) := by field_simp [hh.ne', hd.ne']; ring
            _ ≤ 8 * (C_w0 / (h * d ^ 3)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = 8 * C_w0 / (h * d ^ 3) := by ring
      have hpsi_c3 : C3BoundAt (psiStream z d z_far r_far h m) x
          (C_w0 / h) (4 * C_w0 / (h * d)) (6 * C_w0 / (h * d ^ 2)) (8 * C_w0 / (h * d ^ 3)) := by
        have hI := c3Bound_param_integral isCompact_Icc measurableSet_Icc measure_Icc_lt_top.ne isOpen_univ (Set.subset_univ _)
          hF_cd (integrableOn_const measure_Icc_lt_top.ne) (integrableOn_const measure_Icc_lt_top.ne)
          (integrableOn_const measure_Icc_lt_top.ne) (integrableOn_const measure_Icc_lt_top.ne) hF_pt
        have hvol1 : (volume (Set.Icc (0 : ℝ) 1)).toReal = 1 := by
          rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
        simp only [setIntegral_const, smul_eq_mul, Measure.real, hvol1, one_mul] at hI
        have hpeq : (fun u => ∫ s in Set.Icc (0 : ℝ) 1, F u s) = psiStream z d z_far r_far h m :=
          funext fun u => by dsimp [psiStream, F]; congr 1; ext s; ring
        rwa [hpeq] at hI
      have hmc : 0 ≤ Mchi := by linarith only [hMchi1]
      have hcw : 0 ≤ C_w0 := by linarith only [hCw0_1]
      have hprod := c3Bound_mul_prod hchi_cd hpsi_cd (by positivity) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) (by positivity) hchi_c3 hpsi_c3
      have hinv1 : 1 / d ≤ 2 / (d + ‖x - z‖) := by rw [div_le_div_iff₀ hd hrx_pos]; linarith only [hrx_le]
      have hinv2 : 1 / d ^ 2 ≤ 4 / (d + ‖x - z‖) ^ 2 := by
        rw [div_le_div_iff₀ (pow_pos hd 2) (pow_pos hrx_pos 2)]
        have := pow_le_pow_left₀ hrx_pos.le hrx_le 2; linarith only [this]
      have hinv3 : 1 / d ^ 3 ≤ 8 / (d + ‖x - z‖) ^ 3 := by
        rw [div_le_div_iff₀ (pow_pos hd 3) (pow_pos hrx_pos 3)]
        have := pow_le_pow_left₀ hrx_pos.le hrx_le 3; linarith only [this]
      refine hmono hprod ?_ ?_ ?_ ?_
      · calc _ = 1 * (Mchi * C_w0 / h) := by ring
          _ ≤ 2000 * (Mchi * C_w0 / h) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 2000 * Mchi * C_w0 / h := by ring
      · calc _ = 5 * (Mchi * C_w0 / h) * (1 / d) := by field_simp [hh.ne', hd.ne']; ring
          _ ≤ 5 * (Mchi * C_w0 / h) * (2 / (d + ‖x - z‖)) := mul_le_mul_of_nonneg_left hinv1 (by positivity)
          _ = 10 * (Mchi * C_w0 / (h * (d + ‖x - z‖))) := by field_simp [hh.ne', hrx_pos.ne']; ring
          _ ≤ 2000 * (Mchi * C_w0 / (h * (d + ‖x - z‖))) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 2000 * Mchi * C_w0 / (h * (d + ‖x - z‖)) := by ring
      · calc _ = 15 * (Mchi * C_w0 / h) * (1 / d ^ 2) := by field_simp [hh.ne', hd.ne']; ring
          _ ≤ 15 * (Mchi * C_w0 / h) * (4 / (d + ‖x - z‖) ^ 2) := mul_le_mul_of_nonneg_left hinv2 (by positivity)
          _ = 60 * (Mchi * C_w0 / (h * (d + ‖x - z‖) ^ 2)) := by field_simp [hh.ne', hrx_pos.ne']; ring
          _ ≤ 2000 * (Mchi * C_w0 / (h * (d + ‖x - z‖) ^ 2)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 2000 * Mchi * C_w0 / (h * (d + ‖x - z‖) ^ 2) := by ring
      · calc _ = 39 * (Mchi * C_w0 / h) * (1 / d ^ 3) := by field_simp [hh.ne', hd.ne']; ring
          _ ≤ 39 * (Mchi * C_w0 / h) * (8 / (d + ‖x - z‖) ^ 3) := mul_le_mul_of_nonneg_left hinv3 (by positivity)
          _ = 312 * (Mchi * C_w0 / (h * (d + ‖x - z‖) ^ 3)) := by field_simp [hh.ne', hrx_pos.ne']; ring
          _ ≤ 2000 * (Mchi * C_w0 / (h * (d + ‖x - z‖) ^ 3)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 2000 * Mchi * C_w0 / (h * (d + ‖x - z‖) ^ 3) := by ring
  -- Combine `c3Bound_w0` and `hcp_bd` for `W1, W2`!
  have hW_bd : ∀ x : ℂ,
      let r := d + ‖x - z‖
      let η := 1 / (h * (d + ‖x - z‖) ^ 2)
      |wTrans1 z d z_far r_far h m x| ≤ C_W * r * η ∧ |wTrans2 z d z_far r_far h m x| ≤ C_W * r * η ∧
      |dx (wTrans1 z d z_far r_far h m) x| ≤ C_W * η ∧ |dy (wTrans1 z d z_far r_far h m) x| ≤ C_W * η ∧
      |dx (wTrans2 z d z_far r_far h m) x| ≤ C_W * η ∧ |dy (wTrans2 z d z_far r_far h m) x| ≤ C_W * η ∧
      |dx (dx (wTrans1 z d z_far r_far h m)) x| ≤ C_W * η / r ∧ |dx (dy (wTrans1 z d z_far r_far h m)) x| ≤ C_W * η / r ∧
      |dy (dx (wTrans1 z d z_far r_far h m)) x| ≤ C_W * η / r ∧ |dy (dy (wTrans1 z d z_far r_far h m)) x| ≤ C_W * η / r ∧
      |dx (dx (wTrans2 z d z_far r_far h m)) x| ≤ C_W * η / r ∧ |dx (dy (wTrans2 z d z_far r_far h m)) x| ≤ C_W * η / r ∧
      |dy (dx (wTrans2 z d z_far r_far h m)) x| ≤ C_W * η / r ∧ |dy (dy (wTrans2 z d z_far r_far h m)) x| ≤ C_W * η / r := fun x => by
    dsimp only
    have hrx_pos : 0 < d + ‖x - z‖ := by linarith only [hd, norm_nonneg (x - z)]
    have hw0 := hCw0 hd hr hdr hzf_hi hh hm x
    have hcp := hcp_bd x
    have he1 : C_W * (d + ‖x - z‖) * (1 / (h * (d + ‖x - z‖) ^ 2)) =
        C_w0 / (h * (d + ‖x - z‖)) + 2000 * Mchi * C_w0 / (h * (d + ‖x - z‖)) := by
      dsimp [C_W]; field_simp [hh.ne', hrx_pos.ne']
    have he2 : C_W * (1 / (h * (d + ‖x - z‖) ^ 2)) =
        C_w0 / (h * (d + ‖x - z‖) ^ 2) + 2000 * Mchi * C_w0 / (h * (d + ‖x - z‖) ^ 2) := by
      dsimp [C_W]; field_simp [hh.ne', hrx_pos.ne']
    have he3 : C_W * (1 / (h * (d + ‖x - z‖) ^ 2)) / (d + ‖x - z‖) =
        C_w0 / (h * (d + ‖x - z‖) ^ 3) + 2000 * Mchi * C_w0 / (h * (d + ‖x - z‖) ^ 3) := by
      dsimp [C_W]; field_simp [hh.ne', hrx_pos.ne']
    have hsub_eq1 : wTrans1 z d z_far r_far h m =
        fun u => w01 z d z_far r_far h m u + (-1) * dy (fun v => chiD z d v * psiStream z d z_far r_far h m v) u :=
      funext fun u => by dsimp [wTrans1]; ring
    have hadd_eq2 : wTrans2 z d z_far r_far h m =
        fun u => w02 z d z_far r_far h m u + dx (fun v => chiD z d v * psiStream z d z_far r_far h m v) u := rfl
    have hdy_cd := contDiff_dy hcp_cd
    have hdx_cd := contDiff_dx hcp_cd
    have htri_sub : ∀ a b A B : ℝ, |a| ≤ A → |b| ≤ B → |a - b| ≤ A + B := fun a b A B ha hb =>
      (abs_sub a b).trans (add_le_add ha hb)
    have htri_add : ∀ a b A B : ℝ, |a| ≤ A → |b| ≤ B → |a + b| ≤ A + B := fun a b A B ha hb =>
      (abs_add_le a b).trans (add_le_add ha hb)
    have hd1x : dx (wTrans1 z d z_far r_far h m) = fun u => dx (w01 z d z_far r_far h m) u - dx (dy (fun v => chiD z d v * psiStream z d z_far r_far h m v)) u := by
      rw [hsub_eq1, dx_add_eq hcd0.2.2.2.2.1 (contDiff_const.mul hdy_cd), dx_const_mul_eq (-1) hdy_cd]; ext u; ring
    have hd1y : dy (wTrans1 z d z_far r_far h m) = fun u => dy (w01 z d z_far r_far h m) u - dy (dy (fun v => chiD z d v * psiStream z d z_far r_far h m v)) u := by
      rw [hsub_eq1, dy_add_eq hcd0.2.2.2.2.1 (contDiff_const.mul hdy_cd), dy_const_mul_eq (-1) hdy_cd]; ext u; ring
    have hd2x : dx (wTrans2 z d z_far r_far h m) = fun u => dx (w02 z d z_far r_far h m) u + dx (dx (fun v => chiD z d v * psiStream z d z_far r_far h m v)) u :=
      dx_add_eq hcd0.2.2.2.2.2 hdx_cd
    have hd2y : dy (wTrans2 z d z_far r_far h m) = fun u => dy (w02 z d z_far r_far h m) u + dy (dx (fun v => chiD z d v * psiStream z d z_far r_far h m v)) u :=
      dy_add_eq hcd0.2.2.2.2.2 hdx_cd
    have hsub_dx : ∀ {f g : ℂ → ℝ}, ContDiff ℝ smTop f → ContDiff ℝ smTop g →
        dx (fun u => f u - g u) x = dx f x - dx g x := fun {f g} hf hg => by
      have : (fun u => f u - g u) = fun u => f u + (-1) * g u := funext fun u => by ring
      rw [this, congrFun (dx_add_eq hf (contDiff_const.mul hg)) x, congrFun (dx_const_mul_eq (-1) hg) x]; ring
    have hsub_dy : ∀ {f g : ℂ → ℝ}, ContDiff ℝ smTop f → ContDiff ℝ smTop g →
        dy (fun u => f u - g u) x = dy f x - dy g x := fun {f g} hf hg => by
      have : (fun u => f u - g u) = fun u => f u + (-1) * g u := funext fun u => by ring
      rw [this, congrFun (dy_add_eq hf (contDiff_const.mul hg)) x, congrFun (dy_const_mul_eq (-1) hg) x]; ring
    rw [he3, he1, he2]
    refine ⟨htri_sub _ _ _ _ hw0.1.1 hcp.2.2.1, htri_add _ _ _ _ hw0.2.1 hcp.2.1,
      by rw [hd1x]; exact htri_sub _ _ _ _ hw0.1.2.1 hcp.2.2.2.2.1,
      by rw [hd1y]; exact htri_sub _ _ _ _ hw0.1.2.2.1 hcp.2.2.2.2.2.2.1,
      by rw [hd2x]; exact htri_add _ _ _ _ hw0.2.2.1 hcp.2.2.2.1,
      by rw [hd2y]; exact htri_add _ _ _ _ hw0.2.2.2.1 hcp.2.2.2.2.2.1,
      by rw [hd1x, hsub_dx (contDiff_dx hcd0.2.2.2.2.1) (contDiff_dx hdy_cd)]; exact htri_sub _ _ _ _ hw0.1.2.2.2.1 hcp.2.2.2.2.2.2.2.2.1,
      by rw [hd1y, hsub_dx (contDiff_dy hcd0.2.2.2.2.1) (contDiff_dy hdy_cd)]; exact htri_sub _ _ _ _ hw0.1.2.2.2.2.1 hcp.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hd1x, hsub_dy (contDiff_dx hcd0.2.2.2.2.1) (contDiff_dx hdy_cd)]; exact htri_sub _ _ _ _ hw0.1.2.2.2.2.2.1 hcp.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hd1y, hsub_dy (contDiff_dy hcd0.2.2.2.2.1) (contDiff_dy hdy_cd)]; exact htri_sub _ _ _ _ hw0.1.2.2.2.2.2.2.1 hcp.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      by rw [hd2x, congrFun (dx_add_eq (contDiff_dx hcd0.2.2.2.2.2) (contDiff_dx hdx_cd)) x]; exact htri_add _ _ _ _ hw0.2.2.2.2.1 hcp.2.2.2.2.2.2.2.1,
      by rw [hd2y, congrFun (dx_add_eq (contDiff_dy hcd0.2.2.2.2.2) (contDiff_dy hdx_cd)) x]; exact htri_add _ _ _ _ hw0.2.2.2.2.2.1 hcp.2.2.2.2.2.2.2.2.2.1,
      by rw [hd2x, congrFun (dy_add_eq (contDiff_dx hcd0.2.2.2.2.2) (contDiff_dx hdx_cd)) x]; exact htri_add _ _ _ _ hw0.2.2.2.2.2.2.1 hcp.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hd2y, congrFun (dy_add_eq (contDiff_dy hcd0.2.2.2.2.2) (contDiff_dy hdx_cd)) x]; exact htri_add _ _ _ _ hw0.2.2.2.2.2.2.2.1 hcp.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  -- `C^2` bounds on `J = 1 + (2 π m / h) (xiDens - pDens)`!
  have hJ_bd : ∀ x : ℂ,
      let r := d + ‖x - z‖
      let η := 1 / (h * (d + ‖x - z‖) ^ 2)
      |jTarget z d z_far r_far h m x - 1| ≤ C_J * η ∧
      |dx (jTarget z d z_far r_far h m) x| ≤ C_J * η / r ∧
      |dy (jTarget z d z_far r_far h m) x| ≤ C_J * η / r ∧
      |dx (dx (jTarget z d z_far r_far h m)) x| ≤ C_J * η / r ^ 2 ∧
      |dx (dy (jTarget z d z_far r_far h m)) x| ≤ C_J * η / r ^ 2 ∧
      |dy (dx (jTarget z d z_far r_far h m)) x| ≤ C_J * η / r ^ 2 ∧
      |dy (dy (jTarget z d z_far r_far h m)) x| ≤ C_J * η / r ^ 2 := fun x => by
    dsimp only
    have hrx_pos : 0 < d + ‖x - z‖ := by linarith only [hd, norm_nonneg (x - z)]
    have h2pm : |2 * Real.pi * m / h| ≤ 2 * Real.pi / h := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, abs_of_pos hh]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hm) hh.le
    have hp_c3 : C3BoundAt (pDens z d) x
        (4 * Mp / (d + ‖x - z‖) ^ 2) (8 * Mp / (d + ‖x - z‖) ^ 3) (16 * Mp / (d + ‖x - z‖) ^ 4) (32 * Mp / (d + ‖x - z‖) ^ 5) := by
      by_cases hgt : d < ‖x - z‖
      · have hopen : IsOpen {u : ℂ | d < ‖u - z‖} :=
          isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
        have hf : pDens z d =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (hopen.mem_nhds hgt) fun u hu => pDens_zero_of_ge hd (show d < ‖u - z‖ from hu).le
        have h1x : dx (pDens z d) =ᶠ[𝓝 x] 0 := hf.eventually_nhds.mono fun w hw => dx_zero_of_ev_zero hw
        have h1y : dy (pDens z d) =ᶠ[𝓝 x] 0 := hf.eventually_nhds.mono fun w hw => dy_zero_of_ev_zero hw
        have h2xx : dx (dx (pDens z d)) =ᶠ[𝓝 x] 0 := h1x.eventually_nhds.mono fun w hw => dx_zero_of_ev_zero hw
        have h2xy : dx (dy (pDens z d)) =ᶠ[𝓝 x] 0 := h1y.eventually_nhds.mono fun w hw => dx_zero_of_ev_zero hw
        have h2yx : dy (dx (pDens z d)) =ᶠ[𝓝 x] 0 := h1x.eventually_nhds.mono fun w hw => dy_zero_of_ev_zero hw
        have h2yy : dy (dy (pDens z d)) =ᶠ[𝓝 x] 0 := h1y.eventually_nhds.mono fun w hw => dy_zero_of_ev_zero hw
        dsimp only [C3BoundAt]
        rw [hf.self_of_nhds, h1x.self_of_nhds, h1y.self_of_nhds,
            h2xx.self_of_nhds, h2xy.self_of_nhds, h2yx.self_of_nhds, h2yy.self_of_nhds,
            dx_zero_of_ev_zero h2xx, dx_zero_of_ev_zero h2xy, dx_zero_of_ev_zero h2yx, dx_zero_of_ev_zero h2yy,
            dy_zero_of_ev_zero h2xx, dy_zero_of_ev_zero h2xy, dy_zero_of_ev_zero h2yx, dy_zero_of_ev_zero h2yy]
        simp only [Pi.zero_apply, abs_zero]; have hmp : 0 ≤ Mp := by linarith only [hMp1]
        refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, by positivity,
          by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩
      · have hle : ‖x - z‖ ≤ d := not_lt.mp hgt
        have hrx_le : d + ‖x - z‖ ≤ 2 * d := by linarith only [hle]
        have hpeq : pDens z d = fun u => d⁻¹ ^ 2 * phiAnn (d⁻¹ • u + (-z / (d : ℂ))) := funext fun u => by
          dsimp [pDens]
          rw [show (u - z) / (d : ℂ) = ((d⁻¹ : ℝ) : ℂ) * u + -z / (d : ℂ) by
            rw [Complex.ofReal_inv]; field_simp [Complex.ofReal_ne_zero.mpr hd.ne']; ring]; ring
        have hφ_cd : ContDiff ℝ smTop (fun u : ℂ => phiAnn (d⁻¹ • u + (-z / (d : ℂ)))) :=
          contDiff_phiAnn.comp (((contDiff_const (c := d⁻¹)).smul contDiff_id).add contDiff_const)
        have h0 := c3Bound_const_mul hφ_cd (d⁻¹ ^ 2)
          (c3Bound_affine_comp contDiff_phiAnn (inv_nonneg.mpr hd.le) (-z / (d : ℂ)) x (hMp _))
        rw [← hpeq] at h0
        have hk : ∀ k : ℕ, |d⁻¹ ^ 2| * (d⁻¹ ^ k * Mp) ≤ 2 ^ (k + 2) * Mp / (d + ‖x - z‖) ^ (k + 2) := fun k => by
          rw [abs_of_pos (by positivity)]
          have hpow : (d + ‖x - z‖) ^ (k + 2) ≤ 2 ^ (k + 2) * d ^ (k + 2) := by
            calc _ ≤ (2 * d) ^ (k + 2) := pow_le_pow_left₀ hrx_pos.le hrx_le _
              _ = 2 ^ (k + 2) * d ^ (k + 2) := mul_pow _ _ _
          have heq : d⁻¹ ^ 2 * (d⁻¹ ^ k * Mp) = Mp / d ^ (k + 2) := by
            rw [inv_pow, inv_pow, ← mul_assoc, ← mul_inv, ← pow_add, add_comm 2 k, div_eq_mul_inv, mul_comm]
          rw [heq, div_le_div_iff₀ (pow_pos hd _) (pow_pos hrx_pos _)]
          have hmp : 0 ≤ Mp := by linarith only [hMp1]
          calc Mp * (d + ‖x - z‖) ^ (k + 2) ≤ Mp * (2 ^ (k + 2) * d ^ (k + 2)) := mul_le_mul_of_nonneg_left hpow hmp
            _ = 2 ^ (k + 2) * Mp * d ^ (k + 2) := by ring
        have k0 := hk 0; rw [pow_zero, one_mul, zero_add, show (2 : ℝ) ^ 2 = 4 by norm_num] at k0
        have k1 := hk 1; rw [pow_one, show (1 + 2 : ℕ) = 3 by rfl, show (2 : ℝ) ^ 3 = 8 by norm_num] at k1
        have k2 := hk 2; rw [show (2 + 2 : ℕ) = 4 by rfl, show (2 : ℝ) ^ 4 = 16 by norm_num] at k2
        have k3 := hk 3; rw [show (3 + 2 : ℕ) = 5 by rfl, show (2 : ℝ) ^ 5 = 32 by norm_num] at k3
        exact ⟨h0.1.trans k0, h0.2.1.trans k1, h0.2.2.1.trans k1,
          h0.2.2.2.1.trans k2, h0.2.2.2.2.1.trans k2, h0.2.2.2.2.2.1.trans k2, h0.2.2.2.2.2.2.1.trans k2,
          h0.2.2.2.2.2.2.2.1.trans k3, h0.2.2.2.2.2.2.2.2.1.trans k3, h0.2.2.2.2.2.2.2.2.2.1.trans k3, h0.2.2.2.2.2.2.2.2.2.2.1.trans k3,
          h0.2.2.2.2.2.2.2.2.2.2.2.1.trans k3, h0.2.2.2.2.2.2.2.2.2.2.2.2.1.trans k3, h0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans k3, h0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans k3⟩
    have hxi_c3 : C3BoundAt (xiDens z_far r_far) x
        (66 ^ 2 * Mxi / (d + ‖x - z‖) ^ 2) (66 ^ 3 * Mxi / (d + ‖x - z‖) ^ 3)
        (66 ^ 4 * Mxi / (d + ‖x - z‖) ^ 4) (66 ^ 5 * Mxi / (d + ‖x - z‖) ^ 5) := by
      by_cases hgt : r_far < ‖x - z_far‖
      · have hopen : IsOpen {u : ℂ | r_far < ‖u - z_far‖} :=
          isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
        have hf : xiDens z_far r_far =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (hopen.mem_nhds hgt) fun u hu => xiDens_zero_of_ge hr (show r_far < ‖u - z_far‖ from hu).le
        have h1x : dx (xiDens z_far r_far) =ᶠ[𝓝 x] 0 := hf.eventually_nhds.mono fun w hw => dx_zero_of_ev_zero hw
        have h1y : dy (xiDens z_far r_far) =ᶠ[𝓝 x] 0 := hf.eventually_nhds.mono fun w hw => dy_zero_of_ev_zero hw
        have h2xx : dx (dx (xiDens z_far r_far)) =ᶠ[𝓝 x] 0 := h1x.eventually_nhds.mono fun w hw => dx_zero_of_ev_zero hw
        have h2xy : dx (dy (xiDens z_far r_far)) =ᶠ[𝓝 x] 0 := h1y.eventually_nhds.mono fun w hw => dx_zero_of_ev_zero hw
        have h2yx : dy (dx (xiDens z_far r_far)) =ᶠ[𝓝 x] 0 := h1x.eventually_nhds.mono fun w hw => dy_zero_of_ev_zero hw
        have h2yy : dy (dy (xiDens z_far r_far)) =ᶠ[𝓝 x] 0 := h1y.eventually_nhds.mono fun w hw => dy_zero_of_ev_zero hw
        dsimp only [C3BoundAt]
        rw [hf.self_of_nhds, h1x.self_of_nhds, h1y.self_of_nhds,
            h2xx.self_of_nhds, h2xy.self_of_nhds, h2yx.self_of_nhds, h2yy.self_of_nhds,
            dx_zero_of_ev_zero h2xx, dx_zero_of_ev_zero h2xy, dx_zero_of_ev_zero h2yx, dx_zero_of_ev_zero h2yy,
            dy_zero_of_ev_zero h2xx, dy_zero_of_ev_zero h2xy, dy_zero_of_ev_zero h2yx, dy_zero_of_ev_zero h2yy]
        simp only [Pi.zero_apply, abs_zero]; have hmx : 0 ≤ Mxi := by linarith only [hMxi1]
        refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, by positivity,
          by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩
      · have hle : ‖x - z_far‖ ≤ r_far := not_lt.mp hgt
        have hrx_le : d + ‖x - z‖ ≤ 66 * r_far := by
          have ht : ‖x - z‖ ≤ ‖x - z_far‖ + ‖z_far - z‖ := by
            calc ‖x - z‖ = ‖(x - z_far) + (z_far - z)‖ := by congr 1; ring
              _ ≤ _ := norm_add_le _ _
          linarith only [ht, hle, hzf_hi, hdr, hr]
        have hxieq : xiDens z_far r_far = fun u => r_far⁻¹ ^ 2 * phiDisc (r_far⁻¹ • u + (-z_far / (r_far : ℂ))) := funext fun u => by
          dsimp [xiDens]
          rw [show (u - z_far) / (r_far : ℂ) = ((r_far⁻¹ : ℝ) : ℂ) * u + -z_far / (r_far : ℂ) by
            rw [Complex.ofReal_inv]; field_simp [Complex.ofReal_ne_zero.mpr hr.ne']; ring]; ring
        have hφ_cd : ContDiff ℝ smTop (fun u : ℂ => phiDisc (r_far⁻¹ • u + (-z_far / (r_far : ℂ)))) :=
          contDiff_phiDisc.comp (((contDiff_const (c := r_far⁻¹)).smul contDiff_id).add contDiff_const)
        have h0 := c3Bound_const_mul hφ_cd (r_far⁻¹ ^ 2)
          (c3Bound_affine_comp contDiff_phiDisc (inv_nonneg.mpr hr.le) (-z_far / (r_far : ℂ)) x (hMxi _))
        rw [← hxieq] at h0
        have hk : ∀ k : ℕ, |r_far⁻¹ ^ 2| * (r_far⁻¹ ^ k * Mxi) ≤ 66 ^ (k + 2) * Mxi / (d + ‖x - z‖) ^ (k + 2) := fun k => by
          rw [abs_of_pos (by positivity)]
          have hpow : (d + ‖x - z‖) ^ (k + 2) ≤ 66 ^ (k + 2) * r_far ^ (k + 2) := by
            calc _ ≤ (66 * r_far) ^ (k + 2) := pow_le_pow_left₀ hrx_pos.le hrx_le _
              _ = 66 ^ (k + 2) * r_far ^ (k + 2) := mul_pow _ _ _
          have heq : r_far⁻¹ ^ 2 * (r_far⁻¹ ^ k * Mxi) = Mxi / r_far ^ (k + 2) := by
            rw [inv_pow, inv_pow, ← mul_assoc, ← mul_inv, ← pow_add, add_comm 2 k, div_eq_mul_inv, mul_comm]
          rw [heq, div_le_div_iff₀ (pow_pos hr _) (pow_pos hrx_pos _)]
          have hmx : 0 ≤ Mxi := by linarith only [hMxi1]
          calc Mxi * (d + ‖x - z‖) ^ (k + 2) ≤ Mxi * (66 ^ (k + 2) * r_far ^ (k + 2)) := mul_le_mul_of_nonneg_left hpow hmx
            _ = 66 ^ (k + 2) * Mxi * r_far ^ (k + 2) := by ring
        have k0 := hk 0; rw [pow_zero, one_mul, zero_add] at k0
        have k1 := hk 1; rw [pow_one] at k1
        have k2 := hk 2; have k3 := hk 3
        exact ⟨h0.1.trans k0, h0.2.1.trans k1, h0.2.2.1.trans k1,
          h0.2.2.2.1.trans k2, h0.2.2.2.2.1.trans k2, h0.2.2.2.2.2.1.trans k2, h0.2.2.2.2.2.2.1.trans k2,
          h0.2.2.2.2.2.2.2.1.trans k3, h0.2.2.2.2.2.2.2.2.1.trans k3, h0.2.2.2.2.2.2.2.2.2.1.trans k3, h0.2.2.2.2.2.2.2.2.2.2.1.trans k3,
          h0.2.2.2.2.2.2.2.2.2.2.2.1.trans k3, h0.2.2.2.2.2.2.2.2.2.2.2.2.1.trans k3, h0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans k3, h0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans k3⟩
    have hdiff_cd : ContDiff ℝ smTop (fun u => xiDens z_far r_far u + (-1) * pDens z d u) :=
      (contDiff_xiDens z_far r_far).add (contDiff_const.mul (contDiff_pDens z d))
    have hdiff_c3 := c3Bound_add (contDiff_xiDens z_far r_far) (contDiff_const.mul (contDiff_pDens z d))
      hxi_c3 (c3Bound_const_mul (contDiff_pDens z d) (-1) hp_c3)
    have hJm1_eq : (fun u => jTarget z d z_far r_far h m u - 1) =
        fun u => (2 * Real.pi * m / h) * (xiDens z_far r_far u + (-1) * pDens z d u) :=
      funext fun u => by dsimp [jTarget]; ring
    have hJm1_c3 := c3Bound_const_mul hdiff_cd (2 * Real.pi * m / h) hdiff_c3
    rw [← hJm1_eq] at hJm1_c3
    have hdxJ : dx (jTarget z d z_far r_far h m) = dx (fun u => jTarget z d z_far r_far h m u - 1) :=
      funext fun u => by dsimp [dx]; exact (deriv_sub_const 1).symm
    have hdyJ : dy (jTarget z d z_far r_far h m) = dy (fun u => jTarget z d z_far r_far h m u - 1) :=
      funext fun u => by dsimp [dy]; exact (deriv_sub_const 1).symm
    have hCJ_ge : 2 * Real.pi * (16 * Mp + 66 ^ 4 * Mxi) ≤ C_J := le_max_right _ _
    have hmp : 0 ≤ Mp := by linarith only [hMp1]
    have hmx : 0 ≤ Mxi := by linarith only [hMxi1]
    have hb0 : |2 * Real.pi * m / h| * (66 ^ 2 * Mxi / (d + ‖x - z‖) ^ 2 + |-1| * (4 * Mp / (d + ‖x - z‖) ^ 2)) ≤
        C_J * (1 / (h * (d + ‖x - z‖) ^ 2)) := by
      rw [abs_neg, abs_one, one_mul, ← add_div]
      calc _ ≤ (2 * Real.pi / h) * ((16 * Mp + 66 ^ 4 * Mxi) / (d + ‖x - z‖) ^ 2) :=
            mul_le_mul h2pm (div_le_div_of_nonneg_right (by nlinarith only [hmp, hmx]) (by positivity)) (by positivity) (by positivity)
        _ = (2 * Real.pi * (16 * Mp + 66 ^ 4 * Mxi)) * (1 / (h * (d + ‖x - z‖) ^ 2)) := by
            field_simp [hh.ne', hrx_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hCJ_ge (by positivity)
    have hb1 : |2 * Real.pi * m / h| * (66 ^ 3 * Mxi / (d + ‖x - z‖) ^ 3 + |-1| * (8 * Mp / (d + ‖x - z‖) ^ 3)) ≤
        C_J * (1 / (h * (d + ‖x - z‖) ^ 2)) / (d + ‖x - z‖) := by
      rw [abs_neg, abs_one, one_mul, ← add_div]
      calc _ ≤ (2 * Real.pi / h) * ((16 * Mp + 66 ^ 4 * Mxi) / (d + ‖x - z‖) ^ 3) :=
            mul_le_mul h2pm (div_le_div_of_nonneg_right (by nlinarith only [hmp, hmx]) (by positivity)) (by positivity) (by positivity)
        _ = (2 * Real.pi * (16 * Mp + 66 ^ 4 * Mxi)) * (1 / (h * (d + ‖x - z‖) ^ 2)) / (d + ‖x - z‖) := by
            field_simp [hh.ne', hrx_pos.ne']
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCJ_ge (by positivity)) hrx_pos.le
    have hb2 : |2 * Real.pi * m / h| * (66 ^ 4 * Mxi / (d + ‖x - z‖) ^ 4 + |-1| * (16 * Mp / (d + ‖x - z‖) ^ 4)) ≤
        C_J * (1 / (h * (d + ‖x - z‖) ^ 2)) / (d + ‖x - z‖) ^ 2 := by
      rw [abs_neg, abs_one, one_mul, ← add_div]
      calc _ ≤ (2 * Real.pi / h) * ((16 * Mp + 66 ^ 4 * Mxi) / (d + ‖x - z‖) ^ 4) :=
            mul_le_mul h2pm (div_le_div_of_nonneg_right (by nlinarith only [hmp, hmx]) (by positivity)) (by positivity) (by positivity)
        _ = (2 * Real.pi * (16 * Mp + 66 ^ 4 * Mxi)) * (1 / (h * (d + ‖x - z‖) ^ 2)) / (d + ‖x - z‖) ^ 2 := by
            field_simp [hh.ne', hrx_pos.ne']
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCJ_ge (by positivity)) (pow_nonneg hrx_pos.le 2)
    rw [hdxJ, hdyJ]
    exact ⟨hJm1_c3.1.trans hb0, hJm1_c3.2.1.trans hb1, hJm1_c3.2.2.1.trans hb1,
      hJm1_c3.2.2.2.1.trans hb2, hJm1_c3.2.2.2.2.1.trans hb2, hJm1_c3.2.2.2.2.2.1.trans hb2, hJm1_c3.2.2.2.2.2.2.1.trans hb2⟩
  exact ⟨hW1_cd, hW2_cd, hJ_cd, hdiv, hzero_in, hzero_out, hW_bd, hJ_bd⟩

end GeoSampleMI1
