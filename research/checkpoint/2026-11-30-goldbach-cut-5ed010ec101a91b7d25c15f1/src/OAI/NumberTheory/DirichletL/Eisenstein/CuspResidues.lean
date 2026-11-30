import OAI.NumberTheory.DirichletL.Eisenstein.SeedHeight
import Mathlib

namespace GoldbachResolventProjection

open Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The scaled resolvents of a self-adjoint operator converge strongly to the
negative projection onto its kernel whenever the scaled operator norms stay
bounded. The argument uses density of the range in the orthogonal complement. -/
theorem tendsto_scaled_resolvent_apply {ι : Type*} (l : Filter ι)
    (a : E →L[ℂ] E) (ha : a.adjoint = a)
    (z : ι → ℂ) (hz : Tendsto z l (𝓝 0)) (b : ι → E →L[ℂ] E)
    (hInverse : ∀ᶠ t in l, ∀ y, b t (a y - z t • y) = y)
    (C : ℝ) (hC : 0 ≤ C) (hBound : ∀ᶠ t in l, ‖z t • b t‖ ≤ C) (x : E) :
    Tendsto (fun t => z t • b t x) l (𝓝 (-(a.ker.starProjection x))) := by
  let p := a.ker.starProjection x
  let cross (t : ι) : E →L[ℂ] E := z t • b t
  have hp : a p = 0 := a.ker.starProjection_apply_mem x
  have hClosure : x - p ∈ closure (Set.range a) := by
    have hOrthogonal := a.ker.sub_starProjection_mem_orthogonal x
    rw [a.orthogonal_ker, ha] at hOrthogonal
    change x - p ∈ (a.range.topologicalClosure : Set E) at hOrthogonal
    rw [Submodule.topologicalClosure_coe] at hOrthogonal
    exact hOrthogonal
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y, ⟨w, rfl⟩, hClose⟩ := Metric.mem_closure_iff.mp hClosure
    (ε / (2 * (C + 1))) (by positivity)
  have hApprox : ‖(x - p) - a w‖ < ε / (2 * (C + 1)) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hClose
  have hSmall : Tendsto (fun t => ‖z t‖ * ((1 + C) * ‖w‖)) l (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using hz.norm.mul_const ((1 + C) * ‖w‖)
  have hEventually : ∀ᶠ t in l, ‖z t‖ * ((1 + C) * ‖w‖) < ε / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hSmall (ε / 2) (by positivity)] with t ht
    simpa only [dist_zero_right, Real.norm_of_nonneg (by positivity :
      0 ≤ ‖z t‖ * ((1 + C) * ‖w‖))] using ht
  filter_upwards [hInverse, hBound, hEventually] with t hInv hNorm hSmallT
  have hOnKernel : cross t p = -p := by
    have h := hInv p
    rw [hp, zero_sub, map_neg, map_smul] at h
    exact neg_eq_iff_eq_neg.mp h
  have hOnRange : cross t (a w) = z t • (w + cross t w) := by
    have h := hInv w
    rw [map_sub, map_smul] at h
    have hw : b t (a w) = w + cross t w := sub_eq_iff_eq_add.mp h
    change z t • b t (a w) = _
    rw [hw]
  have hLeft : ‖cross t ((x - p) - a w)‖ < ε / 2 := by
    calc
      _ ≤ C * ‖(x - p) - a w‖ := (cross t).le_of_opNorm_le hNorm _
      _ ≤ (C + 1) * ‖(x - p) - a w‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < (C + 1) * (ε / (2 * (C + 1))) := mul_lt_mul_of_pos_left hApprox (by positivity)
      _ = _ := by field_simp
  have hRight : ‖cross t (a w)‖ < ε / 2 := by
    rw [hOnRange, norm_smul]
    calc
      _ ≤ ‖z t‖ * (‖w‖ + ‖cross t w‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ ≤ ‖z t‖ * (‖w‖ + C * ‖w‖) :=
        mul_le_mul_of_nonneg_left (add_le_add_right ((cross t).le_of_opNorm_le hNorm _) _) (norm_nonneg _)
      _ = ‖z t‖ * ((1 + C) * ‖w‖) := by ring
      _ < _ := hSmallT
  have hSplit : cross t x - (-p) = cross t ((x - p) - a w) + cross t (a w) := by
    rw [← map_add, sub_add_cancel, map_sub, hOnKernel]
  change dist (cross t x) (-p) < ε
  rw [dist_eq_norm, hSplit]
  exact (norm_add_le _ _).trans_lt (by linarith only [hLeft, hRight])

/-- The imaginary part of the quadratic form bounds a self-adjoint
operator shifted by a nonreal scalar from below. -/
theorem abs_im_mul_norm_le (a : E →L[ℂ] E) (ha : a.adjoint = a) (z : ℂ) (y : E) :
    |z.im| * ‖y‖ ≤ ‖a y - z • y‖ := by
  by_cases hy : y = 0
  · simp [hy]
  have hyNorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hAdjoint := a.adjoint_inner_left y y
  rw [ha] at hAdjoint
  have hSymmetric := inner_conj_symm (𝕜 := ℂ) (a y) y
  rw [hAdjoint] at hSymmetric
  have hReal : (⟪y, a y⟫_ℂ).im = 0 := by
    have h := congrArg Complex.im hSymmetric
    change -(⟪y, a y⟫_ℂ).im = (⟪y, a y⟫_ℂ).im at h
    linarith only [h]
  have hSelf : ⟪y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
  have hIm : (⟪y, a y - z • y⟫_ℂ).im = -(z.im * ‖y‖ ^ 2) := by
    simp only [inner_sub_right, inner_smul_right, hSelf, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, hReal, mul_zero, zero_add, zero_sub]
  have hNorm := (Complex.abs_im_le_norm ⟪y, a y - z • y⟫_ℂ).trans
    (norm_inner_le_norm (𝕜 := ℂ) y (a y - z • y))
  rw [hIm, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖y‖)] at hNorm
  apply (mul_le_mul_iff_left₀ hyNorm).mp
  calc
    (|z.im| * ‖y‖) * ‖y‖ = |z.im| * ‖y‖ ^ 2 := by ring
    _ ≤ ‖y‖ * ‖a y - z • y‖ := hNorm
    _ = _ := mul_comm _ _

/-- The nontangential limit also holds for convergent input vectors, as in
the inhomogeneous Eisenstein resolvent equation. -/
theorem tendsto_scaled_resolvent_apply_of_nontangential {ι : Type*} (l : Filter ι)
    (a : E →L[ℂ] E) (ha : a.adjoint = a)
    (z : ι → ℂ) (hz : Tendsto z l (𝓝 0)) (b : ι → E →L[ℂ] E)
    (hLeft : ∀ᶠ t in l, ∀ y, b t (a y - z t • y) = y)
    (hRight : ∀ᶠ t in l, ∀ y, a (b t y) - z t • b t y = y)
    (C : ℝ) (hC : 0 ≤ C)
    (hApproach : ∀ᶠ t in l, ‖z t‖ ≤ C * |(z t).im|)
    (x : ι → E) (x₀ : E) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun t => z t • b t (x t)) l (𝓝 (-(a.ker.starProjection x₀))) := by
  have hBound : ∀ᶠ t in l, ‖z t • b t‖ ≤ C := by
    filter_upwards [hRight, hApproach] with t hInverse hCone
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro y
    have hLower := abs_im_mul_norm_le a ha (z t) (b t y)
    rw [hInverse] at hLower
    change ‖z t • b t y‖ ≤ C * ‖y‖
    rw [norm_smul]
    calc
      _ ≤ (C * |(z t).im|) * ‖b t y‖ := mul_le_mul_of_nonneg_right hCone (norm_nonneg _)
      _ = C * (|(z t).im| * ‖b t y‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLower hC
  have hFixed := tendsto_scaled_resolvent_apply l a ha z hz b hLeft C hC hBound x₀
  have hDisplacement : Tendsto (fun t => C * ‖x t - x₀‖) l (𝓝 0) := by
    have hConst : Tendsto (fun _ : ι => x₀) l (𝓝 x₀) := tendsto_const_nhds
    simpa only [sub_self, norm_zero, mul_zero] using (hx.sub hConst).norm.const_mul C
  have hError : Tendsto (fun t => z t • b t (x t - x₀)) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hBound, Metric.tendsto_nhds.mp hDisplacement ε hε] with t hBt ht
    rw [dist_zero_right] at ht ⊢
    have h := (z t • b t).le_of_opNorm_le hBt (x t - x₀)
    exact h.trans_lt (by simpa only [Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))] using ht)
  have hLimit := hFixed.add hError
  rw [add_zero] at hLimit
  convert hLimit using 1
  ext t
  rw [map_sub, smul_sub]
  abel

/-- A residue formula for pencils of the form `1 - (w + 1) G`, with a
self-adjoint mass operator `G` and a nontangential parameter. -/
theorem tendsto_mass_pencil_residue {ι : Type*} (l : Filter ι)
    (G : E →L[ℂ] E) (hG : G.adjoint = G) (d : ℝ) (hd : (d : ℂ) + 1 ≠ 0)
    (w : ι → ℂ) (hw : ∀ᶠ t in l, w t + 1 ≠ 0) (b : ι → E →L[ℂ] E)
    (hLeft : ∀ᶠ t in l, ∀ y, b t (y - (w t + 1) • G y) = y)
    (hRight : ∀ᶠ t in l, ∀ y, b t y - (w t + 1) • G (b t y) = y)
    (hShift : Tendsto (fun t => (w t - (d : ℂ)) / (w t + 1)) l (𝓝 0))
    (C : ℝ) (hC : 0 ≤ C)
    (hCone : ∀ᶠ t in l, ‖(w t - (d : ℂ)) / (w t + 1)‖ ≤
      C * |((w t - (d : ℂ)) / (w t + 1)).im|)
    (x : ι → E) (x₀ : E) (hx : Tendsto x l (𝓝 x₀)) :
    let A : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - ((d : ℂ) + 1) • G
    Tendsto (fun t => (w t - (d : ℂ)) • b t (x t)) l
      (𝓝 (-(((d : ℂ) + 1) • A.ker.starProjection x₀))) := by
  intro A
  let k := (d : ℂ) + 1
  let z (t : ι) := (w t - (d : ℂ)) / (w t + 1)
  let u (t : ι) := (w t + 1) / k
  let inverse (t : ι) : E →L[ℂ] E := u t • b t
  have ha : A.adjoint = A := by
    dsimp only [A]
    rw [map_sub, map_smulₛₗ, ContinuousLinearMap.adjoint_id, hG]
    simp
  have hScaled (t : ι) (ht : w t + 1 ≠ 0) (y : E) :
      u t • (A y - z t • y) = y - (w t + 1) • G y := by
    have hScalar : u t * (1 - z t) = 1 := by
      dsimp [u, z, k]
      field_simp [hd, ht]
      ring
    have hk : u t * k = w t + 1 := div_mul_cancel₀ _ hd
    calc
      _ = (u t * (1 - z t)) • y - (u t * k) • G y := by
        change u t • (y - k • G y - z t • y) = _
        module
      _ = _ := by rw [hScalar, hk, one_smul]
  have hLeft' : ∀ᶠ t in l, ∀ y, inverse t (A y - z t • y) = y := by
    filter_upwards [hw, hLeft] with t ht hInv
    intro y
    change u t • b t (A y - z t • y) = y
    rw [← map_smul, hScaled t ht]
    exact hInv y
  have hRight' : ∀ᶠ t in l, ∀ y, A (inverse t y) - z t • inverse t y = y := by
    filter_upwards [hw, hRight] with t ht hInv
    intro y
    change A (u t • b t y) - z t • u t • b t y = y
    rw [map_smul, smul_comm (z t) (u t), ← smul_sub, hScaled t ht]
    exact hInv y
  have hLimit := tendsto_scaled_resolvent_apply_of_nontangential l A ha z hShift inverse
    hLeft' hRight' C hC hCone x x₀ hx
  have hConst : Tendsto (fun _ : ι => k) l (𝓝 k) := tendsto_const_nhds
  have hLimit' := hConst.smul hLimit
  rw [smul_neg] at hLimit'
  have hEq : (fun t => k • z t • inverse t (x t)) =ᶠ[l]
      (fun t => (w t - (d : ℂ)) • b t (x t)) := by
    filter_upwards [hw] with t ht
    change k • (z t • u t • b t (x t)) = (w t - (d : ℂ)) • b t (x t)
    rw [smul_smul, smul_smul]
    have hFactor : (k * z t) * u t = w t - (d : ℂ) := by
      dsimp [u, z, k]
      field_simp [hd, ht]
    rw [hFactor]
  simpa only [k] using hLimit'.congr' hEq

end GoldbachResolventProjection

namespace GoldbachResolventProjection

open Filter
open scoped Topology

noncomputable def thetaRay (u : ℂ) (t : ℝ) : ℂ := (4 / 3 : ℂ) + (t : ℂ) * u

noncomputable def thetaRaySpectral (u : ℂ) (t : ℝ) : ℂ := thetaRay u t * (2 - thetaRay u t)

theorem thetaRay_re (u : ℂ) (t : ℝ) : (thetaRay u t).re = 4 / 3 + t * u.re := by
  unfold thetaRay
  norm_num [Complex.add_re, Complex.mul_re, Complex.div_re]

theorem thetaRay_im (u : ℂ) (t : ℝ) : (thetaRay u t).im = t * u.im := by
  unfold thetaRay
  norm_num [Complex.add_im, Complex.mul_im, Complex.div_im]

theorem thetaRay_in_upper_region {u : ℂ} {t : ℝ} (huRe : 0 < u.re) (huIm : 0 < u.im)
    (ht : 0 < t) : (4 / 3 : ℝ) < (thetaRay u t).re ∧ 0 < (thetaRay u t).im := by
  rw [thetaRay_re, thetaRay_im]
  exact ⟨lt_add_of_pos_right _ (mul_pos ht huRe), mul_pos ht huIm⟩

theorem thetaRay_tendsto (u : ℂ) {l : Filter ℝ} (ht : Tendsto id l (𝓝 0)) :
    Tendsto (thetaRay u) l (𝓝 (4 / 3 : ℂ)) := by
  have hReal : Tendsto (fun t : ℝ => (t : ℂ)) l (𝓝 0) := by
    simpa only [Complex.ofReal_zero, Function.comp_def, id_eq] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp ht
  have hConst : Tendsto (fun _ : ℝ => (4 / 3 : ℂ)) l (𝓝 (4 / 3 : ℂ)) := tendsto_const_nhds
  change Tendsto (fun t : ℝ => (4 / 3 : ℂ) + (t : ℂ) * u) l (𝓝 (4 / 3 : ℂ))
  simpa only [zero_mul, add_zero] using hConst.add (hReal.mul_const u)

theorem thetaRay_tendsto_right (u : ℂ) :
    Tendsto (thetaRay u) (𝓝[>] (0 : ℝ)) (𝓝 (4 / 3 : ℂ)) := by
  have hId : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  exact thetaRay_tendsto u hId

private theorem thetaRaySpectral_tendsto (u : ℂ) {l : Filter ℝ} (ht : Tendsto id l (𝓝 0)) :
    Tendsto (thetaRaySpectral u) l (𝓝 (8 / 9 : ℂ)) := by
  have hRay := thetaRay_tendsto u ht
  have hTwo : Tendsto (fun _ : ℝ => (2 : ℂ)) l (𝓝 (2 : ℂ)) := tendsto_const_nhds
  change Tendsto (fun t => thetaRay u t * (2 - thetaRay u t)) l (𝓝 (8 / 9 : ℂ))
  simpa only [show (4 / 3 : ℂ) * (2 - 4 / 3) = 8 / 9 by norm_num] using
    hRay.mul (hTwo.sub hRay)

private theorem thetaRaySpectral_sub_center (u : ℂ) (t : ℝ) :
    thetaRaySpectral u t - (8 / 9 : ℂ) =
      -(thetaRay u t - (4 / 3 : ℂ)) * (thetaRay u t - (2 / 3 : ℂ)) := by
  unfold thetaRaySpectral
  ring

private theorem exists_nontangential_bound_of_real_factor {l : Filter ℝ}
    (f : ℝ → ℂ) (c : ℂ) (hf : Tendsto f l (𝓝 c)) (hc : c.im ≠ 0) :
    ∃ C > 0, ∀ᶠ (t : ℝ) in l, ‖(t : ℂ) * f t‖ ≤ C * |((t : ℂ) * f t).im| := by
  let C := 2 * (‖c‖ + 1) / |c.im|
  have hAbs : 0 < |c.im| := abs_pos.mpr hc
  have hC : 0 < C := by dsimp [C]; positivity
  have hImag : Tendsto (fun t => |(f t).im|) l (𝓝 |c.im|) := by
    exact ((continuous_abs.comp Complex.continuous_im).tendsto c).comp hf
  refine ⟨C, hC, ?_⟩
  filter_upwards [(tendsto_order.1 hf.norm).2 (‖c‖ + 1) (lt_add_one _),
    (tendsto_order.1 hImag).1 (|c.im| / 2) (by linarith only [hAbs])] with t hNorm hLower
  have hNorm' : ‖f t‖ ≤ C * |(f t).im| := by
    calc
      _ ≤ ‖c‖ + 1 := hNorm.le
      _ = C * (|c.im| / 2) := by dsimp only [C]; field_simp [hAbs.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hLower.le hC.le
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul]
  calc
    _ ≤ |t| * (C * |(f t).im|) := mul_le_mul_of_nonneg_left hNorm' (abs_nonneg t)
    _ = _ := by ring

private theorem thetaRayShift_eventually_nontangential {l : Filter ℝ} (ht : Tendsto id l (𝓝 0))
    (u : ℂ) (hu : u.im ≠ 0) :
    ∃ C > 0, ∀ᶠ t in l, ‖(thetaRaySpectral u t - (8 / 9 : ℂ)) / (thetaRaySpectral u t + 1)‖ ≤
      C * |((thetaRaySpectral u t - (8 / 9 : ℂ)) / (thetaRaySpectral u t + 1)).im| := by
  let f (t : ℝ) := -(u * (thetaRay u t - (2 / 3 : ℂ))) / (thetaRaySpectral u t + 1)
  let c := -(6 / 17 : ℂ) * u
  have hDen := (thetaRaySpectral_tendsto u ht).add_const (1 : ℂ)
  have hNum := ((thetaRay_tendsto u ht).sub_const (2 / 3 : ℂ)).const_mul u |>.neg
  have hf : Tendsto f l (𝓝 c) := by
    have h := hNum.div hDen (by norm_num : (8 / 9 : ℂ) + 1 ≠ 0)
    convert h using 2
    dsimp only [c]
    ring
  have hc : c.im ≠ 0 := by
    change (-(6 / 17 : ℂ) * u).im ≠ 0
    have h : (-(6 / 17 : ℂ) * u).im = -(6 / 17 : ℝ) * u.im := by
      norm_num [Complex.mul_im, Complex.div_re, Complex.div_im]
    rw [h]
    exact mul_ne_zero (by norm_num) hu
  obtain ⟨C, hC, hBound⟩ := exists_nontangential_bound_of_real_factor f c hf hc
  refine ⟨C, hC, hBound.mono (fun t h => ?_)⟩
  have hEq : (thetaRaySpectral u t - (8 / 9 : ℂ)) / (thetaRaySpectral u t + 1) = (t : ℂ) * f t := by
    rw [thetaRaySpectral_sub_center, show thetaRay u t - (4 / 3 : ℂ) = (t : ℂ) * u by
      unfold thetaRay
      ring]
    dsimp only [f]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  simpa only [hEq] using h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The cubic theta normalization on any nonreal straight path. The two
inverse identities concern only the path and the inputs may vary along it. -/
theorem tendsto_theta_residue_along_ray {l : Filter ℝ} (ht : Tendsto id l (𝓝 0))
    (u : ℂ) (hu : u.im ≠ 0) (G : E →L[ℂ] E) (hG : G.adjoint = G)
    (b : ℝ → E →L[ℂ] E)
    (hLeft : ∀ᶠ t in l, ∀ y, b t (y - (thetaRaySpectral u t + 1) • G y) = y)
    (hRight : ∀ᶠ t in l, ∀ y, b t y - (thetaRaySpectral u t + 1) • G (b t y) = y)
    (x : ℝ → E) (x₀ : E) (hx : Tendsto x l (𝓝 x₀)) :
    let A : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - (17 / 9 : ℂ) • G
    Tendsto (fun t => (thetaRay u t - (4 / 3 : ℂ)) • b t (x t)) l
      (𝓝 ((17 / 6 : ℂ) • A.ker.starProjection x₀)) := by
  intro A
  have hS := thetaRaySpectral_tendsto u ht
  have hW := hS.add_const (1 : ℂ)
  have hw : ∀ᶠ t in l, thetaRaySpectral u t + 1 ≠ 0 :=
    hW.eventually (eventually_ne_nhds (by norm_num : (8 / 9 : ℂ) + 1 ≠ 0))
  have hShift : Tendsto (fun t => (thetaRaySpectral u t - (8 / 9 : ℂ)) /
      (thetaRaySpectral u t + 1)) l (𝓝 0) := by
    have h := (hS.sub_const (8 / 9 : ℂ)).div hW (by norm_num : (8 / 9 : ℂ) + 1 ≠ 0)
    change Tendsto (fun t => (thetaRaySpectral u t - (8 / 9 : ℂ)) /
      (thetaRaySpectral u t + 1)) l (𝓝 (_ / _)) at h
    simpa only [sub_self, zero_div] using h
  obtain ⟨C, hC, hCone⟩ := thetaRayShift_eventually_nontangential ht u hu
  have hAtCenter : ((8 / 9 : ℝ) : ℂ) = (8 / 9 : ℂ) := by norm_num
  have hScalar : ((8 / 9 : ℝ) : ℂ) + 1 = (17 / 9 : ℂ) := by norm_num
  have hMass := tendsto_mass_pencil_residue l G hG (8 / 9) (by rw [hScalar]; norm_num)
    (thetaRaySpectral u) hw b hLeft hRight (by simpa only [hAtCenter] using hShift) C hC.le
    (by simpa only [hAtCenter] using hCone) x x₀ hx
  have hMass' : Tendsto (fun t => (thetaRaySpectral u t - (8 / 9 : ℂ)) • b t (x t)) l
      (𝓝 (-((17 / 9 : ℂ) • A.ker.starProjection x₀))) := by
    simpa only [hAtCenter, show (8 / 9 : ℂ) + 1 = 17 / 9 by norm_num, A] using hMass
  let f (t : ℝ) := -(thetaRay u t - (2 / 3 : ℂ))⁻¹
  have hDen := (thetaRay_tendsto u ht).sub_const (2 / 3 : ℂ)
  have hf : Tendsto f l (𝓝 (-(3 / 2 : ℂ))) := by
    convert (hDen.inv₀ (by norm_num : (4 / 3 : ℂ) - 2 / 3 ≠ 0)).neg using 2
    norm_num
  have hLimit := hf.smul hMass'
  have hScalar' : (-(3 / 2 : ℂ)) • (-((17 / 9 : ℂ) • A.ker.starProjection x₀)) =
      (17 / 6 : ℂ) • A.ker.starProjection x₀ := by
    rw [smul_neg, smul_smul, ← neg_smul]
    norm_num
  rw [hScalar'] at hLimit
  refine hLimit.congr' ?_
  filter_upwards [hDen.eventually (eventually_ne_nhds (by norm_num : (4 / 3 : ℂ) - 2 / 3 ≠ 0))] with t htDen
  rw [smul_smul, thetaRaySpectral_sub_center]
  have hs : f t * (-(thetaRay u t - (4 / 3 : ℂ)) * (thetaRay u t - (2 / 3 : ℂ))) =
      thetaRay u t - (4 / 3 : ℂ) := by
    dsimp only [f]
    calc
      _ = (thetaRay u t - (4 / 3 : ℂ)) *
          ((thetaRay u t - (2 / 3 : ℂ))⁻¹ * (thetaRay u t - (2 / 3 : ℂ))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ htDen, mul_one]
  rw [hs]

theorem eventually_thetaRaySpectral_im_ne_zero {l : Filter ℝ} (ht : Tendsto id l (𝓝 0))
    (hNonzero : ∀ᶠ t in l, t ≠ 0) (u : ℂ) (hu : u.im ≠ 0) :
    ∀ᶠ t in l, (thetaRaySpectral u t).im ≠ 0 := by
  have hRe : Tendsto (fun t => (thetaRay u t).re) l (𝓝 (4 / 3 : ℝ)) := by
    have h := (Complex.continuous_re.tendsto (4 / 3 : ℂ)).comp (thetaRay_tendsto u ht)
    simpa only [Function.comp_def, show (4 / 3 : ℂ).re = 4 / 3 by
      norm_num [Complex.div_re]] using h
  filter_upwards [hNonzero, hRe.eventually (eventually_ne_nhds (by norm_num : (4 / 3 : ℝ) ≠ 1))]
    with t htNe hReNe
  have hSpectral : (thetaRaySpectral u t).im = 2 * (1 - (thetaRay u t).re) * (thetaRay u t).im := by
    unfold thetaRaySpectral
    simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re]
    norm_num
    ring
  rw [hSpectral, thetaRay_im]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hReNe.symm)) (mul_ne_zero htNe hu)

/-- The adjoint sandwich used for the Eisenstein correction inherits the same
pointwise residue along each ray. The inverse is used only away from the center. -/
theorem tendsto_theta_sandwich_residue_along_ray {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {l : Filter ℝ} (ht : Tendsto id l (𝓝 0))
    (u : ℂ) (hu : u.im ≠ 0) (M : E →L[ℂ] H)
    (hUnit : ∀ᶠ t in l, IsUnit (ContinuousLinearMap.id ℂ E -
      (thetaRaySpectral u t + 1) • (M.adjoint.comp M)))
    (F : ℝ → H) (F₀ : H) (hF : Tendsto F l (𝓝 F₀)) :
    let A : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - (17 / 9 : ℂ) • (M.adjoint.comp M)
    Tendsto (fun t => (thetaRay u t - (4 / 3 : ℂ)) • M (Ring.inverse
      (ContinuousLinearMap.id ℂ E - (thetaRaySpectral u t + 1) • (M.adjoint.comp M))
      (M.adjoint (F t)))) l (𝓝 ((17 / 6 : ℂ) • M (A.ker.starProjection (M.adjoint F₀)))) := by
  intro A
  let G := M.adjoint.comp M
  let T (t : ℝ) : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - (thetaRaySpectral u t + 1) • G
  let b (t : ℝ) : E →L[ℂ] E := Ring.inverse (T t)
  have hG : G.adjoint = G := by simp [G]
  have hLeft : ∀ᶠ t in l, ∀ y, b t (y - (thetaRaySpectral u t + 1) • G y) = y := by
    filter_upwards [hUnit] with t h
    intro y
    exact congrArg (fun A : E →L[ℂ] E => A y) (Ring.inverse_mul_cancel (T t) h)
  have hRight : ∀ᶠ t in l, ∀ y, b t y - (thetaRaySpectral u t + 1) • G (b t y) = y := by
    filter_upwards [hUnit] with t h
    intro y
    exact congrArg (fun A : E →L[ℂ] E => A y) (Ring.mul_inverse_cancel (T t) h)
  have hMass := tendsto_theta_residue_along_ray ht u hu G hG b hLeft hRight
    (fun t => M.adjoint (F t)) (M.adjoint F₀) (M.adjoint.continuous.continuousAt.tendsto.comp hF)
  have h := M.continuous.continuousAt.tendsto.comp hMass
  simpa only [Function.comp_def, map_smul, b, T, G, A] using h

/-- The right-hand ray limit for a complex-continuous forcing term and the
nonreal invertibility criterion used in the Eisenstein construction. -/
theorem tendsto_theta_sandwich_residue_from_complex_continuity {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : ℂ) (hu : u.im ≠ 0) (M : E →L[ℂ] H)
    (hUnit : ∀ w : ℂ, w.im ≠ 0 → IsUnit (ContinuousLinearMap.id ℂ E -
      (w + 1) • (M.adjoint.comp M)))
    (F : ℂ → H) (hF : ContinuousAt F (4 / 3 : ℂ)) :
    let A : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - (17 / 9 : ℂ) • (M.adjoint.comp M)
    Tendsto (fun t => (thetaRay u t - (4 / 3 : ℂ)) • M (Ring.inverse
      (ContinuousLinearMap.id ℂ E - (thetaRaySpectral u t + 1) • (M.adjoint.comp M))
      (M.adjoint (F (thetaRay u t))))) (𝓝[>] (0 : ℝ))
      (𝓝 ((17 / 6 : ℂ) • M (A.ker.starProjection (M.adjoint (F (4 / 3)))))) := by
  intro A
  let l : Filter ℝ := 𝓝[>] (0 : ℝ)
  have hAtZero : Tendsto id l (𝓝 0) := nhdsWithin_le_nhds
  have hNonzero : ∀ᶠ t in l, t ≠ 0 := by
    have hPositive : ∀ᶠ t in l, 0 < t := self_mem_nhdsWithin
    filter_upwards [hPositive] with t ht using ne_of_gt ht
  have hIsUnit : ∀ᶠ t in l, IsUnit (ContinuousLinearMap.id ℂ E -
      (thetaRaySpectral u t + 1) • (M.adjoint.comp M)) :=
    (eventually_thetaRaySpectral_im_ne_zero hAtZero hNonzero u hu).mono
      fun t h => hUnit (thetaRaySpectral u t) h
  have hForcing : Tendsto (fun t => F (thetaRay u t)) l (𝓝 (F (4 / 3))) :=
    hF.tendsto.comp (thetaRay_tendsto u hAtZero)
  exact tendsto_theta_sandwich_residue_along_ray hAtZero u hu M hIsUnit
    (fun t => F (thetaRay u t)) _ hForcing

/-- A common ray limit equals the real boundary limit if their eventual
distance is bounded by a constant times the ray slope. -/
theorem eq_of_thin_ray_comparison {α : Type*} {l : Filter α} [NeBot l]
    (realSide : α → ℂ) (ray : ℝ → α → ℂ) (A B : ℂ)
    (hReal : Tendsto realSide l (𝓝 A)) (hRay : ∀ κ > 0, Tendsto (ray κ) l (𝓝 B))
    (C : ℝ) (hC : 0 ≤ C)
    (hCompare : ∀ κ > 0, ∀ᶠ t in l, ‖ray κ t - realSide t‖ ≤ C * κ) : B = A := by
  by_contra hNe
  let d := ‖B - A‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hNe)
  let κ := d / (2 * (C + 1))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hLimit : Tendsto (fun t => ‖ray κ t - realSide t‖) l (𝓝 d) :=
    ((hRay κ hκ).sub hReal).norm
  have hUpper : d ≤ C * κ := le_of_tendsto hLimit (hCompare κ hκ)
  have hSmall : C * κ < d := by
    dsimp only [κ]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 2 * (C + 1))).mpr
    nlinarith only [hd, mul_nonneg hC hd.le]
  exact (not_lt_of_ge hUpper) hSmall

end GoldbachResolventProjection


open Filter
open scoped Topology

namespace GbAbelRayPositiveSeries

variable {ι : Type*}

/-- A real coefficient with a nonnegative logarithmic frequency. -/
noncomputable def realTerm (a w : ι → ℝ) (x : ℝ) (i : ι) : ℝ :=
  a i * Real.exp (-(x * w i))

noncomputable def realSeries (a w : ι → ℝ) (x : ℝ) : ℝ :=
  ∑' i, realTerm a w x i

/-- The same series with an imaginary displacement from its real argument. -/
noncomputable def series (a w : ι → ℝ) (x h : ℝ) : ℂ :=
  ∑' i, (realTerm a w x i : ℂ) * Complex.exp (Complex.I * (-(h * w i) : ℝ))

theorem series_zero (a w : ι → ℝ) (x : ℝ) :
    series a w x 0 = (realSeries a w x : ℂ) := by
  simp only [series, zero_mul, neg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    realSeries]
  exact (Complex.ofReal_tsum _).symm

/-- Rewrites a positive-base Dirichlet series in the logarithmic-frequency form. -/
theorem dirichletSeries_eq (a N : ι → ℝ) (hN : ∀ i, 0 < N i) (x h : ℝ) :
    (∑' i, (a i : ℂ) * (N i : ℂ) ^ (-((1 + x : ℝ) : ℂ) - (h : ℂ) * Complex.I)) =
      series (fun i => a i / N i) (fun i => Real.log (N i)) x h := by
  unfold series realTerm
  apply tsum_congr
  intro i
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (hN i)))]
  rw [← Complex.ofReal_log (hN i).le]
  have he : (Real.log (N i) : ℂ) * (-((1 + x : ℝ) : ℂ) - (h : ℂ) * Complex.I) =
      ((-Real.log (N i) : ℝ) : ℂ) + ((-(x * Real.log (N i)) : ℝ) : ℂ) +
        Complex.I * (-(h * Real.log (N i)) : ℝ) := by
    push_cast
    ring
  rw [he, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  rw [Real.exp_neg, Real.exp_log (hN i)]
  push_cast
  rw [div_eq_mul_inv]
  ring

private theorem realTerm_nonneg {a w : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (x : ℝ) (i : ι) :
    0 ≤ realTerm a w x i :=
  mul_nonneg (ha i) (Real.exp_pos _).le

private theorem realTerm_le_half {a w : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i)
    {x : ℝ} (hx : 0 ≤ x) (i : ι) :
    realTerm a w x i ≤ realTerm a w (x / 2) i := by
  apply mul_le_mul_of_nonneg_left _ (ha i)
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hx (hw i)])

private theorem norm_term {a w : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (x h : ℝ) (i : ι) :
    ‖(realTerm a w x i : ℂ) * Complex.exp (Complex.I * (-(h * w i) : ℝ))‖ =
      realTerm a w x i := by
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (realTerm_nonneg ha x i)]

private theorem summable_term {a w : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i)
    {x : ℝ} (hx : 0 ≤ x) (h : ℝ) (hs : Summable (realTerm a w (x / 2))) :
    Summable (fun i => (realTerm a w x i : ℂ) * Complex.exp (Complex.I * (-(h * w i) : ℝ))) :=
  Summable.of_norm_bounded hs (fun i => (norm_term ha x h i).le.trans (realTerm_le_half ha hw hx i))

theorem norm_series_le_half {a w : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i)
    {x : ℝ} (hx : 0 ≤ x) (h : ℝ) (hs : Summable (realTerm a w (x / 2))) :
    ‖series a w x h‖ ≤ realSeries a w (x / 2) := by
  have hn := (summable_term ha hw hx h hs).norm
  exact (norm_tsum_le_tsum_norm hn).trans
    (hn.tsum_le_tsum (fun i => (norm_term ha x h i).le.trans (realTerm_le_half ha hw hx i)) hs)

private theorem norm_scaled_term_sub {a w : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i)
    {x : ℝ} (hx : 0 ≤ x) (h : ℝ) (i : ι) :
    ‖(x : ℂ) * ((realTerm a w x i : ℂ) * Complex.exp (Complex.I * (-(h * w i) : ℝ)) -
      (realTerm a w x i : ℂ))‖ ≤ 2 * |h| * realTerm a w (x / 2) i := by
  rw [← mul_sub_one, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg (realTerm_nonneg ha x i)]
  have hphase := @Real.norm_exp_I_mul_ofReal_sub_one_le (-(h * w i))
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (hw i)] at hphase
  have hweight : x * w i ≤ 2 * Real.exp (x / 2 * w i) := by
    nlinarith [Real.add_one_le_exp (x / 2 * w i)]
  calc
    _ ≤ x * (realTerm a w x i * (|h| * w i)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hphase (realTerm_nonneg ha x i)) hx
    _ = (x * w i) * (|h| * realTerm a w x i) := by ring
    _ ≤ 2 * Real.exp (x / 2 * w i) * (|h| * realTerm a w x i) :=
      mul_le_mul_of_nonneg_right hweight (mul_nonneg (abs_nonneg _) (realTerm_nonneg ha x i))
    _ = 2 * |h| * realTerm a w (x / 2) i := by
      unfold realTerm
      rw [show 2 * Real.exp (x / 2 * w i) * (|h| * (a i * Real.exp (-(x * w i)))) =
        2 * |h| * (a i * (Real.exp (x / 2 * w i) * Real.exp (-(x * w i)))) by ring]
      rw [← Real.exp_add, show x / 2 * w i + -(x * w i) = -(x / 2 * w i) by ring]

/-- Comparison for the unnormalized imaginary displacement. -/
theorem norm_scaled_series_sub_le {a w : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i)
    {x : ℝ} (hx : 0 ≤ x) (h : ℝ) (hs : Summable (realTerm a w (x / 2))) :
    ‖(x : ℂ) * (series a w x h - series a w x 0)‖ ≤ 2 * |h| * realSeries a w (x / 2) := by
  let g : ι → ℂ := fun i =>
    (realTerm a w x i : ℂ) * Complex.exp (Complex.I * (-(h * w i) : ℝ))
  let f : ι → ℂ := fun i => (realTerm a w x i : ℂ)
  have hg : Summable g := summable_term ha hw hx h hs
  have hf : Summable f := by
    simpa only [f, zero_mul, neg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      using summable_term ha hw hx 0 hs
  have hgf := hg.sub hf
  have hsum : (x : ℂ) * (series a w x h - series a w x 0) =
      ∑' i, (x : ℂ) * (g i - f i) := by
    rw [hgf.tsum_mul_left, hg.tsum_sub hf]
    simp only [g, f, series, zero_mul, neg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one]
  have hb := hs.mul_left (2 * |h|)
  have hm := norm_scaled_term_sub ha hw hx h
  have hn : Summable (fun i => ‖(x : ℂ) * (g i - f i)‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hb
    exact hm
  rw [hsum]
  exact (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hm hb).trans_eq (hs.tsum_mul_left _))

/-- Comparison after multiplying the displaced series by its complex distance to the pole. -/
theorem norm_ray_residue_sub_le {a w : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i)
    {x : ℝ} (hx : 0 ≤ x) (κ : ℝ) (hs : Summable (realTerm a w (x / 2))) :
    ‖((x : ℂ) + (κ * x : ℝ) * Complex.I) * series a w x (κ * x) -
      (x * realSeries a w x : ℝ)‖ ≤ 6 * |κ| * ((x / 2) * realSeries a w (x / 2)) := by
  rw [show ((x * realSeries a w x : ℝ) : ℂ) = (x : ℂ) * series a w x 0 by
    rw [series_zero, Complex.ofReal_mul]]
  have he : ((x : ℂ) + (κ * x : ℝ) * Complex.I) * series a w x (κ * x) -
      (x : ℂ) * series a w x 0 =
      (x : ℂ) * (series a w x (κ * x) - series a w x 0) +
        ((κ * x : ℝ) * Complex.I) * series a w x (κ * x) := by ring
  rw [he]
  apply (norm_add_le _ _).trans
  have hfirst := norm_scaled_series_sub_le ha hw hx (κ * x) hs
  have hsecond : ‖((κ * x : ℝ) * Complex.I) * series a w x (κ * x)‖ ≤
      |κ * x| * realSeries a w (x / 2) := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_series_le_half ha hw hx _ hs) (abs_nonneg _)
  calc
    _ ≤ 2 * |κ * x| * realSeries a w (x / 2) + |κ * x| * realSeries a w (x / 2) := by
      gcongr
    _ = _ := by rw [abs_mul, abs_of_nonneg hx]; ring

/-- If thin-ray limits exist with the same value, that value equals the real residue. -/
theorem eq_of_common_ray_residue {a w : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ x : ℝ, 0 < x → Summable (realTerm a w x)) {A : ℝ} {B : ℂ}
    (hreal : Tendsto (fun x : ℝ => x * realSeries a w x) (𝓝[>] 0) (𝓝 A))
    (hray : ∀ κ : ℝ, 0 < κ →
      Tendsto (fun x : ℝ => ((x : ℂ) + (κ * x : ℝ) * Complex.I) * series a w x (κ * x))
        (𝓝[>] 0) (𝓝 B)) :
    B = (A : ℂ) := by
  have hrealC : Tendsto (fun x : ℝ => ((x * realSeries a w x : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (A : ℂ)) := (Complex.continuous_ofReal.tendsto A).comp hreal
  have hscale : Tendsto (fun x : ℝ => x / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun x : ℝ => x / 2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change 0 < x / 2
      exact div_pos (show 0 < x from hx) (by norm_num)
  have hhalf : Tendsto (fun x : ℝ => (x / 2) * realSeries a w (x / 2)) (𝓝[>] 0) (𝓝 A) :=
    hreal.comp hscale
  have hbound (κ : ℝ) (hκ : 0 < κ) : ‖B - (A : ℂ)‖ ≤ 6 * κ * A := by
    apply le_of_tendsto_of_tendsto ((hray κ hκ).sub hrealC).norm (hhalf.const_mul (6 * κ))
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa only [abs_of_pos hκ] using
      norm_ray_residue_sub_le ha hw (le_of_lt hx) κ (hs _ (div_pos hx (by norm_num)))
  have hslopes : Tendsto (fun κ : ℝ => 6 * κ * A) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    have hc : Continuous (fun κ : ℝ => 6 * κ * A) := by fun_prop
    simpa using (hc.tendsto 0).mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hzero : ‖B - (A : ℂ)‖ ≤ 0 := by
    apply ge_of_tendsto hslopes
    filter_upwards [self_mem_nhdsWithin] with κ hκ
    exact hbound κ hκ
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))

/-- A regular term and a continuous nonzero factor do not change which
real residue is selected by the common thin-ray limit. -/
theorem eq_of_common_affine_ray_residue {a w : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ x : ℝ, 0 < x → Summable (realTerm a w x)) {A : ℝ} {B : ℂ}
    (hreal : Tendsto (fun x : ℝ => x * realSeries a w x) (𝓝[>] 0) (𝓝 A))
    (regular scale : ℝ → ℝ → ℂ) (R₀ S₀ : ℂ) (hS₀ : S₀ ≠ 0)
    (hRegular : ∀ κ > 0, Tendsto (regular κ) (𝓝[>] 0) (𝓝 R₀))
    (hScale : ∀ κ > 0, Tendsto (scale κ) (𝓝[>] 0) (𝓝 S₀))
    (hRay : ∀ κ > 0, Tendsto (fun x : ℝ => regular κ x + scale κ x *
      (((x : ℂ) + (κ * x : ℝ) * Complex.I) * series a w x (κ * x)))
        (𝓝[>] 0) (𝓝 B)) : B = R₀ + S₀ * (A : ℂ) := by
  have hBase (κ : ℝ) (hκ : 0 < κ) :
      Tendsto (fun x : ℝ => ((x : ℂ) + (κ * x : ℝ) * Complex.I) * series a w x (κ * x))
        (𝓝[>] 0) (𝓝 ((B - R₀) / S₀)) := by
    have h := ((hRay κ hκ).sub (hRegular κ hκ)).div (hScale κ hκ) hS₀
    refine h.congr' ?_
    filter_upwards [(hScale κ hκ).eventually (eventually_ne_nhds hS₀)] with x hx
    change (regular κ x + scale κ x *
        (((x : ℂ) + (κ * x : ℝ) * Complex.I) * series a w x (κ * x)) - regular κ x) /
      scale κ x = _
    rw [add_sub_cancel_left, mul_comm (scale κ x), mul_div_cancel_right₀ _ hx]
  have h := (div_eq_iff hS₀).mp (eq_of_common_ray_residue ha hw hs hreal hBase)
  linear_combination h

end GbAbelRayPositiveSeries

namespace OAI

noncomputable section

namespace CubicEisenstein

open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open Filter
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open Filter
open scoped Topology
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open MulChar AddChar
open Filter Asymptotics
open scoped ArithmeticFunction.Moebius
open Filter
open MulChar AddChar
open MulChar AddChar
open scoped ArithmeticFunction.Moebius
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Filter Asymptotics
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics Ideal NumberField
open Filter
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open MeasureTheory Set
open scoped BigOperators
open scoped BigOperators Classical
open scoped BigOperators Classical
open ActualEisensteinCubic UniqueFactorizationMonoid
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators Classical SchwartzMap
open scoped BigOperators Classical

section
open Filter MeasureTheory
open scoped BigOperators Classical Topology InnerProductSpace MatrixGroups Matrix

lemma levelThree_integral_eq_translation (M : CubicKubota.levelThree)
    (hc : (M : SL(2,ActualEisensteinCubic.O)) 1 0=0) :
    integralComplexMatrix M.1=complexTranslation (ConcreteTraceCRT.eisEmbedding ((M : SL(2,ActualEisensteinCubic.O)) 0 1)) := by
  have hr := row_eq_one_of_lower_left_zero M hc
  have hd : (M : SL(2,ActualEisensteinCubic.O)) 1 1=1 := by
    simpa [row,Matrix.one_apply] using congrFun hr 1
  have ha : (M : SL(2,ActualEisensteinCubic.O)) 0 0=1 := by
    have hh : (M : SL(2,ActualEisensteinCubic.O)) 0 0 * (M : SL(2,ActualEisensteinCubic.O)) 1 1-
      (M : SL(2,ActualEisensteinCubic.O)) 0 1 * (M : SL(2,ActualEisensteinCubic.O)) 1 0=1 := by
      simpa only [Matrix.det_fin_two] using (M : SL(2,ActualEisensteinCubic.O)).property
    simpa only [hc,hd,mul_zero,mul_one,sub_zero] using hh
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexTranslation,ha,hc,hd]

lemma periodDomain_unique_translate (z w t : ℂ) (hz : z∈periodDomain) (hw : w∈periodDomain)
    (ht : t∈periodLattice) (he : z=w+t) : z=w := by
  have hf := ZSpan.fract_add_ZSpan periodBasis w ht
  rw [←he,(ZSpan.fract_eq_self (b := periodBasis)).mpr hz,
    (ZSpan.fract_eq_self (b := periodBasis)).mpr hw] at hf
  exact hf

def cuspPeriodRegion : Set HyperbolicSpace :=
  {w | hyperbolicHorizontal w∈periodDomain ∧ 1<hyperbolicHeight w}

lemma cuspPeriodRegion_measurable : MeasurableSet cuspPeriodRegion := by
  have hheight : MeasurableSet (Set.Ioi (1 : ℝ)) := measurableSet_Ioi
  exact (periodDomain_measurable.preimage hyperbolicHorizontal_continuous.measurable).inter
    (hheight.preimage hyperbolicHeight_continuous.measurable)

lemma kernelProjection_cuspPeriodRegion_injective :
    Set.InjOn (integralOrbitProjection globalKubotaKernel) cuspPeriodRegion := by
  intro u hu v hv he
  obtain ⟨M,hM⟩ := (integralOrbitProjection_eq_iff globalKubotaKernel u v).mp he
  have hMu : integralComplexMatrix (M:SL(2,ActualEisensteinCubic.O)) • v=u := hM
  have hc : (M:SL(2,ActualEisensteinCubic.O)) 1 0=0 := by
    by_contra hn
    have hb := integral_hyperbolicHeight_mul_le_one (M:SL(2,ActualEisensteinCubic.O)) hn v
    rw [hMu] at hb
    have huh : 1<hyperbolicHeight u := hu.2
    have hvh : 1<hyperbolicHeight v := hv.2
    nlinarith [mul_pos (sub_pos.mpr huh) (sub_pos.mpr hvh)]
  let N : CubicKubota.levelThree := ⟨M,globalKubotaKernel_le_levelThree M.2⟩
  have ht := levelThree_integral_eq_translation N hc
  obtain ⟨z,t,htpos,hvrep⟩ := upperPoint_surjective v
  have hua : u=upperPoint (z+ConcreteTraceCRT.eisEmbedding ((M:SL(2,ActualEisensteinCubic.O)) 0 1)) t htpos := by
    rw [←hMu,←hvrep,ht,complexTranslation_action]
  have hvl : hyperbolicHorizontal v=z := by rw [←hvrep,hyperbolicHorizontal_upperPoint]
  have hul : hyperbolicHorizontal u=z+ConcreteTraceCRT.eisEmbedding ((M:SL(2,ActualEisensteinCubic.O)) 0 1) := by
    rw [hua,hyperbolicHorizontal_upperPoint]
  obtain ⟨k,hk⟩ := CubicKubota.levelThree_upper N
  have hper : ConcreteTraceCRT.eisEmbedding ((M:SL(2,ActualEisensteinCubic.O)) 0 1)∈periodLattice := by
    change ConcreteTraceCRT.eisEmbedding ((N:CubicKubota.levelThree).1 0 1)∈periodLattice
    rw [hk,map_mul,map_ofNat]
    exact three_embedding_mem k
  have hehor : hyperbolicHorizontal u=hyperbolicHorizontal v :=
    periodDomain_unique_translate _ _ _ hu.1 hv.1 hper (by rw [hul,hvl])
  have hez : z+ConcreteTraceCRT.eisEmbedding ((M:SL(2,ActualEisensteinCubic.O)) 0 1)=z := by
    simpa only [hul,hvl] using hehor
  rw [hua,hez,←hvrep]

def cuspPeriodStrip (a b : ℝ) : Set HyperbolicSpace :=
  {w | hyperbolicHorizontal w∈periodDomain ∧ hyperbolicHeight w∈Set.Icc a b}

lemma cuspPeriodStrip_measurable (a b : ℝ) : MeasurableSet (cuspPeriodStrip a b) :=
  (periodDomain_measurable.preimage hyperbolicHorizontal_continuous.measurable).inter
    (measurableSet_Icc.preimage hyperbolicHeight_continuous.measurable)

lemma kernelProjection_cuspPeriodStrip_injective (a b : ℝ) (ha : 1<a) :
    Set.InjOn (integralOrbitProjection globalKubotaKernel) (cuspPeriodStrip a b) := by
  apply kernelProjection_cuspPeriodRegion_injective.mono
  intro w hw
  exact ⟨hw.1,ha.trans_le hw.2.1⟩

lemma kernelProjection_cuspPeriodStrip_measurePreserving (a b : ℝ) (ha : 1<a) :
    MeasurePreserving (integralOrbitProjection globalKubotaKernel)
      (hyperbolicVolume.restrict (cuspPeriodStrip a b))
      ((integralQuotientVolume globalKubotaKernel).restrict
        (integralOrbitProjection globalKubotaKernel '' cuspPeriodStrip a b)) :=
  kernelProjection_measurePreserving_on _ (cuspPeriodStrip_measurable a b)
    (kernelProjection_cuspPeriodStrip_injective a b ha)

end

open Filter MeasureTheory
open scoped BigOperators Classical Topology InnerProductSpace MatrixGroups

def kernelCuspStripSet : Set KernelQuotient :=
  integralOrbitProjection globalKubotaKernel '' cuspPeriodStrip 5 6

lemma kernelCuspStripSet_measurable : MeasurableSet kernelCuspStripSet :=
  (cuspPeriodStrip_measurable 5 6).image_of_continuousOn_injOn
    (continuous_integralOrbitProjection globalKubotaKernel).continuousOn
    (kernelProjection_cuspPeriodStrip_injective 5 6 (by norm_num))

def kernelCuspStripAverage : KernelQuotientL2→L[ℂ]ℂ :=
  innerSL ℂ (indicatorConstLp 2 kernelCuspStripSet_measurable
    (measure_ne_top (integralQuotientVolume globalKubotaKernel) _) (1:ℂ))

lemma kernelCuspStripAverage_apply (F : KernelQuotientL2) :
    kernelCuspStripAverage F=∫q in kernelCuspStripSet,F q∂integralQuotientVolume globalKubotaKernel :=
  L2.inner_indicatorConstLp_one kernelCuspStripSet_measurable
    (measure_ne_top (integralQuotientVolume globalKubotaKernel) _) F

lemma kernelCuspStripAverage_hyperbolic (F : KernelQuotientL2) :
    kernelCuspStripAverage F=∫w in cuspPeriodStrip 5 6,
      F (integralOrbitProjection globalKubotaKernel w)∂hyperbolicVolume := by
  rw [kernelCuspStripAverage_apply]
  have hm := kernelProjection_cuspPeriodStrip_measurePreserving 5 6 (by norm_num)
  have hh := (Lp.aestronglyMeasurable F).mono_measure (Measure.restrict_le_self (s := kernelCuspStripSet))
  change AEStronglyMeasurable F ((integralQuotientVolume globalKubotaKernel).restrict
    (integralOrbitProjection globalKubotaKernel '' cuspPeriodStrip 5 6)) at hh
  change (∫q in integralOrbitProjection globalKubotaKernel '' cuspPeriodStrip 5 6,
    F q∂integralQuotientVolume globalKubotaKernel)=_
  rw [←hm.map_eq] at hh ⊢
  exact integral_map hm.measurable.aemeasurable hh

def kernelCuspAverageCompact : Set KernelQuotient :=
  {q | kernelQuotientBarrier 2 3 q≤6}

lemma kernelCuspAverageCompact_isCompact : IsCompact kernelCuspAverageCompact :=
  kernelBarrier_sublevel_isCompact 6

lemma kernelCuspStripSet_subset_compact : kernelCuspStripSet⊆kernelCuspAverageCompact := by
  rintro q ⟨w,hw,rfl⟩
  obtain ⟨z,v,hv,rfl⟩ := upperPoint_surjective w
  have hfive : 5≤v := by simpa only [hyperbolicHeight_upperPoint] using hw.2.1
  have hsix : v≤6 := by simpa only [hyperbolicHeight_upperPoint] using hw.2.2
  change cuspBarrier 2 3 (upperPoint z v hv)≤6
  have hh := cuspBarrier_high 2 3 (by norm_num) (by norm_num) 1 z v hv (by linarith)
  simpa only [map_one,one_smul] using hh.le.trans hsix

lemma kernelCuspStripAverage_restrict (F : KernelQuotientL2) :
    kernelCuspStripAverage (kernelMassRestrictionCLM kernelCuspAverageCompact
      kernelCuspAverageCompact_isCompact.measurableSet F)=kernelCuspStripAverage F := by
  rw [kernelCuspStripAverage_apply,kernelCuspStripAverage_apply]
  apply setIntegral_congr_ae kernelCuspStripSet_measurable
  filter_upwards [kernelMassRestriction_coe kernelCuspAverageCompact
    kernelCuspAverageCompact_isCompact.measurableSet F] with q hq
  intro hmem
  exact hq.trans (Set.indicator_of_mem (kernelCuspStripSet_subset_compact hmem) F)

def kernelCuspAverageFamily (a b : ℝ) (ha : 0<a) (hab : a<b) (s : ℂ) : ℂ :=
  kernelCuspStripAverage
    (kernelLocalCorrectedSeed kernelCuspAverageCompact kernelCuspAverageCompact_isCompact a b ha hab s)

lemma kernelCuspAverageFamily_meromorphicAt (a b : ℝ) (ha : 0<a) (hab : a<b) :
    MeromorphicAt (kernelCuspAverageFamily a b ha hab) (4/3:ℂ) :=
  meromorphicAt_clm kernelCuspStripAverage
    (kernelLocalCorrectedSeed_meromorphicAt kernelCuspAverageCompact kernelCuspAverageCompact_isCompact a b ha hab)

lemma kernelCuspAverageFamily_residue_limit (a b : ℝ) (ha : 0<a) (hab : a<b) :
    Tendsto (fun s : ℂ => (s-4/3)*kernelCuspAverageFamily a b ha hab s)
      (𝓝[≠] (4/3:ℂ)) (𝓝 (kernelCuspStripAverage (kernelEisensteinResidueVector a b ha hab))) := by
  have hh := kernelCuspStripAverage.continuous.continuousAt.tendsto.comp
    (kernelLocalCorrectedSeed_residue_limit kernelCuspAverageCompact kernelCuspAverageCompact_isCompact a b ha hab)
  simpa only [Function.comp_def,map_smul,smul_eq_mul,kernelCuspStripAverage_restrict,kernelCuspAverageFamily] using hh

lemma kernelCuspAverageFamily_actual_integral (a b : ℝ) (ha : 0<a) (hab : a<b) (s : ℂ) :
    kernelCuspAverageFamily a b ha hab s=∫w in cuspPeriodStrip 5 6,
      kernelCorrectedSeed a b ha hab s (integralOrbitProjection globalKubotaKernel w)∂hyperbolicVolume := by
  rw [kernelCuspAverageFamily,kernelCuspStripAverage_hyperbolic]
  have hm := kernelProjection_cuspPeriodStrip_measurePreserving 5 6 (by norm_num)
  have hlocal := kernelLocalCorrectedSeed_ae_eq kernelCuspAverageCompact kernelCuspAverageCompact_isCompact a b ha hab s
  have hrestr := ae_restrict_of_ae hlocal (s := kernelCuspStripSet)
  have hp := hm.quasiMeasurePreserving.ae_eq_comp hrestr
  apply integral_congr_ae
  filter_upwards [hp,ae_restrict_mem (cuspPeriodStrip_measurable 5 6)] with w hw hwm
  exact hw.trans (Set.indicator_of_mem (kernelCuspStripSet_subset_compact ⟨w,hwm,rfl⟩) _)

section
open Filter MeasureTheory
open scoped BigOperators Classical Topology InnerProductSpace MatrixGroups Matrix

def spatialComplexSplit : EuclideanSpatial ≃ᵐ ℝ × ℂ :=
  spatialHeightSplit.trans ((MeasurableEquiv.refl ℝ).prodCongr Complex.measurableEquivPi.symm)

lemma spatialComplexSplit_fst (p : EuclideanSpatial) : (spatialComplexSplit p).1=p 2 := rfl
lemma spatialComplexSplit_snd (p : EuclideanSpatial) :
    (spatialComplexSplit p).2=(p 0:ℂ)+(p 1:ℂ)*Complex.I := rfl

lemma spatialComplexSplit_preserves_volume : MeasurePreserving spatialComplexSplit volume volume :=
  ((MeasurePreserving.id volume).prod Complex.volume_preserving_equiv_pi.symm).comp
    spatialHeightSplit_preserves_volume

lemma spatialComplexSplit_coordinates (w : HyperbolicSpace) :
    spatialComplexSplit (hyperbolicEuclideanCoordinates w)=
      (hyperbolicHeight w,hyperbolicHorizontal w) := by
  apply Prod.ext
  · rfl
  · change (hyperbolicHorizontal w).re+(hyperbolicHorizontal w).im*Complex.I=hyperbolicHorizontal w
    exact Complex.re_add_im _

def cuspCoordinateLift (q : ℝ × ℂ) : HyperbolicSpace :=
  euclideanToHyperbolic (spatialComplexSplit.symm q)

lemma cuspCoordinateLift_positive (v : ℝ) (z : ℂ) (hv : 0<v) :
    cuspCoordinateLift (v,z)=upperPoint z v hv := by
  have he : spatialComplexSplit (hyperbolicEuclideanCoordinates (upperPoint z v hv))=(v,z) := by
    simp only [spatialComplexSplit_coordinates,hyperbolicHeight_upperPoint,hyperbolicHorizontal_upperPoint]
  have he' := congrArg spatialComplexSplit.symm he
  rw [spatialComplexSplit.symm_apply_apply] at he'
  rw [cuspCoordinateLift,←he',euclideanToHyperbolic_coordinates]

def cuspEuclideanStrip : Set EuclideanSpatial :=
  spatialComplexSplit ⁻¹' (Set.Icc (5:ℝ) 6 ×ˢ periodDomain)

lemma cuspEuclideanStrip_measurable : MeasurableSet cuspEuclideanStrip :=
  spatialComplexSplit.measurable (measurableSet_Icc.prod periodDomain_measurable)

lemma cuspEuclideanStrip_positive : cuspEuclideanStrip⊆euclideanUpperHalf := by
  intro p hp
  have hh : 5≤p 2 := hp.1.1
  change 0<p 2
  linarith

lemma cuspEuclideanStrip_preimage :
    hyperbolicEuclideanCoordinates ⁻¹' cuspEuclideanStrip=cuspPeriodStrip 5 6 := by
  ext w
  change spatialComplexSplit (hyperbolicEuclideanCoordinates w)∈(Set.Icc (5:ℝ) 6 ×ˢ periodDomain) ↔ _
  rw [spatialComplexSplit_coordinates]
  exact and_comm

lemma cuspPeriodStrip_integral_coordinates (g : HyperbolicSpace→ℂ)
    (hg : AEStronglyMeasurable g hyperbolicVolume)
    (hint : IntegrableOn (fun q : ℝ × ℂ => g (cuspCoordinateLift q)/(q.1:ℂ)^3)
      (Set.Icc (5:ℝ) 6 ×ˢ periodDomain) volume) :
    (∫w in cuspPeriodStrip 5 6,g w∂hyperbolicVolume)=
      ∫v in Set.Icc (5:ℝ) 6,(∫z in periodDomain,g (cuspCoordinateLift (v,z)))/(v:ℂ)^3 := by
  have hm := euclideanToHyperbolic_measurePreserving_on cuspEuclideanStrip
    cuspEuclideanStrip_measurable cuspEuclideanStrip_positive
  rw [cuspEuclideanStrip_preimage] at hm
  have hh := hg.mono_measure (Measure.restrict_le_self (s := cuspPeriodStrip 5 6))
  have he : (∫w in cuspPeriodStrip 5 6,g w∂hyperbolicVolume)=
      ∫p in cuspEuclideanStrip,g (euclideanToHyperbolic p)∂hyperbolicEuclideanVolume := by
    rw [←hm.map_eq] at hh ⊢
    exact integral_map hm.measurable.aemeasurable hh
  rw [he,hyperbolicEuclidean_setIntegral_complex cuspEuclideanStrip
    cuspEuclideanStrip_measurable cuspEuclideanStrip_positive]
  have hsplit := (spatialComplexSplit_preserves_volume.setIntegral_preimage_emb
    spatialComplexSplit.measurableEmbedding
    (fun q : ℝ × ℂ => g (cuspCoordinateLift q)/(q.1:ℂ)^3)
    (Set.Icc (5:ℝ) 6 ×ˢ periodDomain)).symm
  have heq : (∫p in cuspEuclideanStrip,g (euclideanToHyperbolic p)/(p 2:ℂ)^3)=
      ∫q in Set.Icc (5:ℝ) 6 ×ˢ periodDomain,g (cuspCoordinateLift q)/(q.1:ℂ)^3 := by
    rw [hsplit]
    simp only [cuspEuclideanStrip,cuspCoordinateLift,spatialComplexSplit.symm_apply_apply,
      spatialComplexSplit_fst]
  rw [heq]
  change (∫q in Set.Icc (5:ℝ) 6 ×ˢ periodDomain,
    g (cuspCoordinateLift q)/(q.1:ℂ)^3 ∂((volume : Measure ℝ).prod volume))=_
  rw [setIntegral_prod _ hint]
  congr 1
  ext v
  exact integral_div ((v:ℂ)^3) (fun z => g (cuspCoordinateLift (v,z)))

lemma hyperbolicEisenstein_continuous (s : ℂ) (hs : 2<s.re) :
    Continuous (hyperbolicEisenstein s) := by
  have hcoord : Continuous (fun p : UpperCoordinates =>
      upperEisenstein p.1.1 p.1.2 p.2 s) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hin : ContinuousAt (fun q : UpperCoordinates => (q,s)) p :=
      continuousAt_id.prodMk continuousAt_const
    exact ContinuousAt.comp (f := fun q : UpperCoordinates => (q,s))
      (upperEisenstein_joint_continuousAt (p,s) hs) hin
  convert hcoord.comp hyperbolicCoordinates_continuous using 1
  ext w
  obtain ⟨z,v,hv,rfl⟩ := upperPoint_surjective w
  simp only [Function.comp_def,hyperbolicEisenstein_upperPoint,hyperbolicCoordinates,
    hyperbolicHorizontal_upperPoint,hyperbolicHeight_upperPoint]

lemma spatialComplexSplit_symm_eq (q : ℝ × ℂ) :
    spatialComplexSplit.symm q=WithLp.toLp 2 ![q.2.re,q.2.im,q.1] := by
  apply spatialComplexSplit.injective
  rw [spatialComplexSplit.apply_symm_apply]
  apply Prod.ext
  · rfl
  · exact (Complex.re_add_im q.2).symm

lemma spatialComplexSplit_symm_continuous : Continuous spatialComplexSplit.symm := by
  change Continuous (fun q : ℝ × ℂ => spatialComplexSplit.symm q)
  simp_rw [spatialComplexSplit_symm_eq]
  fun_prop

lemma cuspCoordinateLift_continuousAt (q : ℝ × ℂ) (hq : 0<q.1) :
    ContinuousAt cuspCoordinateLift q := by
  have hp : 0<(spatialComplexSplit.symm q) 2 := by
    rw [spatialComplexSplit_symm_eq]
    exact hq
  exact (euclideanToHyperbolic_contMDiffAt _ hp).continuousAt.comp
    spatialComplexSplit_symm_continuous.continuousAt

lemma cuspCoordinateLift_weighted_integrable (g : HyperbolicSpace→ℂ) (hg : Continuous g) :
    IntegrableOn (fun q : ℝ × ℂ => g (cuspCoordinateLift q)/(q.1:ℂ)^3)
      (Set.Icc (5:ℝ) 6 ×ˢ periodDomain) volume := by
  let radiusBound : ℝ := ∑i,‖periodBasis i‖
  have hc : ContinuousOn (fun q : ℝ × ℂ => g (cuspCoordinateLift q)/(q.1:ℂ)^3)
      (Set.Icc (5:ℝ) 6 ×ˢ Metric.closedBall (0:ℂ) radiusBound) := by
    intro q hq
    have hpos : 0<q.1 := lt_of_lt_of_le (by norm_num) hq.1.1
    exact ((hg.continuousAt.comp (cuspCoordinateLift_continuousAt q hpos)).div
      ((Complex.continuous_ofReal.comp continuous_fst).continuousAt.pow 3)
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hpos.ne'))).continuousWithinAt
  apply (hc.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
  intro q hq
  refine ⟨hq.1,?_⟩
  simpa only [Metric.mem_closedBall,dist_zero_right] using norm_mem_periodDomain q.2 hq.2

lemma hyperbolicEisenstein_cusp_average (s : ℂ) (hs : 2<s.re) :
    (∫w in cuspPeriodStrip 5 6,hyperbolicEisenstein s w∂hyperbolicVolume)=
      ∫v in Set.Icc (5:ℝ) 6,
        (((v:ℂ)^s+(v:ℂ)^(2-s)*((Real.pi:ℂ)/(s-1))*scatteringCoefficient s 0)*
          ((9*Real.sqrt 3/2:ℝ):ℂ))/(v:ℂ)^3 := by
  rw [cuspPeriodStrip_integral_coordinates _
    (hyperbolicEisenstein_continuous s hs).aestronglyMeasurable
    (cuspCoordinateLift_weighted_integrable _ (hyperbolicEisenstein_continuous s hs))]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v hv
  have hpos : 0<v := lt_of_lt_of_le (by norm_num) hv.1
  have hh : (∫z in periodDomain,hyperbolicEisenstein s (cuspCoordinateLift (v,z)))=
      eisensteinFourierCoefficient v hpos s 0*((9*Real.sqrt 3/2:ℝ):ℂ) := by
    simp_rw [cuspCoordinateLift_positive v _ hpos,hyperbolicEisenstein_upperPoint]
    rw [eisensteinFourierCoefficient]
    simp only [cuspFrequency,map_zero,zero_div,neg_zero,zero_mul,
      AddChar.map_zero_eq_one,mul_one]
    exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by positivity))).symm
  dsimp only
  rw [hh,eisensteinConstantCoefficient_formula v hpos s hs]

end

open Filter MeasureTheory
open scoped BigOperators Classical Topology

def cuspMainHeightFactor (s : ℂ) : ℂ :=
  ((6:ℂ)^(s-2)-(5:ℂ)^(s-2))/(s-2)

def cuspScatterHeightFactor (s : ℂ) : ℂ :=
  ((5:ℂ)^(-s)-(6:ℂ)^(-s))/s

lemma cuspHeightPower_integrable (s : ℂ) :
    IntegrableOn (fun v : ℝ => (v:ℂ)^s) (Set.Icc (5:ℝ) 6) volume := by
  apply ContinuousOn.integrableOn_Icc
  intro v hv
  exact (Complex.continuousAt_ofReal_cpow_const v s (Or.inr (by linarith [hv.1]))).continuousWithinAt

lemma cuspMainHeightFactor_integral (s : ℂ) (hs : s≠2) :
    (∫v in Set.Icc (5:ℝ) 6,(v:ℂ)^(s-3))=cuspMainHeightFactor s := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (5:ℝ)≤6)]
  have hr : s-3≠(-1:ℂ) := by intro h; apply hs; linear_combination h
  rw [integral_cpow (Or.inr ⟨hr,by norm_num⟩)]
  change ((6:ℂ)^(s-3+1)-(5:ℂ)^(s-3+1))/(s-3+1)=_
  have he : s-3+1=s-2 := by ring
  rw [he]
  rfl

lemma cuspScatterHeightFactor_integral (s : ℂ) (hs : s≠0) :
    (∫v in Set.Icc (5:ℝ) 6,(v:ℂ)^(-s-1))=cuspScatterHeightFactor s := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (5:ℝ)≤6)]
  have hr : -s-1≠(-1:ℂ) := by intro h; apply hs; linear_combination -h
  rw [integral_cpow (Or.inr ⟨hr,by norm_num⟩)]
  change ((6:ℂ)^(-s-1+1)-(5:ℂ)^(-s-1+1))/(-s-1+1)=_
  have he : -s-1+1=-s := by ring
  rw [he,cuspScatterHeightFactor]
  ring

lemma cuspMainHeightFactor_differentiableAt (s : ℂ) (hs : s≠2) :
    DifferentiableAt ℂ cuspMainHeightFactor s := by
  have hd : DifferentiableAt ℂ (fun z : ℂ => z-2) s := differentiableAt_id.sub_const 2
  exact ((hd.const_cpow (Or.inl (by norm_num))).sub
    (hd.const_cpow (Or.inl (by norm_num)))).div hd (sub_ne_zero.mpr hs)

lemma cuspScatterHeightFactor_differentiableAt (s : ℂ) (hs : s≠0) :
    DifferentiableAt ℂ cuspScatterHeightFactor s := by
  have hd : DifferentiableAt ℂ (fun z : ℂ => -z) s := differentiableAt_id.neg
  exact ((hd.const_cpow (Or.inl (by norm_num))).sub
    (hd.const_cpow (Or.inl (by norm_num)))).div differentiableAt_id hs

def cuspConstantAverage (s : ℂ) : ℂ :=
  ((9*Real.sqrt 3/2:ℝ):ℂ)*(cuspMainHeightFactor s+
    ((Real.pi:ℂ)/(s-1))*scatteringCoefficient s 0*cuspScatterHeightFactor s)

lemma hyperbolicEisenstein_cusp_average_eq (s : ℂ) (hs : 2<s.re) :
    (∫w in cuspPeriodStrip 5 6,hyperbolicEisenstein s w∂hyperbolicVolume)=
      cuspConstantAverage s := by
  have hs2 : s≠2 := by intro he; subst s; norm_num at hs
  have hs0 : s≠0 := by intro he; subst s; norm_num at hs
  rw [hyperbolicEisenstein_cusp_average s hs]
  have heq : (∫v in Set.Icc (5:ℝ) 6,
      (((v:ℂ)^s+(v:ℂ)^(2-s)*((Real.pi:ℂ)/(s-1))*scatteringCoefficient s 0)*
        ((9*Real.sqrt 3/2:ℝ):ℂ))/(v:ℂ)^3)=
      ∫v in Set.Icc (5:ℝ) 6,((9*Real.sqrt 3/2:ℝ):ℂ)*
        ((v:ℂ)^(s-3)+(((Real.pi:ℂ)/(s-1))*scatteringCoefficient s 0)*(v:ℂ)^(-s-1)) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    have hv0 : (v:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by linarith [hv.1])
    have h1 : (v:ℂ)^(s-3)=(v:ℂ)^s/(v:ℂ)^3 := by
      rw [Complex.cpow_sub _ _ hv0]
      congr 1
      exact Complex.cpow_natCast _ 3
    have h2 : (v:ℂ)^(-s-1)=(v:ℂ)^(2-s)/(v:ℂ)^3 := by
      rw [show -s-1=(2-s)-3 by ring,Complex.cpow_sub _ _ hv0]
      congr 1
      exact Complex.cpow_natCast _ 3
    dsimp only
    rw [h1,h2]
    ring
  rw [heq,integral_const_mul,integral_add (cuspHeightPower_integrable _)
    ((cuspHeightPower_integrable _).const_mul _),integral_const_mul,
    cuspMainHeightFactor_integral s hs2,cuspScatterHeightFactor_integral s hs0]
  rfl

lemma cuspConstantAverage_differentiableAt (s : ℂ) (hs : 4/3<s.re) (hs2 : s≠2) :
    DifferentiableAt ℂ cuspConstantAverage s := by
  have hs0 : s≠0 := by intro he; subst s; norm_num at hs
  have hs1 : s≠1 := by intro he; subst s; norm_num at hs
  have hsc : DifferentiableAt ℂ (fun z : ℂ => scatteringCoefficient z 0) s :=
    (arithmeticDirichletSeries_zero_differentiableAt s hs).div_const _
  exact ((cuspMainHeightFactor_differentiableAt s hs2).add
    ((((differentiableAt_const (Real.pi:ℂ)).div (differentiableAt_id.sub_const 1)
      (sub_ne_zero.mpr hs1)).mul hsc).mul
      (cuspScatterHeightFactor_differentiableAt s hs0))).const_mul _

lemma cuspScatterHeightFactor_center_re_pos :
    0<(cuspScatterHeightFactor (4/3:ℂ)).re := by
  have h5 := Complex.ofReal_cpow (by norm_num : (0:ℝ)≤5) (-(4/3:ℝ))
  have h6 := Complex.ofReal_cpow (by norm_num : (0:ℝ)≤6) (-(4/3:ℝ))
  norm_num only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat] at h5 h6
  have he : cuspScatterHeightFactor (4/3:ℂ)=
      (((5:ℝ)^(-(4/3:ℝ))-(6:ℝ)^(-(4/3:ℝ)))/(4/3:ℝ):ℝ) := by
    rw [cuspScatterHeightFactor,←h5,←h6]
    push_cast
    rfl
  rw [he,Complex.ofReal_re]
  apply div_pos
  · exact sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by norm_num))
  · norm_num

def cuspConstantAverageResidue : ℂ :=
  ((9*Real.sqrt 3/2:ℝ):ℂ)*(3*(Real.pi:ℂ))*constantArithmeticResidue*
    cuspScatterHeightFactor (4/3:ℂ)

lemma cuspConstantAverageResidue_ne_zero : cuspConstantAverageResidue≠0 := by
  apply mul_ne_zero
  · exact mul_ne_zero (mul_ne_zero cusp_volume_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      constantArithmeticResidue_ne_zero
  · intro he
    have hh := cuspScatterHeightFactor_center_re_pos
    rw [he,Complex.zero_re] at hh
    exact lt_irrefl 0 hh

lemma cuspConstantAverage_oneSidedResidue :
    Tendsto (fun x : ℝ => ((x:ℂ)-(4/3:ℂ))*cuspConstantAverage (x:ℂ))
      (𝓝[>] (4/3:ℝ)) (𝓝 cuspConstantAverageResidue) := by
  have harg : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] (4/3:ℝ)) (𝓝 (4/3:ℂ)) := by
    convert Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 1 ; norm_num
  have hlinear := harg.sub_const (4/3:ℂ)
  norm_num only [sub_self] at hlinear
  have hm := (cuspMainHeightFactor_differentiableAt (4/3:ℂ) (by norm_num)).continuousAt.tendsto.comp harg
  have hh := (cuspScatterHeightFactor_differentiableAt (4/3:ℂ) (by norm_num)).continuousAt.tendsto.comp harg
  have hpi : Tendsto (fun x : ℝ => (Real.pi:ℂ)/((x:ℂ)-1))
      (𝓝[>] (4/3:ℝ)) (𝓝 (3*(Real.pi:ℂ))) := by
    convert tendsto_const_nhds.div (harg.sub_const 1) (by norm_num : (4/3:ℂ)-1≠0) using 1 ; ring_nf
  have hall := ((hlinear.mul hm).add
    ((hpi.mul scatteringCoefficient_zero_oneSidedResidue).mul hh)).const_mul
      ((9*Real.sqrt 3/2:ℝ):ℂ)
  convert hall using 1
  · ext x
    dsimp only [cuspConstantAverage,Function.comp_def]
    ring
  · simp only [zero_mul,zero_add,cuspConstantAverageResidue]
    ring_nf

open Filter MeasureTheory
open scoped BigOperators Classical Topology

lemma kernelSpectralResolvent_analyticAt_of_isUnit (z : ℂ)
    (hz : IsUnit (kernelSpectralFormOperator z)) :
    AnalyticAt ℂ kernelSpectralResolvent z := by
  exact (ContinuousLinearMap.analyticAt (𝕜 := ℂ)
    (E := KernelEnergyGraph→L[ℂ]KernelEnergyGraph)
    (F := KernelQuotientL2→L[ℂ]KernelQuotientL2) kernelL2SandwichCLM
      (Ring.inverse (kernelSpectralFormOperator z))).comp_of_eq
    (kernelSpectralFormInverse_analyticAt_of_isUnit z hz) rfl

lemma kernelEisensteinResolvent_analyticAt_of_isUnit (s : ℂ)
    (hs : IsUnit (kernelSpectralFormOperator (kernelEisensteinSpectralParameter s))) :
    AnalyticAt ℂ kernelEisensteinResolvent s := by
  exact (kernelSpectralResolvent_analyticAt_of_isUnit _ hs).comp_of_eq
    (by unfold kernelEisensteinSpectralParameter; fun_prop) rfl

lemma kernelCuspAverageFamily_analyticAt_of_isUnit (a b : ℝ) (ha : 0<a) (hab : a<b)
    (s : ℂ) (hs : IsUnit (kernelSpectralFormOperator (kernelEisensteinSpectralParameter s))) :
    AnalyticAt ℂ (kernelCuspAverageFamily a b ha hab) s := by
  have hcor : AnalyticAt ℂ (kernelEisensteinL2Correction a b ha hab) s :=
    ((ContinuousLinearMap.apply ℂ KernelQuotientL2).analyticAt_bilinear
      (kernelL2Defect a b ha hab s,kernelEisensteinResolvent s)).comp₂
      ((kernelL2Defect_entire a b ha hab).analyticAt s)
      (kernelEisensteinResolvent_analyticAt_of_isUnit s hs)
  have hlocal : AnalyticAt ℂ
      (kernelLocalCorrectedSeed kernelCuspAverageCompact kernelCuspAverageCompact_isCompact a b ha hab) s :=
    ((kernelLocalSeedL2_entire kernelCuspAverageCompact kernelCuspAverageCompact_isCompact a b ha).analyticAt s).add
      ((ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := KernelQuotientL2) (F := KernelQuotientL2)
        (kernelMassRestrictionCLM kernelCuspAverageCompact kernelCuspAverageCompact_isCompact.measurableSet)
        (kernelEisensteinL2Correction a b ha hab s)).comp_of_eq hcor rfl)
  exact (ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := KernelQuotientL2) (F := ℂ)
    kernelCuspStripAverage _).comp_of_eq hlocal rfl

lemma kernelCuspAverageFamily_analyticAt_nonreal (a b : ℝ) (ha : 0<a) (hab : a<b)
    (s : ℂ) (hs : s.re≠1) (hi : s.im≠0) :
    AnalyticAt ℂ (kernelCuspAverageFamily a b ha hab) s :=
  kernelCuspAverageFamily_analyticAt_of_isUnit a b ha hab s
    (kernelSpectralFormOperator_isUnit_nonreal _ (kernelEisensteinSpectralParameter_nonreal s hs hi))

def cuspUpperParameterRegion : Set ℂ := {s | (4/3:ℝ)<s.re ∧ 0<s.im}

lemma cuspUpperParameterRegion_isOpen : IsOpen cuspUpperParameterRegion := by
  have hRe : IsOpen {s : ℂ | (4/3 : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hIm : IsOpen {s : ℂ | 0 < s.im} := isOpen_lt continuous_const Complex.continuous_im
  exact hRe.inter hIm

lemma cuspUpperParameterRegion_convex : Convex ℝ cuspUpperParameterRegion :=
  ((convex_Ioi (4/3:ℝ)).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Ioi (0:ℝ)).linear_preimage Complex.imCLM.toLinearMap)

lemma cuspConstantAverage_analyticOn_upper : AnalyticOnNhd ℂ cuspConstantAverage cuspUpperParameterRegion := by
  apply (Complex.analyticOnNhd_iff_differentiableOn cuspUpperParameterRegion_isOpen).mpr
  intro s hs
  apply (cuspConstantAverage_differentiableAt s hs.1 ?_).differentiableWithinAt
  intro he
  subst s
  norm_num [cuspUpperParameterRegion] at hs

lemma kernelCuspAverageFamily_eq_upper_of_overlap (a b : ℝ) (ha : 0<a) (hab : a<b)
    (hoverlap : ∀s : ℂ,4<s.re → 0<s.im →
      kernelCuspAverageFamily a b ha hab s=
        ∫w in cuspPeriodStrip 5 6,hyperbolicEisenstein s w∂hyperbolicVolume) :
    Set.EqOn (kernelCuspAverageFamily a b ha hab) cuspConstantAverage cuspUpperParameterRegion := by
  have hleft : AnalyticOnNhd ℂ (kernelCuspAverageFamily a b ha hab) cuspUpperParameterRegion := by
    intro s hs
    exact kernelCuspAverageFamily_analyticAt_nonreal a b ha hab s (by linarith [hs.1]) hs.2.ne'
  have hstart : (5+Complex.I:ℂ)∈cuspUpperParameterRegion := by
    norm_num [cuspUpperParameterRegion]
  have hV : IsOpen {s : ℂ | 4<s.re ∧ 0<s.im} := by
    have hRe : IsOpen {s : ℂ | 4 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hIm : IsOpen {s : ℂ | 0 < s.im} := isOpen_lt continuous_const Complex.continuous_im
    exact hRe.inter hIm
  have hevent : kernelCuspAverageFamily a b ha hab =ᶠ[𝓝 (5+Complex.I:ℂ)] cuspConstantAverage := by
    filter_upwards [hV.mem_nhds (by norm_num)] with s hs
    exact (hoverlap s hs.1 hs.2).trans (hyperbolicEisenstein_cusp_average_eq s (by linarith [hs.1]))
  exact hleft.eqOn_of_preconnected_of_eventuallyEq cuspConstantAverage_analyticOn_upper
    cuspUpperParameterRegion_convex.isPreconnected hstart hevent

lemma kernelCuspAverageFamily_eq_real_of_upper (a b : ℝ) (ha : 0<a) (hab : a<b)
    (hupper : Set.EqOn (kernelCuspAverageFamily a b ha hab) cuspConstantAverage cuspUpperParameterRegion)
    (x : ℝ) (hx : (4/3:ℝ)<x) (hx2 : x≠2)
    (hunit : IsUnit (kernelSpectralFormOperator (kernelEisensteinSpectralParameter (x:ℂ)))) :
    kernelCuspAverageFamily a b ha hab (x:ℂ)=cuspConstantAverage (x:ℂ) := by
  have hpath : Tendsto (fun t : ℝ => (x:ℂ)+(t:ℂ)*Complex.I) (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)) := by
    have hcont : Continuous (fun t : ℝ => (x:ℂ)+(t:ℂ)*Complex.I) :=
      (Complex.continuous_ofReal.mul_const Complex.I).const_add (x:ℂ)
    have hh := (hcont.tendsto 0).mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    simpa only [Complex.ofReal_zero,zero_mul,add_zero] using hh
  have hleft := (kernelCuspAverageFamily_analyticAt_of_isUnit a b ha hab (x:ℂ) hunit).continuousAt.tendsto.comp hpath
  have hx2' : (x:ℂ)≠2 := by exact_mod_cast hx2
  have hright := (cuspConstantAverage_differentiableAt (x:ℂ) hx hx2').continuousAt.tendsto.comp hpath
  have hevent : (fun t : ℝ => kernelCuspAverageFamily a b ha hab ((x:ℂ)+(t:ℂ)*Complex.I))
      =ᶠ[𝓝[>] (0:ℝ)] (fun t : ℝ => cuspConstantAverage ((x:ℂ)+(t:ℂ)*Complex.I)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0<t at ht
    apply hupper
    simpa only [cuspUpperParameterRegion,Set.mem_ofPred_eq,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.add_im,
      Complex.mul_im,mul_zero,zero_mul,sub_zero,add_zero,zero_add,mul_one] using And.intro hx ht
  exact tendsto_nhds_unique_of_eventuallyEq hleft hright hevent

lemma realAbove_tendsto_complex_punctured :
    Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] (4/3:ℝ)) (𝓝[≠] (4/3:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · convert Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 1 ; norm_num
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change (4/3:ℝ)<x at hx
    change (x:ℂ)≠(4/3:ℂ)
    intro he
    have hh := congrArg Complex.re he
    norm_num at hh
    linarith [hx]

/- This splice expects DyadicColumns and GbAbelRayPositiveSeries in scope. -/

section

open Filter ActualEisensteinCubic CompletedGauss
open scoped Topology Classical

noncomputable def abelIdealZetaCoefficient (I : Ideal ActualEisensteinCubic.O) : ℝ :=
  if primaryGenerator I = 0 then 0 else 1

noncomputable def abelIdealZetaNorm (I : Ideal ActualEisensteinCubic.O) : ℝ :=
  max 1 (Ideal.absNorm I : ℝ)

noncomputable def abelIdealZetaMass (I : Ideal ActualEisensteinCubic.O) : ℝ :=
  abelIdealZetaCoefficient I / abelIdealZetaNorm I

noncomputable def abelIdealZetaRate (I : Ideal ActualEisensteinCubic.O) : ℝ :=
  Real.log (abelIdealZetaNorm I)

theorem abelIdealZetaCoefficient_nonneg (I : Ideal ActualEisensteinCubic.O) :
    0 ≤ abelIdealZetaCoefficient I := by
  by_cases hI : primaryGenerator I = 0 <;> simp [abelIdealZetaCoefficient, hI]

theorem abelIdealZetaCoefficient_eq_one_iff (I : Ideal ActualEisensteinCubic.O) :
    abelIdealZetaCoefficient I = 1 ↔ primaryGenerator I ≠ 0 := by
  by_cases hI : primaryGenerator I = 0 <;> simp [abelIdealZetaCoefficient, hI]

theorem abelIdealZetaNorm_ge_one (I : Ideal ActualEisensteinCubic.O) :
    1 ≤ abelIdealZetaNorm I :=
  le_max_left _ _

theorem abelIdealZetaNorm_pos (I : Ideal ActualEisensteinCubic.O) :
    0 < abelIdealZetaNorm I :=
  zero_lt_one.trans_le (abelIdealZetaNorm_ge_one I)

private theorem abelIdealZetaNorm_eq_good (I : Ideal ActualEisensteinCubic.O)
    (hI : primaryGenerator I ≠ 0) :
    abelIdealZetaNorm I = (Ideal.absNorm I : ℝ) := by
  have hN : 1 ≤ Ideal.absNorm I :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (primaryGenerator_ne_zero_ideal I hI))
  exact max_eq_right (by exact_mod_cast hN)

theorem abelIdealZetaMass_nonneg (I : Ideal ActualEisensteinCubic.O) :
    0 ≤ abelIdealZetaMass I :=
  div_nonneg (abelIdealZetaCoefficient_nonneg I) (abelIdealZetaNorm_pos I).le

theorem abelIdealZetaRate_nonneg (I : Ideal ActualEisensteinCubic.O) :
    0 ≤ abelIdealZetaRate I :=
  Real.log_nonneg (abelIdealZetaNorm_ge_one I)

private theorem abelIdealZetaTerm_eq_weight (x h : ℝ) (I : Ideal ActualEisensteinCubic.O) :
    (abelIdealZetaCoefficient I : ℂ) *
      (abelIdealZetaNorm I : ℂ) ^ (-((1 + x : ℝ) : ℂ) - (h : ℂ) * Complex.I) =
    unramifiedNormWeight (((1 + x : ℝ) : ℂ) + (h : ℂ) * Complex.I) I := by
  rw [show -((1 + x : ℝ) : ℂ) - (h : ℂ) * Complex.I =
      -(((1 + x : ℝ) : ℂ) + (h : ℂ) * Complex.I) by ring]
  by_cases hI : primaryGenerator I = 0
  · rw [unramifiedNormWeight_of_bad _ I hI]
    simp [abelIdealZetaCoefficient, hI]
  · rw [unramifiedNormWeight_of_good _ I hI, abelIdealZetaNorm_eq_good I hI]
    simp [abelIdealZetaCoefficient, hI]

theorem abelIdealZeta_series_eq (x h : ℝ) :
    unramifiedIdealZeta (((1 + x : ℝ) : ℂ) + (h : ℂ) * Complex.I) =
      GbAbelRayPositiveSeries.series abelIdealZetaMass abelIdealZetaRate x h := by
  unfold abelIdealZetaMass abelIdealZetaRate
  rw [← GbAbelRayPositiveSeries.dirichletSeries_eq abelIdealZetaCoefficient abelIdealZetaNorm
    abelIdealZetaNorm_pos x h]
  unfold unramifiedIdealZeta
  exact tsum_congr (fun I => (abelIdealZetaTerm_eq_weight x h I).symm)

private theorem abelIdealZetaRealTerm_eq_norm (x : ℝ) (I : Ideal ActualEisensteinCubic.O) :
    GbAbelRayPositiveSeries.realTerm abelIdealZetaMass abelIdealZetaRate x I =
      ‖unramifiedNormWeight ((1 + x : ℝ) : ℂ) I‖ := by
  by_cases hI : primaryGenerator I = 0
  · rw [unramifiedNormWeight_of_bad _ I hI, norm_zero]
    simp [GbAbelRayPositiveSeries.realTerm, abelIdealZetaMass, abelIdealZetaCoefficient, hI]
  · rw [unramifiedNormWeight_of_good _ I hI, ← Complex.ofReal_natCast,
      ← abelIdealZetaNorm_eq_good I hI, Complex.norm_cpow_eq_rpow_re_of_pos (abelIdealZetaNorm_pos I),
      Complex.neg_re, Complex.ofReal_re, Real.rpow_def_of_pos (abelIdealZetaNorm_pos I)]
    rw [show Real.log (abelIdealZetaNorm I) * -(1 + x) =
      -Real.log (abelIdealZetaNorm I) + -(x * Real.log (abelIdealZetaNorm I)) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log (abelIdealZetaNorm_pos I)]
    simp [GbAbelRayPositiveSeries.realTerm, abelIdealZetaMass, abelIdealZetaRate,
      abelIdealZetaCoefficient, hI, one_div]

theorem abelIdealZeta_realTerm_summable (x : ℝ) (hx : 0 < x) :
    Summable (GbAbelRayPositiveSeries.realTerm abelIdealZetaMass abelIdealZetaRate x) := by
  have hre : 1 < (((1 + x : ℝ) : ℂ)).re := by simpa using lt_add_of_pos_right (1 : ℝ) hx
  exact (unramifiedNormWeight_summable_norm _ hre).congr
    (fun I => (abelIdealZetaRealTerm_eq_norm x I).symm)

noncomputable def abelIdealZetaRealResidue : ℝ :=
  (2 / 3) * NumberField.dedekindZeta_residue ActualEisensteinCubic.K

theorem abelIdealZetaRealResidue_cast :
    (abelIdealZetaRealResidue : ℂ) = unramifiedZetaResidue := by
  unfold abelIdealZetaRealResidue unramifiedZetaResidue
  push_cast
  rfl

theorem abelIdealZeta_realSeries_residue :
    Tendsto (fun x : ℝ =>
      x * GbAbelRayPositiveSeries.realSeries abelIdealZetaMass abelIdealZetaRate x)
      (𝓝[>] 0) (𝓝 abelIdealZetaRealResidue) := by
  have hshift : Tendsto (fun x : ℝ => 1 + x) (𝓝[>] 0) (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun x : ℝ => 1 + x) := by fun_prop
      simpa using (hc.tendsto 0).mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change (1 : ℝ) < 1 + x
      exact lt_add_of_pos_right _ (show 0 < x from hx)
  have h := unramifiedIdealZeta_oneSidedResidue.comp hshift
  have hcomplex : Tendsto (fun x : ℝ =>
      ((x * GbAbelRayPositiveSeries.realSeries abelIdealZetaMass abelIdealZetaRate x : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (abelIdealZetaRealResidue : ℂ)) := by
    rw [abelIdealZetaRealResidue_cast]
    apply h.congr'
    refine .of_forall (fun x => ?_)
    change ((((1 + x : ℝ) : ℂ) - 1) * unramifiedIdealZeta ((1 + x : ℝ) : ℂ)) =
      ((x * GbAbelRayPositiveSeries.realSeries abelIdealZetaMass abelIdealZetaRate x : ℝ) : ℂ)
    have hreal : unramifiedIdealZeta ((1 + x : ℝ) : ℂ) =
        (GbAbelRayPositiveSeries.realSeries abelIdealZetaMass abelIdealZetaRate x : ℂ) := by
      simpa only [Complex.ofReal_zero, zero_mul, add_zero, GbAbelRayPositiveSeries.series_zero]
        using abelIdealZeta_series_eq x 0
    rw [hreal, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_left]
  simpa only [Function.comp_def, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto (abelIdealZetaRealResidue : ℂ)).comp hcomplex

/-- Identifies a common thin-ray residue of the unramified ideal zeta function. -/
theorem abelIdealZeta_common_thin_ray_residue {B : ℂ}
    (hray : ∀ κ : ℝ, 0 < κ →
      Tendsto (fun x : ℝ => ((x : ℂ) + (κ * x : ℝ) * Complex.I) *
        unramifiedIdealZeta (((1 + x : ℝ) : ℂ) + (κ * x : ℝ) * Complex.I))
        (𝓝[>] 0) (𝓝 B)) :
    B = unramifiedZetaResidue := by
  rw [← abelIdealZetaRealResidue_cast]
  apply GbAbelRayPositiveSeries.eq_of_common_ray_residue abelIdealZetaMass_nonneg
    abelIdealZetaRate_nonneg abelIdealZeta_realTerm_summable abelIdealZeta_realSeries_residue
  intro κ hκ
  exact (hray κ hκ).congr' (.of_forall (fun x => by rw [abelIdealZeta_series_eq]))

end

section

open Filter GoldbachResolventProjection
open scoped Topology

lemma kernelEisensteinResidueVector_along_ray (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (u : ℂ) (hu : u.im ≠ 0) :
    Tendsto (fun t => (thetaRay u t - (4 / 3 : ℂ)) •
      kernelEisensteinL2Correction a b ha hab (thetaRay u t)) (𝓝[>] (0 : ℝ))
      (𝓝 (kernelEisensteinResidueVector a b ha hab)) := by
  have hUnit (w : ℂ) (hw : w.im ≠ 0) :
      IsUnit (ContinuousLinearMap.id ℂ KernelEnergyGraph -
        (w + 1) • (kernelEnergyMass.adjoint.comp kernelEnergyMass)) :=
    kernelSpectralFormOperator_isUnit_nonreal w hw
  have h := tendsto_theta_sandwich_residue_from_complex_continuity u hu kernelEnergyMass hUnit
    (kernelL2Defect a b ha hab) (kernelL2Defect_entire a b ha hab).continuous.continuousAt
  have hCenter : ContinuousLinearMap.id ℂ KernelEnergyGraph -
      (17 / 9 : ℂ) • (kernelEnergyMass.adjoint.comp kernelEnergyMass) =
        kernelSpectralFormOperator (8 / 9 : ℂ) := by
    unfold kernelSpectralFormOperator
    rw [show (8 / 9 : ℂ) + 1 = 17 / 9 by norm_num]
  have hLimit : (17 / 6 : ℂ) • kernelEnergyMass ((kernelSpectralFormOperator (8 / 9 : ℂ)).ker.starProjection
      (kernelEnergyMass.adjoint (kernelL2Defect a b ha hab (4 / 3)))) =
        kernelEisensteinResidueVector a b ha hab := rfl
  have hCorr (t : ℝ) : kernelEnergyMass (Ring.inverse
      (ContinuousLinearMap.id ℂ KernelEnergyGraph -
        (thetaRaySpectral u t + 1) • (kernelEnergyMass.adjoint.comp kernelEnergyMass))
      (kernelEnergyMass.adjoint (kernelL2Defect a b ha hab (thetaRay u t)))) =
        kernelEisensteinL2Correction a b ha hab (thetaRay u t) := rfl
  dsimp only at h
  simpa only [hCenter, hLimit, hCorr] using h

lemma kernelLocalCorrectedSeed_along_ray (S : Set KernelQuotient) (hS : IsCompact S)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (u : ℂ) (hu : u.im ≠ 0) :
    Tendsto (fun t => (thetaRay u t - (4 / 3 : ℂ)) •
      kernelLocalCorrectedSeed S hS a b ha hab (thetaRay u t)) (𝓝[>] (0 : ℝ))
      (𝓝 (kernelMassRestrictionCLM S hS.measurableSet (kernelEisensteinResidueVector a b ha hab))) := by
  have hId : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hθ : Tendsto (thetaRay u) (𝓝[>] (0 : ℝ)) (𝓝 (4 / 3 : ℂ)) :=
    thetaRay_tendsto u hId
  have hSeedContinuity : ContinuousAt (fun s : ℂ => (s - (4 / 3 : ℂ)) •
      kernelLocalSeedL2 S hS a b ha s) (4 / 3 : ℂ) :=
    (continuousAt_id.sub continuousAt_const).smul
      (kernelLocalSeedL2_entire S hS a b ha).continuous.continuousAt
  have hSeed : Tendsto (fun t => (thetaRay u t - (4 / 3 : ℂ)) •
      kernelLocalSeedL2 S hS a b ha (thetaRay u t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [sub_self, zero_smul, Function.comp_def] using hSeedContinuity.tendsto.comp hθ
  have hCorrection := (kernelMassRestrictionCLM S hS.measurableSet).continuous.continuousAt.tendsto.comp
    (kernelEisensteinResidueVector_along_ray a b ha hab u hu)
  simpa only [kernelLocalCorrectedSeed, smul_add, map_smul, Function.comp_def, zero_add] using
    hSeed.add hCorrection

lemma kernelCuspAverageFamily_along_ray (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (u : ℂ) (hu : u.im ≠ 0) :
    Tendsto (fun t => (thetaRay u t - (4 / 3 : ℂ)) *
      kernelCuspAverageFamily a b ha hab (thetaRay u t)) (𝓝[>] (0 : ℝ))
      (𝓝 (kernelCuspStripAverage (kernelEisensteinResidueVector a b ha hab))) := by
  have h := kernelCuspStripAverage.continuous.continuousAt.tendsto.comp
    (kernelLocalCorrectedSeed_along_ray kernelCuspAverageCompact kernelCuspAverageCompact_isCompact a b ha hab u hu)
  simpa only [Function.comp_def, map_smul, smul_eq_mul, kernelCuspStripAverage_restrict,
    kernelCuspAverageFamily] using h

end

section

open Filter GoldbachResolventProjection
open scoped Topology

private noncomputable def cuspRayMain (s : ℂ) : ℂ :=
  ((9 * Real.sqrt 3 / 2 : ℝ) : ℂ) * (s - (4 / 3 : ℂ)) * cuspMainHeightFactor s

private noncomputable def cuspRayScale (s : ℂ) : ℂ :=
  ((9 * Real.sqrt 3 / 2 : ℝ) : ℂ) * ((Real.pi : ℂ) / (s - 1)) *
    (2 / ((9 * Real.sqrt 3 / 2 : ℝ) : ℂ)) *
    ((3 : ℂ) ^ (3 * s - 3) - 1)⁻¹ * (unramifiedIdealZeta (3 * s - 2))⁻¹ *
    cuspScatterHeightFactor s / 3

private lemma cuspRay_expand (s : ℂ) (hs : (4 / 3 : ℝ) < s.re) :
    (s - (4 / 3 : ℂ)) * cuspConstantAverage s = cuspRayMain s +
      cuspRayScale s * ((3 * s - 4) * unramifiedIdealZeta (3 * s - 3)) := by
  rw [cuspConstantAverage, scatteringCoefficient_zero_zeta s hs]
  unfold cuspRayMain cuspRayScale
  simp only [div_eq_mul_inv]
  ring

private lemma cuspRayMain_continuousAt : ContinuousAt cuspRayMain (4 / 3 : ℂ) := by
  unfold cuspRayMain
  exact (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul
    (cuspMainHeightFactor_differentiableAt (4 / 3 : ℂ) (by norm_num)).continuousAt

private lemma cuspRayScale_continuousAt : ContinuousAt cuspRayScale (4 / 3 : ℂ) := by
  have h1 : ContinuousAt (fun s : ℂ => (Real.pi : ℂ) / (s - 1)) (4 / 3 : ℂ) :=
    continuousAt_const.div (continuousAt_id.sub continuousAt_const) (by norm_num)
  have hLinear : Continuous (fun s : ℂ => 3 * s - 3) := by fun_prop
  have hPower : ContinuousAt (fun s : ℂ => ((3 : ℂ) ^ (3 * s - 3) - 1)⁻¹) (4 / 3 : ℂ) := by
    apply ((hLinear.const_cpow (Or.inl (by norm_num))).sub continuous_const).continuousAt.inv₀
    norm_num
  have hZetaInput : ContinuousAt (fun s : ℂ => 3 * s - 2) (4 / 3 : ℂ) := by fun_prop
  have hCenter : 3 * (4 / 3 : ℂ) - 2 = 2 := by norm_num
  have hZeta : ContinuousAt (fun s : ℂ => (unramifiedIdealZeta (3 * s - 2))⁻¹) (4 / 3 : ℂ) := by
    have h : ContinuousAt (fun s : ℂ => unramifiedIdealZeta (3 * s - 2)) (4 / 3 : ℂ) := by
      have hInput : Tendsto (fun s : ℂ => 3 * s - 2) (𝓝 (4 / 3 : ℂ)) (𝓝 (2 : ℂ)) := by
        simpa only [hCenter] using hZetaInput.tendsto
      simpa only [ContinuousAt, Function.comp_def, hCenter] using
        (unramifiedIdealZeta_differentiableAt 2 (by norm_num)).continuousAt.tendsto.comp hInput
    apply h.inv₀
    rw [hCenter]
    exact unramifiedIdealZeta_ne_zero 2 (by norm_num)
  have hHeight := (cuspScatterHeightFactor_differentiableAt (4 / 3 : ℂ) (by norm_num)).continuousAt
  unfold cuspRayScale
  exact (((((continuousAt_const.mul h1).mul continuousAt_const).mul hPower).mul hZeta).mul
    hHeight).div_const 3

private lemma cuspRayScale_center_mul :
    cuspRayScale (4 / 3 : ℂ) * unramifiedZetaResidue = cuspConstantAverageResidue := by
  unfold cuspRayScale cuspConstantAverageResidue constantArithmeticResidue
  rw [show (4 / 3 : ℂ) - 1 = 1 / 3 by norm_num,
    show 3 * (4 / 3 : ℂ) - 3 = 1 by norm_num,
    show 3 * (4 / 3 : ℂ) - 2 = 2 by norm_num, Complex.cpow_one]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma cuspRayScale_center_ne_zero : cuspRayScale (4 / 3 : ℂ) ≠ 0 := by
  intro h
  exact cuspConstantAverageResidue_ne_zero (by rw [← cuspRayScale_center_mul, h, zero_mul])

private noncomputable def cuspThinRay (κ x : ℝ) : ℂ :=
  thetaRay (1 + (κ : ℂ) * Complex.I) (x / 3)

private lemma divide_three_tendsto_right :
    Tendsto (fun x : ℝ => x / 3) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Continuous (fun x : ℝ => x / 3) := by fun_prop
    simpa only [zero_div] using (h.tendsto 0).mono_left
      (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_pos (show 0 < x from hx) (by norm_num : (0 : ℝ) < 3)

private lemma cuspThinRay_tendsto (κ : ℝ) :
    Tendsto (cuspThinRay κ) (𝓝[>] (0 : ℝ)) (𝓝 (4 / 3 : ℂ)) := by
  have hId : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  exact (thetaRay_tendsto (1 + (κ : ℂ) * Complex.I) hId).comp divide_three_tendsto_right

private lemma cuspThinRay_upper (κ x : ℝ) (hκ : 0 < κ) (hx : 0 < x) :
    cuspThinRay κ x ∈ cuspUpperParameterRegion := by
  apply thetaRay_in_upper_region _ _ (div_pos hx (by norm_num))
  · norm_num [Complex.add_re, Complex.mul_re]
  · simpa [Complex.add_im, Complex.mul_im] using hκ

private lemma cuspThinRay_displacement (κ x : ℝ) :
    3 * cuspThinRay κ x - 4 = (x : ℂ) + ((κ * x : ℝ) : ℂ) * Complex.I := by
  unfold cuspThinRay thetaRay
  push_cast
  ring

lemma kernelEisensteinResidueVector_average_of_overlap_along_rays (a b : ℝ)
    (ha : 0 < a) (hab : a < b)
    (hoverlap : ∀ s : ℂ, 4 < s.re → 0 < s.im →
      kernelCuspAverageFamily a b ha hab s =
        ∫ w in cuspPeriodStrip 5 6, hyperbolicEisenstein s w ∂hyperbolicVolume) :
    kernelCuspStripAverage (kernelEisensteinResidueVector a b ha hab) = cuspConstantAverageResidue := by
  have hUpper := kernelCuspAverageFamily_eq_upper_of_overlap a b ha hab hoverlap
  let regular (κ x : ℝ) := cuspRayMain (cuspThinRay κ x)
  let scale (κ x : ℝ) := cuspRayScale (cuspThinRay κ x)
  let B := kernelCuspStripAverage (kernelEisensteinResidueVector a b ha hab)
  have hRegular (κ : ℝ) (_hκ : 0 < κ) : Tendsto (regular κ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := cuspRayMain_continuousAt.tendsto.comp (cuspThinRay_tendsto κ)
    simpa only [Function.comp_def, regular, cuspRayMain, sub_self, mul_zero, zero_mul] using h
  have hScale (κ : ℝ) (_hκ : 0 < κ) : Tendsto (scale κ) (𝓝[>] (0 : ℝ))
      (𝓝 (cuspRayScale (4 / 3 : ℂ))) :=
    cuspRayScale_continuousAt.tendsto.comp (cuspThinRay_tendsto κ)
  have hRay (κ : ℝ) (hκ : 0 < κ) : Tendsto (fun x : ℝ => regular κ x + scale κ x *
      (((x : ℂ) + ((κ * x : ℝ) : ℂ) * Complex.I) *
        GbAbelRayPositiveSeries.series abelIdealZetaMass abelIdealZetaRate x (κ * x)))
      (𝓝[>] 0) (𝓝 B) := by
    have hu : (1 + (κ : ℂ) * Complex.I).im ≠ 0 := by
      simpa [Complex.add_im, Complex.mul_im] using hκ.ne'
    have h := (kernelCuspAverageFamily_along_ray a b ha hab (1 + (κ : ℂ) * Complex.I) hu).comp
      divide_three_tendsto_right
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    have hRegion := cuspThinRay_upper κ x hκ hx'
    change (cuspThinRay κ x - (4 / 3 : ℂ)) * kernelCuspAverageFamily a b ha hab (cuspThinRay κ x) = _
    rw [hUpper hRegion, cuspRay_expand (cuspThinRay κ x) hRegion.1]
    have hZetaArg : 3 * cuspThinRay κ x - 3 = ((1 + x : ℝ) : ℂ) +
        ((κ * x : ℝ) : ℂ) * Complex.I := by
      calc
        _ = 1 + (3 * cuspThinRay κ x - 4) := by ring
        _ = _ := by rw [cuspThinRay_displacement]; push_cast; ring
    simp only [cuspThinRay_displacement, hZetaArg, abelIdealZeta_series_eq, regular, scale]
  have h := GbAbelRayPositiveSeries.eq_of_common_affine_ray_residue abelIdealZetaMass_nonneg
    abelIdealZetaRate_nonneg abelIdealZeta_realTerm_summable abelIdealZeta_realSeries_residue
    regular scale 0 _ cuspRayScale_center_ne_zero hRegular hScale hRay
  rw [zero_add, abelIdealZetaRealResidue_cast, cuspRayScale_center_mul] at h
  exact h

end

lemma kernelEisensteinResidueVector_average_of_overlap (a b : ℝ) (ha : 0<a) (hab : a<b)
    (hoverlap : ∀s : ℂ,4<s.re → 0<s.im →
      kernelCuspAverageFamily a b ha hab s=
        ∫w in cuspPeriodStrip 5 6,hyperbolicEisenstein s w∂hyperbolicVolume) :
    kernelCuspStripAverage (kernelEisensteinResidueVector a b ha hab)=cuspConstantAverageResidue := by
  exact kernelEisensteinResidueVector_average_of_overlap_along_rays a b ha hab hoverlap

lemma kernelEisensteinResidueVector_ne_zero_of_overlap (a b : ℝ) (ha : 0<a) (hab : a<b)
    (hoverlap : ∀s : ℂ,4<s.re → 0<s.im →
      kernelCuspAverageFamily a b ha hab s=
        ∫w in cuspPeriodStrip 5 6,hyperbolicEisenstein s w∂hyperbolicVolume) :
    kernelEisensteinResidueVector a b ha hab≠0 := by
  intro he
  have hh := kernelEisensteinResidueVector_average_of_overlap a b ha hab hoverlap
  rw [he,map_zero] at hh
  exact cuspConstantAverageResidue_ne_zero hh.symm

end CubicEisenstein

end

end OAI
