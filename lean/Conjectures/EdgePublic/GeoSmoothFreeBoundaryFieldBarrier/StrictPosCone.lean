import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosBarrier

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace StrictPos

/-! ### Part A3: Elementary cone barrier `v(r, θ) = r^L * exp(-β / (1 - (θ/δ)²))` (replaces Harnack!) -/

private lemma hasDerivAt_arctan_div_x (x y : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => Real.arctan (y / (x + t))) (-y / (x ^ 2 + y ^ 2)) 0 := by
  have hx0 : x + 0 ≠ 0 := by linarith only [hx]
  have h1 := (hasDerivAt_const (0 : ℝ) y).div ((hasDerivAt_id (0 : ℝ)).const_add x) hx0
  have h2 := (Real.hasDerivAt_arctan _).comp 0 h1
  refine h2.congr_deriv ?_
  dsimp only [Pi.div_apply, id_eq]
  rw [add_zero]
  field_simp [hx.ne']
  ring

private lemma hasDerivAt_arctan_div_y (x y : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => Real.arctan ((y + t) / x)) (x / (x ^ 2 + y ^ 2)) 0 := by
  have h1 := ((hasDerivAt_id (0 : ℝ)).const_add y).div_const x
  have h2 := (Real.hasDerivAt_arctan _).comp 0 h1
  refine h2.congr_deriv ?_
  dsimp only [Pi.div_apply, id_eq]
  rw [add_zero]
  field_simp [hx.ne']

private lemma hasDerivAt_norm_x (w : ℂ) (hw : 0 < ‖w‖) :
    HasDerivAt (fun t : ℝ => ‖w + (t : ℂ)‖) (w.re / ‖w‖) 0 := by
  have hwn : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hsq : HasDerivAt (fun t : ℝ => (w.re + t) ^ 2 + w.im ^ 2) (2 * w.re) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_add w.re).pow 2).add_const (w.im ^ 2)).congr_deriv (by simp only [id_eq]; ring)
  have hne : (w.re + 0) ^ 2 + w.im ^ 2 ≠ 0 := by rw [add_zero, hwn]; exact pow_ne_zero 2 hw.ne'
  have hrt := HasDerivAt.comp 0 (Real.hasDerivAt_sqrt hne) hsq
  have hfun : (fun t : ℝ => ‖w + (t : ℂ)‖) = fun t => Real.sqrt ((w.re + t) ^ 2 + w.im ^ 2) :=
    funext fun t => by rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  rw [hfun]
  exact hrt.congr_deriv (by
    rw [add_zero, hwn, Real.sqrt_sq hw.le]
    field_simp [hw.ne'])

private lemma hasDerivAt_norm_y (w : ℂ) (hw : 0 < ‖w‖) :
    HasDerivAt (fun t : ℝ => ‖w + Complex.I * (t : ℂ)‖) (w.im / ‖w‖) 0 := by
  have hwn : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hsq : HasDerivAt (fun t : ℝ => w.re ^ 2 + (w.im + t) ^ 2) (2 * w.im) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_add w.im).pow 2).const_add (w.re ^ 2)).congr_deriv (by simp only [id_eq]; ring)
  have hne : w.re ^ 2 + (w.im + 0) ^ 2 ≠ 0 := by rw [add_zero, hwn]; exact pow_ne_zero 2 hw.ne'
  have hrt := HasDerivAt.comp 0 (Real.hasDerivAt_sqrt hne) hsq
  have hfun : (fun t : ℝ => ‖w + Complex.I * (t : ℂ)‖) = fun t => Real.sqrt (w.re ^ 2 + (w.im + t) ^ 2) :=
    funext fun t => by rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  rw [hfun]
  exact hrt.congr_deriv (by
    rw [add_zero, hwn, Real.sqrt_sq hw.le]
    field_simp [hw.ne'])

private lemma polar_dx_prod {f g : ℝ → ℝ} {w : ℂ} (hwx : 0 < w.re)
    (hfw : ContDiffAt ℝ 2 f ‖w‖) (hgw : ContDiffAt ℝ 2 g (Real.arctan (w.im / w.re))) :
    dx (fun z => f ‖z‖ * g (Real.arctan (z.im / z.re))) w =
      deriv f ‖w‖ * g (Real.arctan (w.im / w.re)) * (w.re / ‖w‖) -
      f ‖w‖ * deriv g (Real.arctan (w.im / w.re)) * (w.im / ‖w‖ ^ 2) := by
  have hwr : 0 < ‖w‖ := lt_of_lt_of_le hwx (by have := Complex.abs_re_le_norm w; rwa [abs_of_pos hwx] at this)
  have hwn : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hrx := hasDerivAt_norm_x w hwr
  have hθx : HasDerivAt (fun t : ℝ => Real.arctan ((w + (t : ℂ)).im / (w + (t : ℂ)).re)) (-w.im / ‖w‖ ^ 2) 0 := by
    have hfun : (fun t : ℝ => Real.arctan ((w + (t : ℂ)).im / (w + (t : ℂ)).re)) =
        fun t => Real.arctan (w.im / (w.re + t)) := funext fun t => by simp
    rw [hfun, ← hwn]; exact hasDerivAt_arctan_div_x w.re w.im hwx
  have hfd : HasDerivAt (fun t : ℝ => f ‖w + (t : ℂ)‖) (deriv f ‖w‖ * (w.re / ‖w‖)) 0 :=
    HasDerivAt.comp 0 (by simpa only [Complex.ofReal_zero, add_zero] using (hfw.differentiableAt (by norm_num)).hasDerivAt) hrx
  have hgd : HasDerivAt (fun t : ℝ => g (Real.arctan ((w + (t : ℂ)).im / (w + (t : ℂ)).re)))
      (deriv g (Real.arctan (w.im / w.re)) * (-w.im / ‖w‖ ^ 2)) 0 :=
    HasDerivAt.comp 0 (by simpa only [Complex.ofReal_zero, add_zero] using (hgw.differentiableAt (by norm_num)).hasDerivAt) hθx
  have hm : HasDerivAt (fun t : ℝ => f ‖w + (t : ℂ)‖ * g (Real.arctan ((w + (t : ℂ)).im / (w + (t : ℂ)).re))) _ 0 :=
    hfd.mul hgd
  change deriv (fun t : ℝ => f ‖w + (t : ℂ)‖ * g (Real.arctan ((w + (t : ℂ)).im / (w + (t : ℂ)).re))) 0 = _
  rw [hm.deriv]; simp only [Complex.ofReal_zero, add_zero]; ring

private lemma polar_dy_prod {f g : ℝ → ℝ} {w : ℂ} (hwx : 0 < w.re)
    (hfw : ContDiffAt ℝ 2 f ‖w‖) (hgw : ContDiffAt ℝ 2 g (Real.arctan (w.im / w.re))) :
    dy (fun z => f ‖z‖ * g (Real.arctan (z.im / z.re))) w =
      deriv f ‖w‖ * g (Real.arctan (w.im / w.re)) * (w.im / ‖w‖) +
      f ‖w‖ * deriv g (Real.arctan (w.im / w.re)) * (w.re / ‖w‖ ^ 2) := by
  have hwr : 0 < ‖w‖ := lt_of_lt_of_le hwx (by have := Complex.abs_re_le_norm w; rwa [abs_of_pos hwx] at this)
  have hwn : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hry := hasDerivAt_norm_y w hwr
  have hθy : HasDerivAt (fun t : ℝ => Real.arctan ((w + Complex.I * (t : ℂ)).im / (w + Complex.I * (t : ℂ)).re)) (w.re / ‖w‖ ^ 2) 0 := by
    have hfun : (fun t : ℝ => Real.arctan ((w + Complex.I * (t : ℂ)).im / (w + Complex.I * (t : ℂ)).re)) =
        fun t => Real.arctan ((w.im + t) / w.re) := funext fun t => by simp
    rw [hfun, ← hwn]; exact hasDerivAt_arctan_div_y w.re w.im hwx
  have hfd : HasDerivAt (fun t : ℝ => f ‖w + Complex.I * (t : ℂ)‖) (deriv f ‖w‖ * (w.im / ‖w‖)) 0 :=
    HasDerivAt.comp 0 (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using (hfw.differentiableAt (by norm_num)).hasDerivAt) hry
  have hgd : HasDerivAt (fun t : ℝ => g (Real.arctan ((w + Complex.I * (t : ℂ)).im / (w + Complex.I * (t : ℂ)).re)))
      (deriv g (Real.arctan (w.im / w.re)) * (w.re / ‖w‖ ^ 2)) 0 :=
    HasDerivAt.comp 0 (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using (hgw.differentiableAt (by norm_num)).hasDerivAt) hθy
  have hm : HasDerivAt (fun t : ℝ => f ‖w + Complex.I * (t : ℂ)‖ * g (Real.arctan ((w + Complex.I * (t : ℂ)).im / (w + Complex.I * (t : ℂ)).re))) _ 0 :=
    hfd.mul hgd
  change deriv (fun t : ℝ => f ‖w + Complex.I * (t : ℂ)‖ * g (Real.arctan ((w + Complex.I * (t : ℂ)).im / (w + Complex.I * (t : ℂ)).re))) 0 = _
  rw [hm.deriv]; simp only [Complex.ofReal_zero, mul_zero, add_zero]; ring

private lemma polar_dxx_prod {f g : ℝ → ℝ} {z : ℂ} (hx : 0 < z.re)
    (hf2 : ContDiffAt ℝ 2 f ‖z‖) (hg2 : ContDiffAt ℝ 2 g (Real.arctan (z.im / z.re))) :
    let v : ℂ → ℝ := fun w => f ‖w‖ * g (Real.arctan (w.im / w.re))
    let r := ‖z‖
    let θ := Real.arctan (z.im / z.re)
    dx (dx v) z =
      (deriv (deriv f) r * (z.re / r) * g θ + deriv f r * (deriv g θ * (-z.im / r ^ 2))) * (z.re / r) +
      deriv f r * g θ * (z.im ^ 2 / r ^ 3) -
      ((deriv f r * (z.re / r) * deriv g θ + f r * (deriv (deriv g) θ * (-z.im / r ^ 2))) * (z.im / r ^ 2) +
        f r * deriv g θ * (-2 * z.re * z.im / r ^ 4)) := by
  intro v r θ
  have hr_pos : 0 < r := lt_of_lt_of_le hx (by have := Complex.abs_re_le_norm z; rwa [abs_of_pos hx] at this)
  have hns : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hf_ev : ∀ᶠ u in nhds r, ContDiffAt ℝ 2 f u := hf2.eventually (by decide)
  have hg_ev : ∀ᶠ t in nhds θ, ContDiffAt ℝ 2 g t := hg2.eventually (by decide)
  have hcont_θ : ContinuousAt (fun w : ℂ => Real.arctan (w.im / w.re)) z :=
    Real.continuous_arctan.continuousAt.comp (Complex.continuous_im.continuousAt.div Complex.continuous_re.continuousAt hx.ne')
  have hcx : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := by fun_prop
  have hz0 : z + ((0 : ℝ) : ℂ) = z := by simp
  have hcx_ev : ∀ {P : ℂ → Prop}, (∀ᶠ w in nhds z, P w) → ∀ᶠ t : ℝ in nhds 0, P (z + (t : ℂ)) :=
    fun h => hcx.tendsto.eventually (by rwa [hz0])
  have hev_x : (fun t : ℝ => dx v (z + (t : ℂ))) =ᶠ[nhds (0 : ℝ)] fun t : ℝ =>
      deriv f ‖z + (t : ℂ)‖ * g (Real.arctan (z.im / (z.re + t))) * ((z.re + t) / ‖z + (t : ℂ)‖) -
      f ‖z + (t : ℂ)‖ * deriv g (Real.arctan (z.im / (z.re + t))) * (z.im / ‖z + (t : ℂ)‖ ^ 2) := by
    filter_upwards [hcx_ev ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show z ∈ {w : ℂ | 0 < w.re} from hx)),
      hcx_ev (continuous_norm.continuousAt.eventually hf_ev),
      hcx_ev (hcont_θ.eventually hg_ev)] with t hxt hft hgt
    have := polar_dx_prod hxt hft hgt
    simpa only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero] using this
  have hdf_d : DifferentiableAt ℝ (deriv f) r :=
    (((hf2.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))).congr_of_eventuallyEq
      (hf_ev.mono fun u _ => rfl)).differentiableAt one_ne_zero
  have hdg_d : DifferentiableAt ℝ (deriv g) θ :=
    (((hg2.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))).congr_of_eventuallyEq
      (hg_ev.mono fun u _ => rfl)).differentiableAt one_ne_zero
  have hrx := hasDerivAt_norm_x z hr_pos
  have hθx : HasDerivAt (fun t : ℝ => Real.arctan (z.im / (z.re + t))) (-z.im / r ^ 2) 0 := by
    rw [← hns]; exact hasDerivAt_arctan_div_x z.re z.im hx
  have hfx : HasDerivAt (fun t : ℝ => f ‖z + (t : ℂ)‖) (deriv f r * (z.re / r)) 0 :=
    HasDerivAt.comp 0 (by simpa only [Complex.ofReal_zero, add_zero] using (hf2.differentiableAt (by norm_num)).hasDerivAt) hrx
  have hdfx : HasDerivAt (fun t : ℝ => deriv f ‖z + (t : ℂ)‖) (deriv (deriv f) r * (z.re / r)) 0 :=
    hdf_d.hasDerivAt.comp_of_eq (0 : ℝ) hrx (by simp only [Complex.ofReal_zero, add_zero, r])
  have hgx : HasDerivAt (fun t : ℝ => g (Real.arctan (z.im / (z.re + t)))) (deriv g θ * (-z.im / r ^ 2)) 0 :=
    (hg2.differentiableAt (by norm_num)).hasDerivAt.comp_of_eq (0 : ℝ) hθx (by simp only [add_zero])
  have hdgx : HasDerivAt (fun t : ℝ => deriv g (Real.arctan (z.im / (z.re + t)))) (deriv (deriv g) θ * (-z.im / r ^ 2)) 0 :=
    hdg_d.hasDerivAt.comp_of_eq (0 : ℝ) hθx (by simp only [add_zero]; rfl)
  have hqx : HasDerivAt (fun t : ℝ => (z.re + t) / ‖z + (t : ℂ)‖) (z.im ^ 2 / r ^ 3) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_add z.re).div hrx (by simpa only [Complex.ofReal_zero, add_zero] using hr_pos.ne')
    exact h.congr_deriv (by
      have hz0 : ‖z‖ ≠ 0 := hr_pos.ne'
      simp only [Complex.ofReal_zero, add_zero, id_eq]
      change (1 * r - z.re * (z.re / r)) / r ^ 2 = z.im ^ 2 / r ^ 3
      field_simp [hr_pos.ne']; rw [← hns]; ring)
  have hqx2 : HasDerivAt (fun t : ℝ => z.im / ‖z + (t : ℂ)‖ ^ 2) (-2 * z.re * z.im / r ^ 4) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) z.im).div (hrx.pow 2) (by
      dsimp only [Pi.pow_apply]; simpa only [Complex.ofReal_zero, add_zero] using pow_ne_zero 2 hr_pos.ne')
    exact h.congr_deriv (by
      dsimp only [Pi.pow_apply, r]
      simp only [Complex.ofReal_zero, add_zero, show (2 : ℕ) - 1 = 1 by norm_num, pow_one, Nat.cast_ofNat]
      field_simp [hr_pos.ne']; ring)
  have h1 := (hdfx.mul hgx).mul hqx
  have h2 := (hfx.mul hdgx).mul hqx2
  have hsub : HasDerivAt (fun t : ℝ =>
    deriv f ‖z + (t : ℂ)‖ * g (Real.arctan (z.im / (z.re + t))) * ((z.re + t) / ‖z + (t : ℂ)‖) -
    f ‖z + (t : ℂ)‖ * deriv g (Real.arctan (z.im / (z.re + t))) * (z.im / ‖z + (t : ℂ)‖ ^ 2)) _ 0 := h1.sub h2
  have hd := (hsub.congr_of_eventuallyEq hev_x).deriv
  change deriv (fun t : ℝ => dx v (z + (t : ℂ))) 0 = _
  simpa only [Pi.mul_apply, Complex.ofReal_zero, add_zero, r, θ] using hd

private lemma polar_dyy_prod {f g : ℝ → ℝ} {z : ℂ} (hx : 0 < z.re)
    (hf2 : ContDiffAt ℝ 2 f ‖z‖) (hg2 : ContDiffAt ℝ 2 g (Real.arctan (z.im / z.re))) :
    let v : ℂ → ℝ := fun w => f ‖w‖ * g (Real.arctan (w.im / w.re))
    let r := ‖z‖
    let θ := Real.arctan (z.im / z.re)
    dy (dy v) z =
      (deriv (deriv f) r * (z.im / r) * g θ + deriv f r * (deriv g θ * (z.re / r ^ 2))) * (z.im / r) +
      deriv f r * g θ * (z.re ^ 2 / r ^ 3) +
      ((deriv f r * (z.im / r) * deriv g θ + f r * (deriv (deriv g) θ * (z.re / r ^ 2))) * (z.re / r ^ 2) +
        f r * deriv g θ * (-2 * z.re * z.im / r ^ 4)) := by
  intro v r θ
  have hr_pos : 0 < r := lt_of_lt_of_le hx (by have := Complex.abs_re_le_norm z; rwa [abs_of_pos hx] at this)
  have hns : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hf_ev : ∀ᶠ u in nhds r, ContDiffAt ℝ 2 f u := hf2.eventually (by decide)
  have hg_ev : ∀ᶠ t in nhds θ, ContDiffAt ℝ 2 g t := hg2.eventually (by decide)
  have hcont_θ : ContinuousAt (fun w : ℂ => Real.arctan (w.im / w.re)) z :=
    Real.continuous_arctan.continuousAt.comp (Complex.continuous_im.continuousAt.div Complex.continuous_re.continuousAt hx.ne')
  have hcy : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 := by fun_prop
  have hz0 : z + Complex.I * ((0 : ℝ) : ℂ) = z := by simp
  have hcy_ev : ∀ {P : ℂ → Prop}, (∀ᶠ w in nhds z, P w) → ∀ᶠ t : ℝ in nhds 0, P (z + Complex.I * (t : ℂ)) :=
    fun h => hcy.tendsto.eventually (by rwa [hz0])
  have hev_y : (fun t : ℝ => dy v (z + Complex.I * (t : ℂ))) =ᶠ[nhds (0 : ℝ)] fun t : ℝ =>
      deriv f ‖z + Complex.I * (t : ℂ)‖ * g (Real.arctan ((z.im + t) / z.re)) * ((z.im + t) / ‖z + Complex.I * (t : ℂ)‖) +
      f ‖z + Complex.I * (t : ℂ)‖ * deriv g (Real.arctan ((z.im + t) / z.re)) * (z.re / ‖z + Complex.I * (t : ℂ)‖ ^ 2) := by
    filter_upwards [hcy_ev ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show z ∈ {w : ℂ | 0 < w.re} from hx)),
      hcy_ev (continuous_norm.continuousAt.eventually hf_ev),
      hcy_ev (hcont_θ.eventually hg_ev)] with t hyt hft hgt
    have := polar_dy_prod hyt hft hgt
    simpa only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add, add_zero] using this
  have hdf_d : DifferentiableAt ℝ (deriv f) r :=
    (((hf2.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))).congr_of_eventuallyEq
      (hf_ev.mono fun u _ => rfl)).differentiableAt one_ne_zero
  have hdg_d : DifferentiableAt ℝ (deriv g) θ :=
    (((hg2.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))).congr_of_eventuallyEq
      (hg_ev.mono fun u _ => rfl)).differentiableAt one_ne_zero
  have hry := hasDerivAt_norm_y z hr_pos
  have hθy : HasDerivAt (fun t : ℝ => Real.arctan ((z.im + t) / z.re)) (z.re / r ^ 2) 0 := by
    rw [← hns]; exact hasDerivAt_arctan_div_y z.re z.im hx
  have hfy : HasDerivAt (fun t : ℝ => f ‖z + Complex.I * (t : ℂ)‖) (deriv f r * (z.im / r)) 0 :=
    HasDerivAt.comp 0 (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using (hf2.differentiableAt (by norm_num)).hasDerivAt) hry
  have hdfy : HasDerivAt (fun t : ℝ => deriv f ‖z + Complex.I * (t : ℂ)‖) (deriv (deriv f) r * (z.im / r)) 0 :=
    hdf_d.hasDerivAt.comp_of_eq (0 : ℝ) hry (by simp only [Complex.ofReal_zero, mul_zero, add_zero, r])
  have hgy : HasDerivAt (fun t : ℝ => g (Real.arctan ((z.im + t) / z.re))) (deriv g θ * (z.re / r ^ 2)) 0 :=
    (hg2.differentiableAt (by norm_num)).hasDerivAt.comp_of_eq (0 : ℝ) hθy (by simp only [add_zero])
  have hdgy : HasDerivAt (fun t : ℝ => deriv g (Real.arctan ((z.im + t) / z.re))) (deriv (deriv g) θ * (z.re / r ^ 2)) 0 :=
    hdg_d.hasDerivAt.comp_of_eq (0 : ℝ) hθy (by simp only [add_zero]; rfl)
  have hqy : HasDerivAt (fun t : ℝ => (z.im + t) / ‖z + Complex.I * (t : ℂ)‖) (z.re ^ 2 / r ^ 3) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_add z.im).div hry (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hr_pos.ne')
    exact h.congr_deriv (by
      simp only [Complex.ofReal_zero, mul_zero, add_zero, id_eq]
      change (1 * r - z.im * (z.im / r)) / r ^ 2 = z.re ^ 2 / r ^ 3
      field_simp [hr_pos.ne']; rw [← hns]; ring)
  have hqy2 : HasDerivAt (fun t : ℝ => z.re / ‖z + Complex.I * (t : ℂ)‖ ^ 2) (-2 * z.re * z.im / r ^ 4) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) z.re).div (hry.pow 2) (by
      dsimp only [Pi.pow_apply]; simpa only [Complex.ofReal_zero, mul_zero, add_zero] using pow_ne_zero 2 hr_pos.ne')
    exact h.congr_deriv (by
      dsimp only [Pi.pow_apply, r]
      simp only [Complex.ofReal_zero, mul_zero, add_zero, show (2 : ℕ) - 1 = 1 by norm_num, pow_one, Nat.cast_ofNat]
      field_simp [hr_pos.ne']; ring)
  have h1 := (hdfy.mul hgy).mul hqy
  have h2 := (hfy.mul hdgy).mul hqy2
  have hadd : HasDerivAt (fun t : ℝ =>
    deriv f ‖z + Complex.I * (t : ℂ)‖ * g (Real.arctan ((z.im + t) / z.re)) * ((z.im + t) / ‖z + Complex.I * (t : ℂ)‖) +
    f ‖z + Complex.I * (t : ℂ)‖ * deriv g (Real.arctan ((z.im + t) / z.re)) * (z.re / ‖z + Complex.I * (t : ℂ)‖ ^ 2)) _ 0 := h1.add h2
  have hd := (hadd.congr_of_eventuallyEq hev_y).deriv
  change deriv (fun t : ℝ => dy v (z + Complex.I * (t : ℂ))) 0 = _
  simpa only [Pi.mul_apply, Complex.ofReal_zero, mul_zero, add_zero, r, θ] using hd

private lemma polar_laplacian_prod {f g : ℝ → ℝ} {z : ℂ} (hx : 0 < z.re)
    (hf : ContDiffAt ℝ smTop f ‖z‖) (hg : ContDiffAt ℝ smTop g (Real.arctan (z.im / z.re))) :
    let v : ℂ → ℝ := fun w => f ‖w‖ * g (Real.arctan (w.im / w.re))
    let r := ‖z‖
    let θ := Real.arctan (z.im / z.re)
    dx v z = deriv f r * g θ * (z.re / r) - f r * deriv g θ * (z.im / r ^ 2) ∧
    dy v z = deriv f r * g θ * (z.im / r) + f r * deriv g θ * (z.re / r ^ 2) ∧
    dx (dx v) z + dy (dy v) z =
      (deriv (deriv f) r + deriv f r / r) * g θ + f r / r ^ 2 * deriv (deriv g) θ := by
  intro v r θ
  have hr_pos : 0 < r := lt_of_lt_of_le hx (by have := Complex.abs_re_le_norm z; rwa [abs_of_pos hx] at this)
  have hns : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hf2 : ContDiffAt ℝ 2 f r := hf.of_le two_le_smTop
  have hg2 : ContDiffAt ℝ 2 g θ := hg.of_le two_le_smTop
  refine ⟨polar_dx_prod hx hf2 hg2, polar_dy_prod hx hf2 hg2, ?_⟩
  rw [polar_dxx_prod hx hf2 hg2, polar_dyy_prod hx hf2 hg2]
  dsimp only [r, θ]
  have hne : ‖z‖ ≠ 0 := hr_pos.ne'
  set A := deriv f ‖z‖
  set B := deriv (deriv f) ‖z‖
  set C := g (Real.arctan (z.im / z.re))
  set D := f ‖z‖
  set E := deriv g (Real.arctan (z.im / z.re))
  set F := deriv (deriv g) (Real.arctan (z.im / z.re))
  field_simp [hne]
  linear_combination (‖z‖ * A * C + ‖z‖ ^ 2 * B * C + D * F) * hns

private lemma bump_exp_derivs {β δ θ : ℝ} (hδ : 0 < δ) (hθ : |θ| < δ) :
    let g_raw : ℝ → ℝ := fun t => Real.exp (-β / (1 - (t / δ) ^ 2))
    let s := θ / δ
    let u := 1 - s ^ 2
    0 < u ∧
    ContDiffAt ℝ smTop g_raw θ ∧
    deriv g_raw θ = g_raw θ * (-2 * β * s / (δ * u ^ 2)) ∧
    deriv (deriv g_raw) θ = g_raw θ * (2 * β / (δ ^ 2 * u ^ 4) * (2 * β * s ^ 2 - (1 + 3 * s ^ 2) * u)) := by
  intro g_raw s u
  have hu_pos : 0 < u := by
    have : |s| < 1 := by dsimp [s]; rw [abs_div, abs_of_pos hδ]; exact (div_lt_one hδ).mpr hθ
    dsimp [u]; nlinarith only [sq_abs s, this, abs_nonneg s]
  have hcd_pt : ∀ t : ℝ, |t| < δ → ContDiffAt ℝ smTop g_raw t := fun t ht => by
    have hut : 1 - (t / δ) ^ 2 ≠ 0 := by
      have : |t / δ| < 1 := by rw [abs_div, abs_of_pos hδ]; exact (div_lt_one hδ).mpr ht
      have : (t / δ) ^ 2 < 1 := by nlinarith only [sq_abs (t / δ), this, abs_nonneg (t / δ)]
      linarith only [this]
    have hq : ContDiff ℝ smTop (fun y : ℝ => 1 - (y / δ) ^ 2) :=
      contDiff_const.sub ((contDiff_id.div_const δ).pow 2)
    exact Real.contDiff_exp.contDiffAt.comp t (contDiffAt_const.div hq.contDiffAt hut)
  have hd1_pt : ∀ t : ℝ, |t| < δ → deriv g_raw t = g_raw t * (-2 * β * (t / δ) / (δ * (1 - (t / δ) ^ 2) ^ 2)) :=
    fun t ht => by
      have hut : 0 < 1 - (t / δ) ^ 2 := by
        have : |t / δ| < 1 := by rw [abs_div, abs_of_pos hδ]; exact (div_lt_one hδ).mpr ht
        nlinarith only [sq_abs (t / δ), this, abs_nonneg (t / δ)]
      have hden : HasDerivAt (fun y : ℝ => 1 - (y / δ) ^ 2) (-2 * (t / δ) / δ) t := by
        have h := (((hasDerivAt_id t).div_const δ).pow 2).const_sub 1
        exact h.congr_deriv (by simp only [id_eq, show (2 : ℕ) - 1 = 1 by norm_num, pow_one, Nat.cast_ofNat]; field_simp [hδ.ne'])
      have hh : HasDerivAt (fun y : ℝ => -β / (1 - (y / δ) ^ 2)) (-2 * β * (t / δ) / (δ * (1 - (t / δ) ^ 2) ^ 2)) t := by
        have h := (hasDerivAt_const t (-β)).div hden hut.ne'
        exact h.congr_deriv (by field_simp [hδ.ne', hut.ne']; ring)
      have he : HasDerivAt g_raw _ t := (Real.hasDerivAt_exp _).comp t hh
      exact he.deriv
  refine ⟨hu_pos, hcd_pt θ hθ, hd1_pt θ hθ, ?_⟩
  have hev : deriv g_raw =ᶠ[nhds θ] fun t => g_raw t * (-2 * β * (t / δ) / (δ * (1 - (t / δ) ^ 2) ^ 2)) :=
    Filter.eventually_of_mem (continuous_abs.continuousAt.eventually (gt_mem_nhds hθ)) fun t ht => hd1_pt t ht
  have hg1 : HasDerivAt g_raw (g_raw θ * (-2 * β * s / (δ * u ^ 2))) θ := by
    rw [← hd1_pt θ hθ]; exact ((hcd_pt θ hθ).differentiableAt smTop_ne_zero).hasDerivAt
  have hden : HasDerivAt (fun t : ℝ => 1 - (t / δ) ^ 2) (-2 * s / δ) θ := by
    have h := (((hasDerivAt_id θ).div_const δ).pow 2).const_sub 1
    exact h.congr_deriv (by simp only [id_eq]; dsimp [s]; field_simp [hδ.ne'])
  have hnum : HasDerivAt (fun t : ℝ => -2 * β * (t / δ)) (-2 * β / δ) θ :=
    (((hasDerivAt_id θ).div_const δ).const_mul (-2 * β)).congr_deriv (by ring)
  have hfrac : HasDerivAt (fun t : ℝ => -2 * β * (t / δ) / (δ * (1 - (t / δ) ^ 2) ^ 2))
      (-2 * β * (1 + 3 * s ^ 2) / (δ ^ 2 * u ^ 3)) θ := by
    have hd := (hden.pow 2).const_mul δ
    have h : HasDerivAt (fun t : ℝ => -2 * β * (t / δ) / (δ * (1 - (t / δ) ^ 2) ^ 2)) _ θ :=
      hnum.div hd (mul_ne_zero hδ.ne' (pow_ne_zero 2 hu_pos.ne'))
    refine h.congr_deriv ?_
    change ((-2 * β / δ) * (δ * u ^ 2) - (-2 * β * s) * (δ * (↑2 * u ^ (2 - 1) * (-2 * s / δ)))) / (δ * u ^ 2) ^ 2 = _
    have hu_eq : u = 1 - s ^ 2 := rfl
    field_simp [hδ.ne', hu_pos.ne']; rw [hu_eq]; ring
  have hm : HasDerivAt (fun t : ℝ => g_raw t * (-2 * β * (t / δ) / (δ * (1 - (t / δ) ^ 2) ^ 2))) _ θ :=
    hg1.mul hfrac
  rw [(hm.congr_of_eventuallyEq hev).deriv]
  change g_raw θ * (-2 * β * s / (δ * u ^ 2)) * (-2 * β * s / (δ * u ^ 2)) +
      g_raw θ * (-2 * β * (1 + 3 * s ^ 2) / (δ ^ 2 * u ^ 3)) = _
  field_simp [hδ.ne', hu_pos.ne']; ring

private lemma cone_bump_cont {β δ : ℝ} (hβ_pos : 0 < β) (hδ_pos : 0 < δ) :
    Continuous (fun θ : ℝ => if |θ| < δ then Real.exp (-β / (1 - (θ / δ) ^ 2)) else 0) := by
  let g : ℝ → ℝ := fun θ => if |θ| < δ then Real.exp (-β / (1 - (θ / δ) ^ 2)) else 0
  change Continuous g
  refine continuous_iff_continuousAt.mpr fun θ => ?_
  by_cases hlt : |θ| < δ
  · have h1 : 1 - (θ / δ) ^ 2 ≠ 0 := by
      have : |θ / δ| < 1 := by rw [abs_div, abs_of_pos hδ_pos]; exact (div_lt_one hδ_pos).mpr hlt
      have : (θ / δ) ^ 2 < 1 := by nlinarith only [sq_abs (θ / δ), this, abs_nonneg (θ / δ)]
      linarith only [this]
    have hev : g =ᶠ[nhds θ] fun t => Real.exp (-β / (1 - (t / δ) ^ 2)) :=
      Filter.eventually_of_mem ((continuous_abs.continuousAt.eventually (gt_mem_nhds hlt)))
        fun t ht => ite_eq_left_iff.mpr fun h => absurd ht h
    exact ContinuousAt.congr (by fun_prop (disch := assumption)) hev.symm
  · by_cases hgt : δ < |θ|
    · have hev : g =ᶠ[nhds θ] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (continuous_abs.continuousAt.eventually (lt_mem_nhds hgt))
          fun t ht => ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr ht.le)
      exact continuousAt_const.congr hev.symm
    · have heq : |θ| = δ := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      rw [Metric.continuousAt_iff]; intro ε hε
      rw [show g θ = 0 from ite_eq_right_iff.mpr fun h => absurd h hlt]
      let M : ℝ := max 1 (Real.log (ε⁻¹) + 1)
      have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
      let γ : ℝ := min (δ / 2) (δ ^ 2 * β / (2 * δ * M))
      refine ⟨γ, lt_min (half_pos hδ_pos) (by positivity), fun t ht => ?_⟩
      rw [Real.dist_eq, sub_zero]
      by_cases htl : |t| < δ
      · rw [show g t = Real.exp (-β / (1 - (t / δ) ^ 2)) from ite_eq_left_iff.mpr fun h => absurd htl h, abs_of_pos (Real.exp_pos _)]
        have hu_pos : 0 < 1 - (t / δ) ^ 2 := by
          have : |t / δ| < 1 := by rw [abs_div, abs_of_pos hδ_pos]; exact (div_lt_one hδ_pos).mpr htl
          nlinarith only [sq_abs (t / δ), this, abs_nonneg (t / δ)]
        have hgap : δ - |t| < γ := by
          have := abs_sub_abs_le_abs_sub θ t
          rw [heq, abs_sub_comm] at this
          linarith only [this, Real.dist_eq t θ ▸ ht]
        have hu_le : 1 - (t / δ) ^ 2 ≤ 2 * (δ - |t|) / δ := by
          have h1 : 1 - (t / δ) ^ 2 = (δ - |t|) * (δ + |t|) / δ ^ 2 := by
            have : (t / δ) ^ 2 = |t| ^ 2 / δ ^ 2 := by rw [div_pow, sq_abs]
            rw [this]; field_simp [hδ_pos.ne']; ring
          rw [h1]
          calc (δ - |t|) * (δ + |t|) / δ ^ 2 ≤ (δ - |t|) * (2 * δ) / δ ^ 2 :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [htl]) (by linarith only [htl])) (sq_nonneg δ)
            _ = 2 * (δ - |t|) / δ := by field_simp [hδ_pos.ne']
        have hu_lt : 1 - (t / δ) ^ 2 < β / M := by
          have hγ_le : γ ≤ δ ^ 2 * β / (2 * δ * M) := min_le_right _ _
          have h1 : 2 * (δ - |t|) / δ < 2 * (δ ^ 2 * β / (2 * δ * M)) / δ :=
            div_lt_div_of_pos_right (by linarith only [hgap, hγ_le]) hδ_pos
          have h2 : 2 * (δ ^ 2 * β / (2 * δ * M)) / δ = β / M := by field_simp [hδ_pos.ne', hM_pos.ne']
          linarith only [hu_le, h1, h2]
        have hdiv : M < β / (1 - (t / δ) ^ 2) :=
          (lt_div_iff₀ hu_pos).mpr (by linarith only [(lt_div_iff₀ hM_pos).mp hu_lt])
        have hlog : Real.log ε⁻¹ < β / (1 - (t / δ) ^ 2) := by
          linarith only [hdiv, le_max_right (1 : ℝ) (Real.log ε⁻¹ + 1)]
        have hexp := Real.exp_lt_exp.mpr (by rw [neg_div]; linarith only [hlog] : -β / (1 - (t / δ) ^ 2) < -Real.log ε⁻¹)
        rwa [Real.exp_neg, Real.exp_log (inv_pos.mpr hε), inv_inv] at hexp
      · rw [show g t = 0 from ite_eq_right_iff.mpr fun h => absurd h htl, abs_zero]; exact hε

private lemma cone_sector_closed {r_lo r_hi δ : ℝ} (hr_lo : 0 < r_lo) (hδ_pos : 0 < δ)
    (hδ_lt : δ < Real.pi / 4) :
    IsClosed {z : ℂ | 0 < z.re ∧ r_lo ≤ ‖z‖ ∧ ‖z‖ ≤ r_hi ∧ |Real.arctan (z.im / z.re)| ≤ δ} := by
  have hcos_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hδ_pos, Real.pi_pos], by linarith only [hδ_lt, Real.pi_pos]⟩
  refine isClosed_iff_forall_filter.mpr fun w l _ hl hle => ?_
  have hl_mem := Filter.le_principal_iff.mp hl
  have hl_re : ∀ᶠ z in l, Real.cos δ * r_lo ≤ z.re := by
    filter_upwards [hl_mem] with z hz
    have htan : |z.im / z.re| ≤ Real.tan δ := by
      have h := Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith only [abs_nonneg (Real.arctan (z.im / z.re)), Real.pi_pos],
         by linarith only [hδ_lt, Real.pi_pos, hz.2.2.2]⟩
        ⟨by linarith only [hδ_pos, Real.pi_pos],
         by linarith only [hδ_lt, Real.pi_pos]⟩ hz.2.2.2
      have : Real.tan |Real.arctan (z.im / z.re)| = |z.im / z.re| := by
        by_cases hn : 0 ≤ Real.arctan (z.im / z.re)
        · have hnn : 0 ≤ z.im / z.re := by
            by_contra hc; push Not at hc; linarith only [hn, Real.arctan_lt_zero.mpr hc]
          rw [abs_of_nonneg hn, Real.tan_arctan, abs_of_nonneg hnn]
        · push Not at hn; rw [abs_of_neg hn, Real.tan_neg, Real.tan_arctan, abs_of_neg (by rwa [Real.arctan_lt_zero] at hn)]
      rwa [this] at h
    have hns : r_lo ^ 2 ≤ z.re ^ 2 + z.im ^ 2 := by
      have h1 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      rw [h1]; nlinarith only [hz.2.1, hr_lo]
    have hsq : z.im ^ 2 ≤ (Real.tan δ) ^ 2 * z.re ^ 2 := by
      have := abs_le.mp (show |z.im| ≤ Real.tan δ * z.re by
        rw [abs_div, abs_of_pos hz.1, div_le_iff₀ hz.1] at htan; exact htan)
      have ht_nn : 0 ≤ Real.tan δ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hδ_pos.le (by linarith only [hδ_lt, Real.pi_pos])
      nlinarith only [sq_abs z.im, this.1, this.2, hz.1, ht_nn]
    have hsec : 1 + Real.tan δ ^ 2 = (Real.cos δ)⁻¹ ^ 2 := by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne']; linarith only [Real.cos_sq_add_sin_sq δ]
    have hre2 : (Real.cos δ * r_lo) ^ 2 ≤ z.re ^ 2 := by
      have : r_lo ^ 2 ≤ (1 + Real.tan δ ^ 2) * z.re ^ 2 := by linarith only [hns, hsq]
      rw [hsec] at this
      have := mul_le_mul_of_nonneg_left this (sq_nonneg (Real.cos δ))
      have hcan : (Real.cos δ) ^ 2 * ((Real.cos δ)⁻¹ ^ 2 * z.re ^ 2) = z.re ^ 2 := by
        field_simp [hcos_pos.ne']
      linarith only [this, hcan]
    nlinarith only [hre2, (show 0 ≤ Real.cos δ * r_lo by positivity), (show 0 ≤ z.re by linarith only [hz.1])]
  have hre_ge : Real.cos δ * r_lo ≤ w.re := ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.mono_left hle) hl_re
  have hw_re : 0 < w.re := lt_of_lt_of_le (mul_pos hcos_pos hr_lo) hre_ge
  have hw_lo : r_lo ≤ ‖w‖ := ge_of_tendsto (continuous_norm.continuousAt.tendsto.mono_left hle) (Filter.Eventually.mono hl_mem fun z hz => hz.2.1)
  have hw_hi : ‖w‖ ≤ r_hi := le_of_tendsto (continuous_norm.continuousAt.tendsto.mono_left hle) (Filter.Eventually.mono hl_mem fun z hz => hz.2.2.1)
  have hw_a : |Real.arctan (w.im / w.re)| ≤ δ := le_of_tendsto
    (((continuous_abs.comp Real.continuous_arctan).continuousAt.comp
      (Complex.continuous_im.continuousAt.div Complex.continuous_re.continuousAt hw_re.ne')).tendsto.mono_left hle)
    (Filter.Eventually.mono hl_mem fun z hz => hz.2.2.2)
  exact ⟨hw_re, hw_lo, hw_hi, hw_a⟩

private lemma cone_Lv0_pos {R₂ δ C_d C_0 β : ℝ} {L : ℕ}
    (hδ_pos : 0 < δ) (hCd : 0 ≤ C_d) (hβ_pos : 0 < β)
    (hβ_big : 8 + 2 * C_d * δ < β) (hL_ge2 : 2 ≤ L)
    (hL_quad : C_d * (L : ℝ) + C_0 + (δ⁻¹ ^ 2 * β * 8 / (3 / 4) ^ 3 + C_d * δ⁻¹ * 2 * β / (3 / 4) ^ 2) < (L : ℝ) ^ 2)
    {c₁ c₂ c₀ : ℂ → ℝ}
    (hc₀_bd : ∀ z : ℂ, 0 < z.re → ‖z‖ < R₂ → |Real.arctan (z.im / z.re)| < δ → c₀ z ≤ C_0 / ‖z‖ ^ 2)
    (hcd_bd : ∀ z : ℂ, 0 < z.re → ‖z‖ < R₂ → |Real.arctan (z.im / z.re)| < δ →
      c₁ z ^ 2 + c₂ z ^ 2 ≤ C_d ^ 2 / ‖z‖ ^ 2)
    {z : ℂ} (hzx : 0 < z.re) (hcond : ‖z‖ < R₂) (hθ : |Real.arctan (z.im / z.re)| < δ) :
    let g : ℝ → ℝ := fun θ => if |θ| < δ then Real.exp (-β / (1 - (θ / δ) ^ 2)) else 0
    let v₀ : ℂ → ℝ := fun w => ‖w‖ ^ L * g (Real.arctan (w.im / w.re))
    0 < dx (dx v₀) z + dy (dy v₀) z + c₁ z * dx v₀ z + c₂ z * dy v₀ z - c₀ z * v₀ z := by
  intro g v₀
  let C_θ : ℝ := δ⁻¹ ^ 2 * β * 8 / (3 / 4) ^ 3 + C_d * δ⁻¹ * 2 * β / (3 / 4) ^ 2
  have hCθ_nn : 0 ≤ C_θ := by positivity
  let r := ‖z‖
  let θ := Real.arctan (z.im / z.re)
  let g_raw : ℝ → ℝ := fun t => Real.exp (-β / (1 - (t / δ) ^ 2))
  have hr_pos : 0 < r := lt_of_lt_of_le hzx (by have := Complex.abs_re_le_norm z; rwa [abs_of_pos hzx] at this)
  obtain ⟨hu_pos, hgr_cd, hgr_d1, hgr_d2⟩ := bump_exp_derivs (β := β) hδ_pos hθ
  have hg_ev : g =ᶠ[nhds θ] g_raw :=
    Filter.eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds (show θ ∈ {t : ℝ | |t| < δ} from hθ)) fun t ht =>
      ite_eq_left_iff.mpr fun h => absurd ht h
  have hg_cd : ContDiffAt ℝ smTop g θ := hgr_cd.congr_of_eventuallyEq hg_ev
  have hdg1 : deriv g θ = deriv g_raw θ := hg_ev.deriv_eq
  have hdg2 : deriv (deriv g) θ = deriv (deriv g_raw) θ :=
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem
      ((isOpen_lt continuous_abs continuous_const).mem_nhds (show θ ∈ {t : ℝ | |t| < δ} from hθ)) fun t ht =>
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem
        ((isOpen_lt continuous_abs continuous_const).mem_nhds (show t ∈ {y : ℝ | |y| < δ} from ht)) fun y hy =>
        ite_eq_left_iff.mpr fun h => absurd hy h))
  have hf_cd : ContDiffAt ℝ smTop (fun t : ℝ => t ^ L) r := (contDiff_id.pow L).contDiffAt
  obtain ⟨hvx, hvy, hlap⟩ := polar_laplacian_prod hzx hf_cd hg_cd
  have hdf1 : deriv (fun t : ℝ => t ^ L) r = (L : ℝ) * r ^ (L - 1) := by
    rw [(hasDerivAt_pow L r).deriv]
  have hdf2 : deriv (deriv (fun t : ℝ => t ^ L)) r = (L : ℝ) * ((L : ℝ) - 1) * r ^ (L - 2) := by
    have heq : deriv (fun t : ℝ => t ^ L) = fun t => (L : ℝ) * t ^ (L - 1) := funext fun t => (hasDerivAt_pow L t).deriv
    rw [heq, ((hasDerivAt_pow (L - 1) r).const_mul (L : ℝ)).deriv]
    have : L - 1 - 1 = L - 2 := by omega
    rw [this]; rw [show ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]]; ring
  have hpow_m2 : r ^ (L - 2) * r ^ 2 = r ^ L := by rw [← pow_add]; congr 1; omega
  have hlap' : dx (dx v₀) z + dy (dy v₀) z = r ^ (L - 2) * ((L : ℝ) ^ 2 * g θ + deriv (deriv g_raw) θ) := by
    rw [hlap, hdf1, hdf2, hdg2]
    have h1 : r ^ (L - 1) / r = r ^ (L - 2) := by
      field_simp [hr_pos.ne']; rw [mul_comm, ← pow_succ]; congr 1; omega
    have h2 : r ^ L / r ^ 2 = r ^ (L - 2) := by
      field_simp [hr_pos.ne']; rw [mul_comm]; exact hpow_m2.symm
    calc ((L : ℝ) * ((L : ℝ) - 1) * r ^ (L - 2) + (L : ℝ) * r ^ (L - 1) / r) * g θ +
          r ^ L / r ^ 2 * deriv (deriv g_raw) θ
        = ((L : ℝ) * ((L : ℝ) - 1) * r ^ (L - 2) + (L : ℝ) * r ^ (L - 2)) * g θ +
          r ^ (L - 2) * deriv (deriv g_raw) θ := by rw [show (L : ℝ) * r ^ (L - 1) / r = (L : ℝ) * (r ^ (L - 1) / r) by ring, h1, h2]
      _ = r ^ (L - 2) * ((L : ℝ) ^ 2 * g θ + deriv (deriv g_raw) θ) := by ring
  have hgrad_sq : dx v₀ z ^ 2 + dy v₀ z ^ 2 = r ^ (2 * L - 2) * ((L : ℝ) ^ 2 * g θ ^ 2 + deriv g_raw θ ^ 2) := by
    rw [hvx, hvy, hdf1, hdg1]
    have hns : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have h1 : (r ^ (L - 1)) ^ 2 = r ^ (2 * L - 2) := by rw [← pow_mul]; congr 1; omega
    have h2 : (r ^ L / r ^ 2) ^ 2 * r ^ 2 = r ^ (2 * L - 2) := by
      field_simp [hr_pos.ne']; rw [← pow_mul, ← pow_add]; congr 1; omega
    calc ((L : ℝ) * r ^ (L - 1) * g θ * (z.re / r) - r ^ L * deriv g_raw θ * (z.im / r ^ 2)) ^ 2 +
          ((L : ℝ) * r ^ (L - 1) * g θ * (z.im / r) + r ^ L * deriv g_raw θ * (z.re / r ^ 2)) ^ 2
        = ((L : ℝ) * r ^ (L - 1) * g θ) ^ 2 * ((z.re ^ 2 + z.im ^ 2) / r ^ 2) +
          (r ^ L / r ^ 2 * deriv g_raw θ) ^ 2 * (z.re ^ 2 + z.im ^ 2) := by ring
      _ = (r ^ (L - 1)) ^ 2 * ((L : ℝ) ^ 2 * g θ ^ 2) + (r ^ L / r ^ 2) ^ 2 * r ^ 2 * deriv g_raw θ ^ 2 := by
          rw [hns, div_self (pow_ne_zero 2 hr_pos.ne'), mul_one]; ring
      _ = r ^ (2 * L - 2) * ((L : ℝ) ^ 2 * g θ ^ 2 + deriv g_raw θ ^ 2) := by rw [h1, h2]; ring
  have hg_pos : 0 < g θ := by
    dsimp [g]; rw [ite_eq_left_iff.mpr fun h => absurd hθ h]; exact Real.exp_pos _
  have hg_eq_r : g θ = g_raw θ := ite_eq_left_iff.mpr fun h => absurd hθ h
  have hcd_term : -(C_d * r ^ (L - 2) * ((L : ℝ) * g θ + |deriv g_raw θ|)) ≤ c₁ z * dx v₀ z + c₂ z * dy v₀ z := by
    have hcs : (c₁ z * dx v₀ z + c₂ z * dy v₀ z) ^ 2 ≤ (c₁ z ^ 2 + c₂ z ^ 2) * (dx v₀ z ^ 2 + dy v₀ z ^ 2) := by
      nlinarith only [sq_nonneg (c₁ z * dy v₀ z - c₂ z * dx v₀ z)]
    have h1 : (c₁ z ^ 2 + c₂ z ^ 2) * (dx v₀ z ^ 2 + dy v₀ z ^ 2) ≤
        (C_d ^ 2 / r ^ 2) * (r ^ (2 * L - 2) * ((L : ℝ) ^ 2 * g θ ^ 2 + deriv g_raw θ ^ 2)) := by
      rw [← hgrad_sq]
      exact mul_le_mul_of_nonneg_right (hcd_bd z hzx hcond hθ) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hpow_r : r ^ (2 * L - 2) / r ^ 2 = (r ^ (L - 2)) ^ 2 := by
      field_simp [hr_pos.ne']; rw [← pow_mul, ← pow_add]; congr 1; omega
    have h2 : (C_d ^ 2 / r ^ 2) * (r ^ (2 * L - 2) * ((L : ℝ) ^ 2 * g θ ^ 2 + deriv g_raw θ ^ 2)) ≤
        (C_d * r ^ (L - 2) * ((L : ℝ) * g θ + |deriv g_raw θ|)) ^ 2 := by
      have heq : (C_d ^ 2 / r ^ 2) * (r ^ (2 * L - 2) * ((L : ℝ) ^ 2 * g θ ^ 2 + deriv g_raw θ ^ 2)) =
          (C_d * r ^ (L - 2)) ^ 2 * ((L : ℝ) ^ 2 * g θ ^ 2 + |deriv g_raw θ| ^ 2) := by
        rw [sq_abs, show (C_d ^ 2 / r ^ 2) * (r ^ (2 * L - 2) * ((L : ℝ) ^ 2 * g θ ^ 2 + deriv g_raw θ ^ 2)) =
          C_d ^ 2 * (r ^ (2 * L - 2) / r ^ 2) * ((L : ℝ) ^ 2 * g θ ^ 2 + deriv g_raw θ ^ 2) by ring, hpow_r]; ring
      rw [heq]; nlinarith only [mul_nonneg (show 0 ≤ (L : ℝ) * g θ by positivity) (abs_nonneg (deriv g_raw θ)),
        sq_nonneg (C_d * r ^ (L - 2))]
    have hsq_le : (c₁ z * dx v₀ z + c₂ z * dy v₀ z) ^ 2 ≤ (C_d * r ^ (L - 2) * ((L : ℝ) * g θ + |deriv g_raw θ|)) ^ 2 :=
      hcs.trans (h1.trans h2)
    have hnn : 0 ≤ C_d * r ^ (L - 2) * ((L : ℝ) * g θ + |deriv g_raw θ|) := by positivity
    nlinarith only [hsq_le, hnn]
  have hc0_term : c₀ z * v₀ z ≤ C_0 * r ^ (L - 2) * g θ := by
    dsimp [v₀]
    have h1 : c₀ z * (r ^ L * g θ) ≤ (C_0 / r ^ 2) * (r ^ L * g θ) :=
      mul_le_mul_of_nonneg_right (hc₀_bd z hzx hcond hθ) (by positivity)
    have h2 : (C_0 / r ^ 2) * (r ^ L * g θ) = C_0 * r ^ (L - 2) * g θ := by
      field_simp [hr_pos.ne']; rw [← hpow_m2]; ring
    linarith only [h1, h2]
  let s := θ / δ
  let u := 1 - s ^ 2
  have hθ_key : -C_θ * g θ ≤ deriv (deriv g_raw) θ - C_d * |deriv g_raw θ| := by
    rw [hgr_d1, hgr_d2]
    have hg_exp : Real.exp (-β / (1 - (θ / δ) ^ 2)) = g θ := hg_eq_r.symm
    change -C_θ * g θ ≤ Real.exp (-β / (1 - (θ / δ) ^ 2)) * (2 * β / (δ ^ 2 * u ^ 4) * (2 * β * s ^ 2 - (1 + 3 * s ^ 2) * u)) -
      C_d * |Real.exp (-β / (1 - (θ / δ) ^ 2)) * (-2 * β * s / (δ * u ^ 2))|
    rw [hg_exp, abs_mul, abs_of_pos hg_pos]
    have hs_abs : |s| < 1 := by dsimp [s]; rw [abs_div, abs_of_pos hδ_pos]; exact (div_lt_one hδ_pos).mpr hθ
    have hu_le1 : u ≤ 1 := by dsimp [u]; nlinarith only [sq_nonneg s]
    have hd1_abs : |-2 * β * s / (δ * u ^ 2)| = 2 * β * |s| / (δ * u ^ 2) := by
      rw [abs_div, abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), abs_of_pos hβ_pos,
          abs_of_pos (mul_pos hδ_pos (sq_pos_of_pos hu_pos))]; ring
    rw [hd1_abs]
    by_cases hhalf : 1 / 2 ≤ |s|
    · have hs2 : 1 / 4 ≤ s ^ 2 := by nlinarith only [sq_abs s, hhalf]
      have hu_le : u ≤ 3 / 4 := by dsimp [u]; linarith only [hs2]
      have h13 : 1 + 3 * s ^ 2 ≤ 4 := by nlinarith only [sq_abs s, hs_abs, abs_nonneg s]
      have hfac : (2 * β / (δ ^ 2 * u ^ 4) * (2 * β * s ^ 2 - (1 + 3 * s ^ 2) * u)) -
          C_d * (2 * β * |s| / (δ * u ^ 2)) =
          2 * β / (δ ^ 2 * u ^ 4) * (2 * β * s ^ 2 - (1 + 3 * s ^ 2) * u - C_d * δ * |s| * u ^ 2) := by
        field_simp [hδ_pos.ne', hu_pos.ne']
      have hpos_br : 0 ≤ 2 * β * s ^ 2 - (1 + 3 * s ^ 2) * u - C_d * δ * |s| * u ^ 2 := by
        have ha : β / 2 ≤ 2 * β * s ^ 2 := by nlinarith only [hs2, hβ_pos]
        have hb : (1 + 3 * s ^ 2) * u ≤ 3 := by nlinarith only [h13, hu_le, hu_pos]
        have hc : C_d * δ * |s| * u ^ 2 ≤ C_d * δ := by
          have hu2 : u ^ 2 ≤ 1 := by nlinarith only [hu_le1, hu_pos]
          have : |s| * u ^ 2 ≤ 1 := by nlinarith only [hs_abs, hu2, abs_nonneg s]
          nlinarith only [this, mul_nonneg hCd hδ_pos.le]
        linarith only [ha, hb, hc, hβ_big]
      have hnn : 0 ≤ g θ * (2 * β / (δ ^ 2 * u ^ 4) * (2 * β * s ^ 2 - (1 + 3 * s ^ 2) * u)) -
          C_d * (g θ * (2 * β * |s| / (δ * u ^ 2))) := by
        calc 0 ≤ g θ * (2 * β / (δ ^ 2 * u ^ 4) * (2 * β * s ^ 2 - (1 + 3 * s ^ 2) * u - C_d * δ * |s| * u ^ 2)) := by positivity
          _ = _ := by rw [← hfac]; ring
      linarith only [hnn, mul_nonneg hCθ_nn hg_pos.le]
    · push Not at hhalf
      have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith only [sq_abs s, hhalf, abs_nonneg s]
      have hu_ge : 3 / 4 ≤ u := by dsimp [u]; linarith only [hs2]
      have ht1 : -(δ⁻¹ ^ 2 * β * 8 / (3 / 4) ^ 3) ≤ 2 * β / (δ ^ 2 * u ^ 4) * (2 * β * s ^ 2 - (1 + 3 * s ^ 2) * u) := by
        have hbr : -(4 * u) ≤ 2 * β * s ^ 2 - (1 + 3 * s ^ 2) * u := by
          nlinarith only [sq_nonneg s, hβ_pos, hs2, hu_pos]
        have h1 : 2 * β / (δ ^ 2 * u ^ 4) * (-(4 * u)) ≤ 2 * β / (δ ^ 2 * u ^ 4) * (2 * β * s ^ 2 - (1 + 3 * s ^ 2) * u) :=
          mul_le_mul_of_nonneg_left hbr (by positivity)
        have h2 : 2 * β / (δ ^ 2 * u ^ 4) * (-(4 * u)) = -(δ⁻¹ ^ 2 * β * 8 / u ^ 3) := by
          field_simp [hδ_pos.ne', hu_pos.ne']; ring
        have h3 : δ⁻¹ ^ 2 * β * 8 / u ^ 3 ≤ δ⁻¹ ^ 2 * β * 8 / (3 / 4) ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by norm_num) hu_ge 3)
        linarith only [h1, h2, h3]
      have ht2 : C_d * (2 * β * |s| / (δ * u ^ 2)) ≤ C_d * δ⁻¹ * 2 * β / (3 / 4) ^ 2 := by
        have h1 : 2 * β * |s| / (δ * u ^ 2) ≤ 2 * β / (δ * u ^ 2) :=
          div_le_div_of_nonneg_right (by nlinarith only [hs_abs, hβ_pos]) (by positivity)
        have h2 : 2 * β / (δ * u ^ 2) ≤ 2 * β / (δ * (3 / 4) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hu_ge 2) hδ_pos.le)
        have h3 : C_d * (2 * β / (δ * (3 / 4) ^ 2)) = C_d * δ⁻¹ * 2 * β / (3 / 4) ^ 2 := by
          field_simp [hδ_pos.ne']
        linarith only [mul_le_mul_of_nonneg_left (h1.trans h2) hCd, h3]
      dsimp [C_θ]; nlinarith only [ht1, ht2, hg_pos]
  rw [hlap']
  have hmid : r ^ (L - 2) * g θ * ((L : ℝ) ^ 2 - C_d * (L : ℝ) - C_0 - C_θ) ≤
      r ^ (L - 2) * ((L : ℝ) ^ 2 * g θ + deriv (deriv g_raw) θ) +
      (-(C_d * r ^ (L - 2) * ((L : ℝ) * g θ + |deriv g_raw θ|))) - C_0 * r ^ (L - 2) * g θ := by
    nlinarith only [mul_le_mul_of_nonneg_left hθ_key (pow_nonneg hr_pos.le (L - 2))]
  have hpos : 0 < r ^ (L - 2) * g θ * ((L : ℝ) ^ 2 - C_d * (L : ℝ) - C_0 - C_θ) :=
    mul_pos (mul_pos (pow_pos hr_pos _) hg_pos) (by dsimp only [C_θ]; linarith only [hL_quad])
  linarith only [hcd_term, hc0_term, hmid, hpos]

private lemma cone_Lv_neg {c₁ c₂ c₀ b v₀ : ℂ → ℝ} {c_v ε : ℝ} {z : ℂ}
    (hb : ContDiff ℝ smTop b) (hv0_at : ContDiffAt ℝ smTop v₀ z)
    (hcv_pos : 0 < c_v) (hε : 0 < ε) (hc0_gt : 0 < c₀ z)
    (hb_eq : dx (dx b) z + dy (dy b) z + c₁ z * dx b z + c₂ z * dy b z - c₀ z * b z = 0)
    (hL_gt : 0 < dx (dx v₀) z + dy (dy v₀) z + c₁ z * dx v₀ z + c₂ z * dy v₀ z - c₀ z * v₀ z) :
    let v : ℂ → ℝ := fun w => b w - (c_v * v₀ w - ε)
    dx (dx v) z + dy (dy v) z + c₁ z * dx v z + c₂ z * dy v z - c₀ z * v z < 0 := by
  intro v
  have hv0_ev : ∀ᶠ w in nhds z, ContDiffAt ℝ 2 v₀ w :=
    (hv0_at.of_le two_le_smTop).eventually (by decide)
  have hdx_eq : ∀ᶠ w in nhds z, dx v w = dx b w - c_v * dx v₀ w :=
    (hv0_ev.mono fun w hw => hw.differentiableAt (by norm_num)).mono fun w hw => by
      have hbd := hb.differentiable smTop_ne_zero w
      have hsub : DifferentiableAt ℝ (fun u => c_v * v₀ u - ε) w := (hw.const_mul c_v).sub_const ε
      change dx (b - fun u => c_v * v₀ u - ε) w = _
      rw [dx_eq_fderiv (hbd.sub hsub), fderiv_sub hbd hsub, fderiv_sub_const, fderiv_const_mul hw,
          sub_apply, smul_apply, smul_eq_mul, ← dx_eq_fderiv hbd, ← dx_eq_fderiv hw]
  have hdy_eq : ∀ᶠ w in nhds z, dy v w = dy b w - c_v * dy v₀ w :=
    (hv0_ev.mono fun w hw => hw.differentiableAt (by norm_num)).mono fun w hw => by
      have hbd := hb.differentiable smTop_ne_zero w
      have hsub : DifferentiableAt ℝ (fun u => c_v * v₀ u - ε) w := (hw.const_mul c_v).sub_const ε
      change dy (b - fun u => c_v * v₀ u - ε) w = _
      rw [dy_eq_fderiv (hbd.sub hsub), fderiv_sub hbd hsub, fderiv_sub_const, fderiv_const_mul hw,
          sub_apply, smul_apply, smul_eq_mul, ← dy_eq_fderiv hbd, ← dy_eq_fderiv hw]
  have hvx : dx v z = dx b z - c_v * dx v₀ z := hdx_eq.self_of_nhds
  have hvy : dy v z = dy b z - c_v * dy v₀ z := hdy_eq.self_of_nhds
  have hvxx : dx (dx v) z = dx (dx b) z - c_v * dx (dx v₀) z := by
    have hdx0_at : ContDiffAt ℝ 1 (dx v₀) z :=
      (((hv0_at.of_le two_le_smTop).fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const (c := (1 : ℂ)))).congr_of_eventuallyEq
        ((hv0_ev.mono fun w hw => hw.differentiableAt (by norm_num)).mono fun w hw => dx_eq_fderiv hw)
    have hdb : DifferentiableAt ℝ (dx b) z := (contDiff_dx hb).differentiable smTop_ne_zero z
    have hd0 : DifferentiableAt ℝ (dx v₀) z := hdx0_at.differentiableAt one_ne_zero
    have hdv : DifferentiableAt ℝ (dx v) z := (hdb.sub (hd0.const_mul c_v)).congr_of_eventuallyEq hdx_eq
    rw [dx_eq_fderiv hdv, (Filter.EventuallyEq.fderiv_eq (show dx v =ᶠ[nhds z] fun w => dx b w - c_v * dx v₀ w from hdx_eq))]
    change fderiv ℝ (dx b - fun w => c_v * dx v₀ w) z 1 = _
    rw [fderiv_sub hdb (hd0.const_mul c_v),
        fderiv_const_mul hd0, sub_apply, smul_apply, smul_eq_mul,
        ← dx_eq_fderiv hdb, ← dx_eq_fderiv hd0]
  have hvyy : dy (dy v) z = dy (dy b) z - c_v * dy (dy v₀) z := by
    have hdy0_at : ContDiffAt ℝ 1 (dy v₀) z :=
      (((hv0_at.of_le two_le_smTop).fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const (c := Complex.I))).congr_of_eventuallyEq
        ((hv0_ev.mono fun w hw => hw.differentiableAt (by norm_num)).mono fun w hw => dy_eq_fderiv hw)
    have hdb : DifferentiableAt ℝ (dy b) z := (contDiff_dy hb).differentiable smTop_ne_zero z
    have hd0 : DifferentiableAt ℝ (dy v₀) z := hdy0_at.differentiableAt one_ne_zero
    have hdv : DifferentiableAt ℝ (dy v) z := (hdb.sub (hd0.const_mul c_v)).congr_of_eventuallyEq hdy_eq
    rw [dy_eq_fderiv hdv, (Filter.EventuallyEq.fderiv_eq (show dy v =ᶠ[nhds z] fun w => dy b w - c_v * dy v₀ w from hdy_eq))]
    change fderiv ℝ (dy b - fun w => c_v * dy v₀ w) z Complex.I = _
    rw [fderiv_sub hdb (hd0.const_mul c_v),
        fderiv_const_mul hd0, sub_apply, smul_apply, smul_eq_mul,
        ← dy_eq_fderiv hdb, ← dy_eq_fderiv hd0]
  rw [hvx, hvy, hvxx, hvyy]
  dsimp [v]
  nlinarith only [hb_eq, mul_pos hcv_pos hL_gt, mul_pos hc0_gt hε]

lemma cone_lower_bound_origin {R₂ δ C_d C_0 : ℝ}
    (hR₂ : 0 < R₂) (hδ_pos : 0 < δ) (hδ_lt : δ < Real.pi / 4) (hCd : 0 ≤ C_d) (hC0 : 0 ≤ C_0)
    {c₁ c₂ c₀ b : ℂ → ℝ} (hb : ContDiff ℝ smTop b)
    (hb_nn : ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ R₂ → |Real.arctan (z.im / z.re)| ≤ δ → 0 ≤ b z)
    (hb_top : ∀ z : ℂ, 0 < z.re → ‖z‖ = R₂ → |Real.arctan (z.im / z.re)| ≤ δ → 0 < b z)
    (hc₀_pos : ∀ z : ℂ, 0 < z.re → ‖z‖ < R₂ → |Real.arctan (z.im / z.re)| < δ → 0 < c₀ z)
    (hc₀_bd : ∀ z : ℂ, 0 < z.re → ‖z‖ < R₂ → |Real.arctan (z.im / z.re)| < δ → c₀ z ≤ C_0 / ‖z‖ ^ 2)
    (hcd_bd : ∀ z : ℂ, 0 < z.re → ‖z‖ < R₂ → |Real.arctan (z.im / z.re)| < δ →
      c₁ z ^ 2 + c₂ z ^ 2 ≤ C_d ^ 2 / ‖z‖ ^ 2)
    (hpde : ∀ z : ℂ, 0 < z.re → ‖z‖ < R₂ → |Real.arctan (z.im / z.re)| < δ →
      dx (dx b) z + dy (dy b) z + c₁ z * dx b z + c₂ z * dy b z - c₀ z * b z = 0) :
    ∃ (c_v : ℝ) (L : ℕ), 0 < c_v ∧ 1 ≤ L ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ R₂ → c_v * ρ ^ L ≤ b (ρ : ℂ) := by
  let β : ℝ := max 1 (8 + 2 * C_d * δ + 1)
  have hβ_ge1 : 1 ≤ β := le_max_left _ _
  have hβ_pos : 0 < β := lt_of_lt_of_le one_pos hβ_ge1
  have hβ_big : 8 + 2 * C_d * δ < β := by linarith only [le_max_right (1 : ℝ) (8 + 2 * C_d * δ + 1)]
  let C_θ : ℝ := δ⁻¹ ^ 2 * β * 8 / (3 / 4) ^ 3 + C_d * δ⁻¹ * 2 * β / (3 / 4) ^ 2
  have hCθ_nn : 0 ≤ C_θ := by positivity
  let L : ℕ := max 2 (Nat.ceil (C_d + C_0 + C_θ + 1))
  have hL_ge2 : 2 ≤ L := le_max_left _ _
  have hL_real : C_d + C_0 + C_θ < (L : ℝ) := by
    have h1 : (Nat.ceil (C_d + C_0 + C_θ + 1) : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_max_right 2 _
    have h2 : C_d + C_0 + C_θ + 1 ≤ (Nat.ceil (C_d + C_0 + C_θ + 1) : ℝ) := Nat.le_ceil _
    linarith only [h1, h2]
  have hL_quad : C_d * (L : ℝ) + C_0 + C_θ < (L : ℝ) ^ 2 := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    nlinarith only [hL_real, hL1, hC0, hCθ_nn]
  let g : ℝ → ℝ := fun θ => if |θ| < δ then Real.exp (-β / (1 - (θ / δ) ^ 2)) else 0
  have hg_cont : Continuous g := cone_bump_cont hβ_pos hδ_pos
  have hg_le1 : ∀ θ : ℝ, g θ ≤ 1 := fun θ => by
    dsimp [g]; split_ifs with h
    · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith only [hβ_pos]) (by
        have : |θ / δ| < 1 := by rw [abs_div, abs_of_pos hδ_pos]; exact (div_lt_one hδ_pos).mpr h
        nlinarith only [sq_abs (θ / δ), this, abs_nonneg (θ / δ)]))
    · exact zero_le_one
  let v₀ : ℂ → ℝ := fun z => ‖z‖ ^ L * g (Real.arctan (z.im / z.re))
  have hLv₀_pos : ∀ z : ℂ, 0 < z.re → ‖z‖ < R₂ → |Real.arctan (z.im / z.re)| < δ →
      0 < dx (dx v₀) z + dy (dy v₀) z + c₁ z * dx v₀ z + c₂ z * dy v₀ z - c₀ z * v₀ z :=
    fun _ hzx hcond hθ => cone_Lv0_pos hδ_pos hCd hβ_pos hβ_big hL_ge2 hL_quad hc₀_bd hcd_bd hzx hcond hθ
  -- Top arc minimum of `b`
  let topArc : Set ℂ := {z : ℂ | 0 < z.re ∧ ‖z‖ = R₂ ∧ |Real.arctan (z.im / z.re)| ≤ δ}
  have htop_cl : IsClosed topArc := by
    have heq : topArc = {z : ℂ | 0 < z.re ∧ R₂ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂ ∧ |Real.arctan (z.im / z.re)| ≤ δ} := by
      ext z; constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2.ge, h2.le, h3⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, le_antisymm h3 h2, h4⟩
    rw [heq]; exact cone_sector_closed hR₂ hδ_pos hδ_lt
  have htop_cpct : IsCompact topArc :=
    (isCompact_closedBall (0 : ℂ) R₂).of_isClosed_subset htop_cl fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right, hz.2.1]
  have htop_ne : topArc.Nonempty := ⟨(R₂ : ℂ), by
    refine ⟨by simpa using hR₂, by simp [abs_of_pos hR₂], by simp [hδ_pos.le]⟩⟩
  obtain ⟨zm, hzm, hmin_top⟩ := htop_cpct.exists_isMinOn htop_ne hb.continuous.continuousOn
  have hbm_pos : 0 < b zm := hb_top zm hzm.1 hzm.2.1 hzm.2.2
  let c_v : ℝ := b zm / R₂ ^ L
  have hcv_pos : 0 < c_v := div_pos hbm_pos (pow_pos hR₂ L)
  refine ⟨c_v * Real.exp (-β), L, mul_pos hcv_pos (Real.exp_pos _), by omega, fun ρ hρ0 hρR => ?_⟩
  by_cases heq : ρ = R₂
  · subst heq
    have hmem : (ρ : ℂ) ∈ topArc := ⟨by simpa using hρ0, by simp [abs_of_pos hρ0], by simp [hδ_pos.le]⟩
    have h1 : b zm ≤ b (ρ : ℂ) := hmin_top hmem
    have h2 : c_v * ρ ^ L = b zm := div_mul_cancel₀ _ (pow_ne_zero L hρ0.ne')
    have h3 : Real.exp (-β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hβ_pos])
    calc c_v * Real.exp (-β) * ρ ^ L = c_v * ρ ^ L * Real.exp (-β) := by ring
      _ ≤ b zm * 1 := by rw [h2]; exact mul_le_mul_of_nonneg_left h3 hbm_pos.le
      _ ≤ b (ρ : ℂ) := by linarith only [h1]
  have hρ_lt : ρ < R₂ := lt_of_le_of_ne hρR heq
  suffices h : ∀ ε > 0, c_v * Real.exp (-β) * ρ ^ L - ε ≤ b (ρ : ℂ) by
    by_contra hlt; push Not at hlt
    have := h ((c_v * Real.exp (-β) * ρ ^ L - b (ρ : ℂ)) / 2) (by linarith only [hlt])
    linarith only [this, hlt]
  intro ε hε
  let ρ_ε : ℝ := min (ρ / 2) ((ε / (2 * c_v)) ^ ((L : ℝ)⁻¹))
  have hρε_pos : 0 < ρ_ε := lt_min (half_pos hρ0) (Real.rpow_pos_of_pos (div_pos hε (by linarith only [hcv_pos])) _)
  have hρε_lt : ρ_ε < ρ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ0)
  have hρε_pow : c_v * ρ_ε ^ L ≤ ε / 2 := by
    have hle : ρ_ε ≤ (ε / (2 * c_v)) ^ ((L : ℝ)⁻¹) := min_le_right _ _
    have h1 : ρ_ε ^ L ≤ ((ε / (2 * c_v)) ^ ((L : ℝ)⁻¹)) ^ L := pow_le_pow_left₀ hρε_pos.le hle L
    have h2 : ((ε / (2 * c_v)) ^ ((L : ℝ)⁻¹)) ^ L = ε / (2 * c_v) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hε (by linarith only [hcv_pos])).le,
          inv_mul_cancel₀ (by exact_mod_cast (show L ≠ 0 by omega)), Real.rpow_one]
    rw [h2] at h1
    have := mul_le_mul_of_nonneg_left h1 hcv_pos.le
    have hcan : c_v * (ε / (2 * c_v)) = ε / 2 := by field_simp [hcv_pos.ne']
    linarith only [this, hcan]
  let K_ε : Set ℂ := {z : ℂ | 0 < z.re ∧ ρ_ε < ‖z‖ ∧ ‖z‖ < R₂ ∧ |Real.arctan (z.im / z.re)| < δ}
  have hKε_open : IsOpen K_ε := by
    rw [isOpen_iff_mem_nhds]; intro z hz
    have hre := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show z ∈ {w : ℂ | 0 < w.re} from hz.1)
    have hlo := (isOpen_lt continuous_const continuous_norm).mem_nhds (show z ∈ {w : ℂ | ρ_ε < ‖w‖} from hz.2.1)
    have hhi := (isOpen_lt continuous_norm continuous_const).mem_nhds (show z ∈ {w : ℂ | ‖w‖ < R₂} from hz.2.2.1)
    have hθ_c : ContinuousAt (fun w : ℂ => |Real.arctan (w.im / w.re)|) z :=
      (continuous_abs.comp Real.continuous_arctan).continuousAt.comp
        (Complex.continuous_im.continuousAt.div Complex.continuous_re.continuousAt hz.1.ne')
    exact Filter.inter_mem hre (Filter.inter_mem hlo (Filter.inter_mem hhi (hθ_c.eventually (gt_mem_nhds hz.2.2.2))))
  have hKε_cl_sub : closure K_ε ⊆ {z : ℂ | 0 < z.re ∧ ρ_ε ≤ ‖z‖ ∧ ‖z‖ ≤ R₂ ∧ |Real.arctan (z.im / z.re)| ≤ δ} :=
    closure_minimal (fun z hz => ⟨hz.1, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩)
      (cone_sector_closed hρε_pos hδ_pos hδ_lt)
  have hKε_cpct : IsCompact (closure K_ε) := by
    have hsub : closure K_ε ⊆ Metric.closedBall (0 : ℂ) R₂ := fun z hz => by
      have hhi : ‖z‖ ≤ R₂ := (hKε_cl_sub hz).2.2.1
      rwa [Metric.mem_closedBall, dist_zero_right]
    exact (isCompact_closedBall (0 : ℂ) R₂).of_isClosed_subset isClosed_closure hsub
  let v : ℂ → ℝ := fun z => b z - (c_v * v₀ z - ε)
  have hv0_cd_on : ContDiffOn ℝ smTop v₀ K_ε := fun z hz => by
    have hns_pos : z.re ^ 2 + z.im ^ 2 ≠ 0 := by nlinarith only [hz.1, sq_nonneg z.im]
    have hnorm_cd : ContDiffAt ℝ smTop (fun w : ℂ => ‖w‖) z := by
      have hsq : ContDiff ℝ smTop (fun w : ℂ => w.re ^ 2 + w.im ^ 2) :=
        (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
      have heq : (fun w : ℂ => ‖w‖) = fun w => Real.sqrt (w.re ^ 2 + w.im ^ 2) :=
        funext fun w => by rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
      rw [heq]; exact (Real.contDiffAt_sqrt hns_pos).comp z hsq.contDiffAt
    have hg_cd : ContDiffAt ℝ smTop g (Real.arctan (z.im / z.re)) :=
      (bump_exp_derivs (β := β) hδ_pos hz.2.2.2).2.1.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds
          (show Real.arctan (z.im / z.re) ∈ {t : ℝ | |t| < δ} from hz.2.2.2))
          fun t ht => ite_eq_left_iff.mpr fun h => absurd ht h)
    have hθ_cd : ContDiffAt ℝ smTop (fun w : ℂ => Real.arctan (w.im / w.re)) z :=
      Real.contDiff_arctan.contDiffAt.comp z
        (Complex.imCLM.contDiff.contDiffAt.div Complex.reCLM.contDiff.contDiffAt hz.1.ne')
    exact ((hnorm_cd.pow L).mul (hg_cd.comp z hθ_cd)).contDiffWithinAt
  have hv_c : ContinuousOn v (closure K_ε) := fun z hz => by
    have hz' := hKε_cl_sub hz
    have hθ_c : ContinuousAt (fun w : ℂ => Real.arctan (w.im / w.re)) z :=
      Real.continuous_arctan.continuousAt.comp (Complex.continuous_im.continuousAt.div Complex.continuous_re.continuousAt hz'.1.ne')
    have hv0_c : ContinuousAt v₀ z := ((continuous_norm.pow L).continuousAt).mul (hg_cont.continuousAt.comp hθ_c)
    exact (hb.continuous.continuousAt.sub ((continuousAt_const.mul hv0_c).sub continuousAt_const)).continuousWithinAt
  have hfr_nn : ∀ z ∈ frontier K_ε, 0 ≤ v z := fun z hz => by
    have hz' := hKε_cl_sub hz.1
    have hnot : z ∉ K_ε := fun hm => hz.2 (by rw [hKε_open.interior_eq]; exact hm)
    dsimp [v]
    have hbz_nn : 0 ≤ b z := hb_nn z hz'.1 hz'.2.2.1 hz'.2.2.2
    by_cases h1 : ‖z‖ = ρ_ε
    · have hv0_le : v₀ z ≤ ρ_ε ^ L := by
        dsimp [v₀]; rw [h1]; exact mul_le_of_le_one_right (pow_nonneg hρε_pos.le L) (hg_le1 _)
      linarith only [hbz_nn, mul_le_mul_of_nonneg_left hv0_le hcv_pos.le, hρε_pow, hε]
    · by_cases h2 : ‖z‖ = R₂
      · have hv0_le : v₀ z ≤ R₂ ^ L := by
          dsimp [v₀]; rw [h2]; exact mul_le_of_le_one_right (pow_nonneg hR₂.le L) (hg_le1 _)
        have htop_le : b zm ≤ b z := hmin_top ⟨hz'.1, h2, hz'.2.2.2⟩
        have hcv_eq : c_v * R₂ ^ L = b zm := div_mul_cancel₀ _ (pow_ne_zero L hR₂.ne')
        linarith only [htop_le, mul_le_mul_of_nonneg_left hv0_le hcv_pos.le, hcv_eq, hε]
      · have ha : |Real.arctan (z.im / z.re)| = δ := by
          by_contra hne
          exact hnot ⟨hz'.1, lt_of_le_of_ne hz'.2.1 (Ne.symm h1), lt_of_le_of_ne hz'.2.2.1 h2, lt_of_le_of_ne hz'.2.2.2 hne⟩
        have hgz : g (Real.arctan (z.im / z.re)) = 0 :=
          ite_eq_right_iff.mpr fun h => absurd h (by rw [ha]; exact lt_irrefl _)
        dsimp [v₀]; rw [hgz, mul_zero, mul_zero]; linarith only [hbz_nn, hε]
  have hv_L_neg : ∀ z ∈ K_ε, dx (dx v) z + dy (dy v) z + c₁ z * dx v z + c₂ z * dy v z - c₀ z * v z < 0 :=
    fun z hz => cone_Lv_neg hb (hv0_cd_on.contDiffAt (hKε_open.mem_nhds hz)) hcv_pos hε
      (hc₀_pos z hz.1 hz.2.2.1 hz.2.2.2) (hpde z hz.1 hz.2.2.1 hz.2.2.2) (hLv₀_pos z hz.1 hz.2.2.1 hz.2.2.2)
  have hge := weak_min_principle_on hKε_open hKε_cpct (hb.contDiffOn.sub ((contDiffOn_const.mul hv0_cd_on).sub contDiffOn_const))
    hv_c (fun z hz => hc₀_pos z hz.1 hz.2.2.1 hz.2.2.2) hv_L_neg hfr_nn
  have hρ_mem : (ρ : ℂ) ∈ K_ε :=
    ⟨by simpa using hρ0, by simp [abs_of_pos hρ0, hρε_lt], by simp [abs_of_pos hρ0, hρ_lt], by simp [hδ_pos]⟩
  have hpt := hge (ρ : ℂ) (subset_closure hρ_mem)
  dsimp [v, v₀, g] at hpt
  simp only [zero_div, Real.arctan_zero, abs_zero, hδ_pos, ite_true,
    zero_pow (by norm_num : 2 ≠ 0), sub_zero, div_one, Complex.norm_real, Real.norm_of_nonneg hρ0.le] at hpt
  linarith only [hpt]

end StrictPos
end GeoFreeBdy
