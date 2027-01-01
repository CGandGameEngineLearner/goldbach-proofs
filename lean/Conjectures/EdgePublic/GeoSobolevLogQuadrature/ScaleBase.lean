import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllBridge
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenHarmonic

noncomputable section
namespace GSQ
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff

def ellErr (s : ℝ) (ξ : ℂ) (W T : ℝ) (f : ℂ → ℝ) (p q : ℂ) : ℝ :=
  ellPair (s * ξ) W T f p q - 2*s*ellMassG * spinCut ξ W T f p q

def ellCutErr (s : ℝ) (ξ : ℂ) (W T : ℝ) (f : ℂ → ℝ) (p q : ℂ) : ℝ :=
  (1-window 1 (p-q)) * ellErr s ξ W T f p q

namespace EllScale

structure Ok (L s W T : ℝ) (ξ : ℂ) : Prop where
  large : 4 ≤ L
  step : |s| = 1/L
  unit : ‖ξ‖ = 1
  win : W = L^4
  long : L * W ≤ T

variable {L s W T : ℝ} {ξ p q : ℂ} {f : ℂ → ℝ}

lemma ok_large (hL : 4 ≤ L) (hs : |s| = 1/L) (hξ : ‖ξ‖ = 1) :
    Ok L s (L^4) (L^16) ξ := by
  refine ⟨hL,hs,hξ,rfl,?_⟩
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by linarith) (by norm_num)

lemma Ok.lp (h : Ok L s W T ξ) : 0 < L := by linarith [h.large]

lemma Ok.one (h : Ok L s W T ξ) : 1 ≤ L := by linarith [h.large]

lemma Ok.ww (h : Ok L s W T ξ) : L ≤ W := by
  rw [h.win]
  exact le_self_pow₀ h.one (by norm_num)

lemma Ok.wp (h : Ok L s W T ξ) : 0 < W := h.lp.trans_le h.ww

lemma Ok.wt (h : Ok L s W T ξ) : W ≤ T :=
  (le_mul_of_one_le_left h.wp.le h.one).trans h.long

lemma Ok.tp (h : Ok L s W T ξ) : 0 < T := h.wp.trans_le h.wt

lemma Ok.sm (h : Ok L s W T ξ) : |s| ≤ 1/4 := by
  rw [h.step, div_le_div_iff₀ h.lp (by norm_num : (0:ℝ) < 4)]
  linarith [h.large]

lemma Ok.eta (h : Ok L s W T ξ) : ‖(s : ℂ)*ξ‖ ≤ 1/4 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, h.unit, mul_one]
  exact h.sm

lemma Ok.ratio (h : Ok L s W T ξ) : W/T ≤ 1/L := by
  rw [div_le_div_iff₀ h.tp h.lp, mul_comm, one_mul]
  exact h.long

lemma win_inner {z : ℂ} (hz : ‖z‖ ≤ 1) : window 1 z = 1 := by
  apply bump_eq_one
  rw [one_pow, div_one]
  nlinarith [norm_nonneg z]

lemma win_outer {z : ℂ} (hW : 0 < W) (hz : 2*W ≤ ‖z‖) : window W z = 0 := by
  apply bump_eq_zero
  rw [le_div_iff₀ (by positivity : 0 < W^2)]
  nlinarith [sq_nonneg (‖z‖ - 2*W), mul_le_mul_of_nonneg_left hz hW.le]

lemma win_neg (W : ℝ) (z : ℂ) : window W (-z) = window W z := by simp [window]

lemma win_scale (W t : ℝ) (v : ℂ) :
    window W ((t:ℂ)*v) = window 1 (((t/W : ℝ) : ℂ)*v) := by
  rw [window, window, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, div_pow,
    one_pow, div_one, div_mul_eq_mul_div]

lemma win_min (t : ℝ) {v : ℂ} (hv : 1/2 ≤ ‖v‖) :
    window 1 ((t:ℂ)*v) = window 1 (((min t 4 : ℝ) : ℂ)*v) := by
  rcases le_or_gt t 4 with ht | ht
  · rw [min_eq_left ht]
  · have hu (r : ℝ) (hr : 4 ≤ r) : window 1 ((r:ℂ) * v) = 0 := by
      apply win_outer zero_lt_one
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ r)]
      nlinarith
    rw [min_eq_right ht.le, hu t ht.le, hu 4 le_rfl]

lemma err_far (h : Ok L s W T ξ) (hf : Continuous f) (hpq : 5*W ≤ ‖q-p‖) :
    ellCutErr s ξ W T f p q = 2 * ellFar (s * ξ) W T f p q id := by
  have h1 := win_outer h.wp (by linarith [h.wp] : 2*W ≤ ‖q-p‖)
  have h2 := win_outer zero_lt_one (by rw [norm_sub_rev]; linarith [h.ww,h.large] :
    2*(1:ℝ) ≤ ‖p-q‖)
  rw [ellCutErr, ellErr, spinCut, h1, h2, mul_zero, zero_mul, mul_zero, sub_zero, sub_zero,
    one_mul, ellPair_far h.eta h.wp hpq T hf]

lemma err_out (h : Ok L s W T ξ) (hsup : ∀ u, 4 < ‖u‖ → f u = 0)
    (hp : 7*T ≤ ‖p‖) (q : ℂ) :
    ellErr s ξ W T f p q = 0 := by
  have h1 : f (p/T) = 0 := by
    apply hsup
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.tp, lt_div_iff₀ h.tp]
    linarith [h.tp]
  rw [ellErr, ellPair_support h.eta h.wp h.tp hsup (by linarith [h.wt,h.tp]), spinCut,
    h1, zero_mul, zero_mul, mul_zero, sub_zero]

lemma cut_out (h : Ok L s W T ξ) (hsup : ∀ u, 4 < ‖u‖ → f u = 0)
    (hp : 7*T ≤ ‖p‖) (q : ℂ) : ellCutErr s ξ W T f p q = 0 := by
  rw [ellCutErr, err_out h hsup hp, mul_zero]

lemma cut_local (h : Ok L s W T ξ) (hsup : ∀ u, 4 < ‖u‖ → f u = 0)
    (hp : 8*T ≤ ‖p‖) : ∀ᶠ x in 𝓝 p, ∀ y, ellCutErr s ξ W T f x y = 0 := by
  have hn : ∀ᶠ x in 𝓝 p, 7*T < ‖x‖ :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds (by linarith [h.tp] : 7*T < ‖p‖)
  filter_upwards [hn] with x hx
  exact cut_out h hsup hx.le

lemma cut_micro (s : ℝ) (ξ : ℂ) (W T : ℝ) (f : ℂ → ℝ)
    (ht : ‖q-p‖ < 1) :
    ∀ᶠ z : ℂ × ℂ in 𝓝 (p,q), ellCutErr s ξ W T f z.1 z.2 = 0 := by
  have hu : IsOpen {z : ℂ × ℂ | ‖z.1-z.2‖ < 1} :=
    isOpen_lt ((continuous_fst.sub continuous_snd).norm) continuous_const
  have ht' : (p,q) ∈ {z : ℂ × ℂ | ‖z.1-z.2‖ < 1} := by
    change ‖p-q‖ < 1
    rwa [norm_sub_rev]
  filter_upwards [hu.mem_nhds ht'] with z hz
  rw [ellCutErr, win_inner (le_of_lt hz), sub_self, zero_mul]

lemma cut_smooth (h : Ok L s W T ξ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ 4 (Function.uncurry (ellCutErr s ξ W T f)) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨p,q⟩
  by_cases hp : p = q
  · subst q
    exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      (cut_micro s ξ W T f (p := p) (q := p) (by simp))
  have h1 := ellPair_smooth h.eta h.wp T hf hp
  have hd : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => z.2 - z.1) (p,q) := by fun_prop
  have ha : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => z.1 - z.2) (p,q) := by fun_prop
  have hu : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => f (z.1/T)) (p,q) :=
    hf.contDiffAt.comp (p,q) (contDiffAt_fst.div_const _)
  have hw := (smooth_window W).contDiffAt.comp (p,q) hd
  have hb := (smooth_window 1).contDiffAt.comp (p,q) ha
  have hs := spin_diff (contDiffAt_const (c := ξ)) hd (sub_ne_zero.mpr (Ne.symm hp))
  have hc := (hu.mul hw).mul hs
  exact ((contDiffAt_const.sub hb).mul (h1.sub (contDiffAt_const.mul hc))).of_le (by simp)

end EllScale
end GSQ
