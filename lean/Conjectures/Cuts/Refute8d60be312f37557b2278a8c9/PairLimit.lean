import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Powers
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.DisplacementProduct

/- A common normalization for all pairs on one register.
The tensor convolution is used on both arguments, so a single
sequence of maps suffices for arbitrarily many readings. -/

noncomputable section

namespace Conjectures.Bsd.BookModel.Repeat

open SeedC03.HeckeWeil AR G
open Filter MeasureTheory ProbabilityTheory
open scoped Topology Real

variable {F : Frame} {W : Web F} {A : F}

def atScale [Lat W] [Conic W] (x : W A) (n : ℕ) : W (powReg A n) :=
  dil (√n)⁻¹ (powPt x n)

section
variable [Lat W] [Conic W]

lemma atScale_zero (A : F) (n : ℕ) : atScale (0 : W A) n = 0 := by
  simp [atScale]

lemma atScale_dist {x y : W A} (hx : Center x) (hy : Center y) {n : ℕ} (hn : 0 < n) :
    dist (atScale x n) (atScale y n) = dist x y := by
  unfold atScale
  rw [dist_dil (by positivity), hx.dist_pow hy, inv_mul_cancel_left₀ (by positivity)]

lemma atScale_cadd (x y : W A) (n : ℕ) :
    atScale (cadd x y) n = cadd (atScale x n) (atScale y n) := by
  unfold atScale
  rw [← dil_cadd]
  congr 1
  induction n with
  | zero => simp
  | succ n ih => rw [powPt_succ, powPt_succ, powPt_succ, ih, ten_cadd]

end

local instance : StrikeAPI := strikeAPI
local instance : DisplAPI.{1} := displAPI
local instance : ProductDisplAPI.{1} := productDisplAPI

variable [Lat W] [AllTight W] [TrivialCenter W]

lemma charFun_repeat (x y : W A) (n : ℕ) (t : ℝ) :
    charFun (displ (powPt x n) (powPt y n)) t = charFun (displ x y) t ^ n := by
  induction n with
  | zero => simp [displ_self, Lat.rate_one]
  | succ n ih =>
    rw [powPt_succ, powPt_succ, displ_ten_pair, charFun_conv, ih, pow_succ']

variable [Conic W]

lemma displ_dilation (x y : W A) {c : ℝ} (hc : 0 < c) :
    displ (dil c x) (dil c y) = (displ x y).map (c * ·) := by
  apply displ_unique
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact (displ_int ..).const_mul _
  · intro t
    rw [strike_scale hc, displ_call]
    have step := call_dil x y hc.le (t / c)
    rwa [mul_div_cancel₀ _ hc.ne'] at step

local instance (x y : W A) : IsProbabilityMeasure (displ x y) := displ_prob x y

theorem pair_limit {x y : W A} (hx : Center x) (hy : Center y) (s : ℝ) :
    Tendsto (fun n : ℕ => call (atScale x n) (atScale y n) s) atTop
      (𝓝 (strike (gauss (dist x y)) s)) := by
  simp_rw [← displ_call]
  apply tendsto_strike_gauss (C := dist x y ^ 2) _ (fun _ => displ_sq ..)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [displ_second (bt_tight _) (bt_tight _), atScale_dist hx hy hn]
  · intro t
    by_cases e : x = y
    · subst y
      simp [displ_self, Lat.rate_one, gauss_zero]
    have h := clt_pow_pos (displ x y)
      (by rw [displ_mean, hx.len_zero, hy.len_zero, sub_zero])
      (dist_pos.mpr e) (displ_second (bt_tight x) (bt_tight y)) t
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold atScale
    rw [displ_dilation _ _ (by positivity), charFun_map_mul, charFun_repeat]

end Conjectures.Bsd.BookModel.Repeat
