import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Macroscopic
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Annuli

/-!
# From a unit-scale pattern to a pair of physical frames

The center and the scale are fixed before taking the limit in the mesh
index. Dilation transports separation by pulling connected test sets
back to the unit annulus. Both signs use the same shifted window.
-/

noncomputable section
open Set Metric Filter
open Peres.Frame Peres.Frame.Grid

namespace Peres

/-- The unit-scale frame in the annulus with radii one and four. -/
def localBand : Pattern := roundBand 0 2 3

namespace Rescale

variable {y : ℂ} {r : ℝ} {C : Set ℂ}

def expand (y : ℂ) (r : ℝ) (z : ℂ) := y + (r : ℂ) * z

def contract (y : ℂ) (r : ℝ) (z : ℂ) := (z - y) / (r : ℂ)

theorem expand_continuous (y : ℂ) (r : ℝ) : Continuous (expand y r) :=
  continuous_const.add (continuous_const.mul continuous_id)

theorem contract_continuous (y : ℂ) (r : ℝ) : Continuous (contract y r) :=
  (continuous_id.sub continuous_const).div_const _

theorem expand_contract (hr : 0 < r) (y z : ℂ) :
    expand y r (contract y r z) = z := by
  have h : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [expand, contract, mul_div_cancel₀ _ h, add_sub_cancel]

theorem contract_expand (hr : 0 < r) (y z : ℂ) :
    contract y r (expand y r z) = z := by
  have h : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [contract, expand, add_sub_cancel_left, mul_div_cancel_left₀ _ h]

theorem expand_dist (hr : 0 < r) (y z : ℂ) :
    dist (expand y r z) y = r * ‖z‖ := by
  rw [Complex.dist_eq, expand, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.le]

theorem contract_dist (hr : 0 < r) (y z : ℂ) :
    dist z y = r * ‖contract y r z‖ := by
  rw [← expand_dist hr, expand_contract hr]

theorem norm_bounds (hc : C ∈ localBand) {z : ℂ} (hz : z ∈ C) :
    2 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 := by
  obtain ⟨hu, hl⟩ := hc.2.2.1 hz
  simpa only [mem_ball, mem_closedBall, dist_zero_right, not_lt] using And.intro hl hu

theorem image_subset (hr : 0 < r) (hc : C ∈ localBand) :
    expand y r '' C ⊆ closedBall y (3*r) := by
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_closedBall, expand_dist hr, mul_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left (norm_bounds hc hz).2 hr.le

/-- Transfer separation without imposing any parametrization on the frame. -/
theorem image_separates (hr : 0 < r) (hc : C ∈ localBand) :
    Separates (expand y r '' C) (ball y (r/4)) (closedBall y (3*r))ᶜ := by
  rintro A ha ⟨p, hpa, hp⟩ ⟨q, hqa, hq⟩
  have hp' : contract y r p ∈ ball 0 2 := by
    rw [mem_ball, dist_zero_right]
    have h := mem_ball.mp hp
    rw [contract_dist hr y p] at h
    by_contra! hlarge
    linarith [mul_le_mul_of_nonneg_left hlarge hr.le]
  have hq' : contract y r q ∈ (closedBall 0 3)ᶜ := by
    intro hsmall
    apply hq
    rw [mem_closedBall, contract_dist hr y q, mul_comm (3:ℝ)]
    rw [mem_closedBall, dist_zero_right] at hsmall
    exact mul_le_mul_of_nonneg_left hsmall hr.le
  have hconn := ha.image (contract y r) (contract_continuous y r).continuousOn
  obtain ⟨z, ⟨w, hw, rfl⟩, hz⟩ := hc.2.2.2 _ hconn
    ⟨_, mem_image_of_mem _ hpa, hp'⟩ ⟨_, mem_image_of_mem _ hqa, hq'⟩
  exact ⟨w, hw, contract y r w, hz, expand_contract hr y w⟩

/-- The translated smoothing window is admissible eventually at each
fixed spatial level. -/
theorem eventually_shift (j : ℕ) :
    ∀ᶠ n in atTop, (j : ℤ) ∈ Residual.shifts n := by
  filter_upwards [eventually_ge_atTop (4*j)] with n hn
  rw [Residual.shifts, Finset.mem_Icc]
  omega

/-- The full outer ball is inside the finite grid window, uniformly
over all relevant centers, since the core has a fixed boundary margin. -/
theorem eventually_in_window :
    ∀ᶠ j in atTop, ∀ y, Annuli.relevant 4 core j y →
      closedBall y (3 * Annuli.radius j) ⊆ square 0 4 := by
  filter_upwards [Annuli.radius_small] with j hj
  rintro y ⟨_, x, hx, hxy⟩ z hz
  apply disk_subset_square 0 4
  have hx' : dist x 0 ≤ 16/5 := mem_closedBall.mp hx
  have hyx : dist y x < Annuli.radius j / 4 := by rw [dist_comm]; exact mem_ball.mp hxy
  rw [mem_closedBall]
  linarith [mem_closedBall.mp hz, dist_triangle z y 0, dist_triangle y x 0]

variable {E : Type*} {U V : Windows E} {η : E} {j : ℕ}
  {H G b B L : ℝ} {h g : ℕ → ℂ → ℝ}

/-- Pull the local window at shift j forward to the physical annulus. -/
def localWindow (U : Windows E) (η : E) (j : ℕ) (y : ℂ) (n : ℕ) (w : ℂ) : ℝ :=
  U η n j (contract y (Annuli.radius j) w)

theorem control {P N : Set ℂ} {n : ℕ}
    (hp : P ∈ localBand) (hn : N ∈ localBand)
    (hplus : ∀ z ∈ P, |V η n j z| - L ≤ U η n j z)
    (hminus : ∀ z ∈ N, |V η n j z| - L ≤ -U η n j z)
    (he : ∀ z : ℂ, 2 ≤ ‖z‖ → ‖z‖ ≤ 3 →
      |h n (y + (Annuli.radius j : ℂ)*z) - U η n j z - H| ≤ B ∧
      |g n (y + (Annuli.radius j : ℂ)*z) - V η n j z - G| ≤ B) :
    Control (expand y (Annuli.radius j) '' P) (expand y (Annuli.radius j) '' N)
      (h n) (g n) (localWindow U η j y n) (localWindow V η j y n) H G B L := by
  have hr := Annuli.radius_pos j
  have hboth : ∀ w ∈ expand y (Annuli.radius j) '' P ∪ expand y (Annuli.radius j) '' N,
      |h n w - localWindow U η j y n w - H| ≤ B ∧
      |g n w - localWindow V η j y n w - G| ≤ B := by
    rw [← image_union]
    rintro _ ⟨z, hz, rfl⟩
    have hnorm := hz.elim (norm_bounds hp) (norm_bounds hn)
    simp only [localWindow, contract_expand hr]
    exact he z hnorm.1 hnorm.2
  refine ⟨?_, ?_, fun w hw => (hboth w hw).1, fun w hw => (hboth w hw).2⟩
  · rintro _ ⟨z, hz, rfl⟩
    simp only [localWindow, contract_expand hr]
    exact hplus z hz
  · rintro _ ⟨z, hz, rfl⟩
    simp only [localWindow, contract_expand hr]
    exact hminus z hz

/-- The two local displays are used at the same shifted smoothing window.
Only the positive frame needs connectedness for the graph bypass. -/
theorem framePair_of_oscillation
    (hb : b ∈ Icc (0 : ℝ) 1)
    (hy : closedBall y (3 * Annuli.radius j) ⊆ square 0 4)
    (hh : ∀ᶠ n in atTop, (grid (resolution n)).Oscillation (square 0 4) (h n) (1/2))
    (hg : ∀ᶠ n in atTop, (grid (resolution n)).Oscillation (square 0 4) (g n) (1/2))
    (hd : η ∈ display localBand U V L ∩ display localBand (-U) V L)
    (he : ∀ᶠ n in atTop, ∀ z : ℂ, 2 ≤ ‖z‖ → ‖z‖ ≤ 3 →
      |h n (y + (Annuli.radius j : ℂ)*z) - U η n (j:ℤ) z - H| ≤ B ∧
      |g n (y + (Annuli.radius j : ℂ)*z) - V η n (j:ℤ) z - G| ≤ B) :
    Annuli.FramePair y (Annuli.radius j) H G b B L 1 h g := by
  obtain ⟨⟨P, hp, hplus⟩, ⟨N, hn, hminus⟩⟩ := hd
  have hr := Annuli.radius_pos j
  have hwp := (image_subset (y := y) hr hp).trans hy
  have hwn := (image_subset (y := y) hr hn).trans hy
  have hconn := hp.2.1.isPreconnected.image (expand y (Annuli.radius j))
    (expand_continuous _ _).continuousOn
  refine ⟨_, _, localWindow U η j y, localWindow V η j y, hwp, hconn,
    image_separates hr hp, image_separates hr hn, ?_, ?_⟩
  · filter_upwards [hplus, hminus, he, eventually_shift j] with n hpn hnn hen hshift
    exact control hp hn (hpn j hshift) (hnn j hshift) hen
  · filter_upwards [hh, hg] with n hhn hgn
    have hscore : (grid (resolution n)).Oscillation (square 0 4)
        (apertureScore (h n) (g n) b) 1 := by
      simpa only [show 2*(1/2:ℝ) = 1 by norm_num] using Pixels.oscillation_score hb hhn hgn
    exact fun i w hw hw' => hscore i w hw (union_subset hwp hwn hw')

/-- Unit-scale sign witnesses, gradient bounds, and the two harmonic
approximation estimates imply the full deterministic input to the
fixed-center exclusion theorem. -/
theorem framePair
    (hb : b ∈ Icc (0 : ℝ) 1)
    (hy : closedBall y (3 * Annuli.radius j) ⊆ square 0 4)
    (hh : GradientBound h) (hg : GradientBound g)
    (hd : η ∈ display localBand U V L ∩ display localBand (-U) V L)
    (he : ∀ᶠ n in atTop, ∀ z : ℂ, 2 ≤ ‖z‖ → ‖z‖ ≤ 3 →
      |h n (y + (Annuli.radius j : ℂ)*z) - U η n (j:ℤ) z - H| ≤ B ∧
      |g n (y + (Annuli.radius j : ℂ)*z) - V η n (j:ℤ) z - G| ≤ B) :
    Annuli.FramePair y (Annuli.radius j) H G b B L 1 h g :=
  framePair_of_oscillation hb hy (hh.oscillation Subset.rfl (by norm_num))
    (hg.oscillation Subset.rfl (by norm_num)) hd he

end Rescale
end Peres
end
