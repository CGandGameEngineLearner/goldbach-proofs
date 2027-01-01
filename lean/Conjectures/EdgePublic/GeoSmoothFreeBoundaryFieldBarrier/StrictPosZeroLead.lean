import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CarlemanUCP
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir1Aux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosBarrier
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosCone
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosZeroAux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosZeroTaylor
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosZeroWinding

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace StrictPos

open EL IntProj

/-! ### Part 1: Finite vanishing order from Carleman UCP & harmonic leading term -/

private lemma dxy_zero_of_eq_zero_on_ball {z₀ : ℂ} {r : ℝ} (_hr : 0 < r)
    {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (h0 : ∀ z ∈ Metric.ball z₀ r, f z = 0) :
    ∀ i j : ℕ, ∀ z ∈ Metric.ball z₀ r, dxy i j f z = 0 := by
  have hdx0 : ∀ {g : ℂ → ℝ}, ContDiff ℝ smTop g → (∀ z ∈ Metric.ball z₀ r, g z = 0) →
      ∀ z ∈ Metric.ball z₀ r, dx g z = 0 := fun {g} hg hg0 z hz => by
    have hev : g =ᶠ[nhds z] 0 := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hg0
    rw [dx_eq_fderiv (hg.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp
  have hdy0 : ∀ {g : ℂ → ℝ}, ContDiff ℝ smTop g → (∀ z ∈ Metric.ball z₀ r, g z = 0) →
      ∀ z ∈ Metric.ball z₀ r, dy g z = 0 := fun {g} hg hg0 z hz => by
    have hev : g =ᶠ[nhds z] 0 := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hg0
    rw [dy_eq_fderiv (hg.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp
  have hiy : ∀ j : ℕ, ∀ z ∈ Metric.ball z₀ r, dy^[j] f z = 0 := fun j => by
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      intro z hz; rw [Function.iterate_succ_apply']
      exact hdy0 (contDiff_dy_iter j hf) ih z hz
  intro i j
  induction i with
  | zero => intro z hz; dsimp [dxy]; simpa using hiy j z hz
  | succ i ih =>
    intro z hz; rw [dxy_succ_left]
    exact hdx0 (contDiff_dxy i j hf) ih z hz

lemma dxy_van_shift {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) {z₀ : ℂ} {m : ℕ}
    (hvan : ∀ i j : ℕ, i + j < m → dxy i j f z₀ = 0) :
    (∀ k < m - 1, ∀ w : ℂ, dirPow k (dx f) w z₀ = 0) ∧
    (∀ k < m - 1, ∀ w : ℂ, dirPow k (dy f) w z₀ = 0) := by
  constructor
  · intro k hk w; exact dirPow_van_all (fun i j hij => by
      have : dxy i j (dx f) z₀ = dxy (i + 1) j f z₀ := by
        dsimp [dxy]; rw [← dx_dy_iter_comm j hf, ← Function.iterate_succ_apply]
      rw [this]; exact hvan (i + 1) j (by omega)) k hk w
  · intro k hk w; exact dirPow_van_all (fun i j hij => by
      have : dxy i j (dy f) z₀ = dxy i (j + 1) f z₀ := rfl
      rw [this]; exact hvan i (j + 1) (by omega)) k hk w

private lemma finite_vanishing_of_nonzero {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hU : okS U)
    (hel : LocalEL Ω k a s q H U)
    {z₁ : ℂ} (hz₁ : z₁ ∈ Ω) (hP₁ : U.1 z₁ ≠ 0) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    let u : ℂ → ℝ := fun z => (U.1 z).re
    let v : ℂ → ℝ := fun z => (U.1 z).im
    ∃ m : ℕ, (∀ i j : ℕ, i + j < m → dxy i j u z₀ = 0 ∧ dxy i j v z₀ = 0) ∧
      (∃ i j : ℕ, i + j = m ∧ (dxy i j u z₀ ≠ 0 ∨ dxy i j v z₀ ≠ 0)) := by
  intro u v
  have hu : ContDiff ℝ smTop u := contDiff_re hU.1
  have hv : ContDiff ℝ smTop v := contDiff_im hU.1
  let A₁ : ℂ → ℝ := U.2.1; let A₂ : ℂ → ℝ := U.2.2
  have hA1 := hU.2.1; have hA2 := hU.2.2
  let S : Set ℂ := {z ∈ Ω | ∀ i j : ℕ, dxy i j u z = 0 ∧ dxy i j v z = 0}
  have hS_closed : IsClosed {z : ℂ | ∀ i j : ℕ, dxy i j u z = 0 ∧ dxy i j v z = 0} := by
    have : {z : ℂ | ∀ i j : ℕ, dxy i j u z = 0 ∧ dxy i j v z = 0} =
        ⋂ i : ℕ, ⋂ j : ℕ, ({z | dxy i j u z = 0} ∩ {z | dxy i j v z = 0}) := by ext z; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      (isClosed_eq (contDiff_dxy i j hu).continuous continuous_const).inter
      (isClosed_eq (contDiff_dxy i j hv).continuous continuous_const)
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun z hz => by
    obtain ⟨R₀, hR₀, hR₀_sub⟩ := Metric.isOpen_iff.mp hΩ.1 z hz.1
    let R : ℝ := R₀ / 2
    have hR : 0 < R := half_pos hR₀
    have hcl_sub : Metric.closedBall z R ⊆ Ω :=
      (Metric.closedBall_subset_ball (half_lt_self hR₀)).trans hR₀_sub
    have hball_sub : Metric.ball z R ⊆ Ω := Metric.ball_subset_closedBall.trans hcl_sub
    have hcpct : IsCompact (Metric.closedBall z R) := isCompact_closedBall z R
    have hk_pos : ∀ w ∈ Metric.closedBall z R, 0 < k w := fun w hw => (hc.2.2.2.2.2 w (subset_closure (hcl_sub hw))).1
    have hbd_on : ∀ {g : ℂ → ℝ}, ContinuousOn g (Metric.closedBall z R) → ∃ M ≥ 0, ∀ w ∈ Metric.closedBall z R, |g w| ≤ M :=
      fun {g} hg => by
        obtain ⟨M, hM⟩ := hcpct.exists_bound_of_continuousOn hg
        exact ⟨max M 0, le_max_right _ _, fun w hw =>
          (by simpa [Real.norm_eq_abs] using hM w hw : |g w| ≤ M).trans (le_max_left _ _)⟩
    have hkc : ∀ w ∈ Metric.closedBall z R, k w ≠ 0 := fun w hw => (hk_pos w hw).ne'
    obtain ⟨Mkx, hMkx_nn, hMkx⟩ := hbd_on ((contDiff_dx hc.1).continuous.continuousOn.div hc.1.continuous.continuousOn hkc)
    obtain ⟨Mky, hMky_nn, hMky⟩ := hbd_on ((contDiff_dy hc.1).continuous.continuousOn.div hc.1.continuous.continuousOn hkc)
    obtain ⟨MA1, hMA1_nn, hMA1⟩ := hbd_on hA1.continuous.continuousOn
    obtain ⟨MA2, hMA2_nn, hMA2⟩ := hbd_on hA2.continuous.continuousOn
    obtain ⟨Mb, hMb_nn, hMb⟩ := hbd_on (((((contDiff_dx hc.1).continuous.continuousOn.mul hA1.continuous.continuousOn).add
      ((contDiff_dy hc.1).continuous.continuousOn.mul hA2.continuous.continuousOn)).div hc.1.continuous.continuousOn hkc).add
      (contDiff_dx hA1).continuous.continuousOn |>.add (contDiff_dy hA2).continuous.continuousOn)
    obtain ⟨Mc, hMc_nn, hMc⟩ := hbd_on (((hc.2.2.1.continuous.continuousOn.div
      (continuousOn_const.mul hc.1.continuous.continuousOn) fun w hw => mul_ne_zero two_ne_zero (hkc w hw)).mul
      (hc.2.2.2.1.continuous.continuousOn.sub (hU.1.continuous.norm.pow 2).continuousOn)).sub
      ((hA1.continuous.pow 2).add (hA2.continuous.pow 2)).continuousOn)
    let Mmax : ℝ := max (max Mkx Mky) (max (max (2 * MA1) (2 * MA2)) (max Mb Mc))
    have hMmax_nn : 0 ≤ Mmax := le_trans hMkx_nn (le_trans (le_max_left _ _) (le_max_left _ _))
    let C : ℝ := 12 * Mmax ^ 2
    have hC_nn : 0 ≤ C := by positivity
    have hsq6 : ∀ (a1 a2 a3 a4 a5 a6 : ℝ),
        (a1 + a2 + a3 + a4 + a5 + a6) ^ 2 ≤ 6 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2) := by
      intro a1 a2 a3 a4 a5 a6
      nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a1 - a4), sq_nonneg (a1 - a5), sq_nonneg (a1 - a6),
        sq_nonneg (a2 - a3), sq_nonneg (a2 - a4), sq_nonneg (a2 - a5), sq_nonneg (a2 - a6),
        sq_nonneg (a3 - a4), sq_nonneg (a3 - a5), sq_nonneg (a3 - a6),
        sq_nonneg (a4 - a5), sq_nonneg (a4 - a6), sq_nonneg (a5 - a6)]
    have hpde : ∀ w ∈ Metric.ball z R,
        (dx (dx u) w + dy (dy u) w) ^ 2 + (dx (dx v) w + dy (dy v) w) ^ 2 ≤
          C * (dx u w ^ 2 + dy u w ^ 2 + dx v w ^ 2 + dy v w ^ 2 + u w ^ 2 + v w ^ 2) := fun w hw => by
      have hwc : w ∈ Metric.closedBall z R := Metric.ball_subset_closedBall hw
      obtain ⟨hu_eq, hv_eq⟩ := strong_el_P_expanded hΩ hc hU hel w (hcl_sub hwc)
      have hle1 : (dx k w / k w) ^ 2 ≤ Mmax ^ 2 := by
        have h : |dx k w / k w| ≤ Mmax := (hMkx w hwc).trans ((le_max_left Mkx Mky).trans (le_max_left _ _))
        calc _ = |dx k w / k w| ^ 2 := (sq_abs _).symm
          _ ≤ Mmax ^ 2 := by nlinarith only [h, abs_nonneg (dx k w / k w), hMmax_nn]
      have hle2 : (dy k w / k w) ^ 2 ≤ Mmax ^ 2 := by
        have h : |dy k w / k w| ≤ Mmax := (hMky w hwc).trans ((le_max_right Mkx Mky).trans (le_max_left _ _))
        calc _ = |dy k w / k w| ^ 2 := (sq_abs _).symm
          _ ≤ Mmax ^ 2 := by nlinarith only [h, abs_nonneg (dy k w / k w), hMmax_nn]
      have hle3 : (2 * A₁ w) ^ 2 ≤ Mmax ^ 2 := by
        have h : |2 * A₁ w| ≤ Mmax := by
          rw [abs_mul, abs_of_pos two_pos]
          exact (mul_le_mul_of_nonneg_left (hMA1 w hwc) two_pos.le).trans
            ((le_max_left (2 * MA1) (2 * MA2)).trans ((le_max_left _ _).trans (le_max_right _ _)))
        calc _ = |2 * A₁ w| ^ 2 := (sq_abs _).symm
          _ ≤ Mmax ^ 2 := by nlinarith only [h, abs_nonneg (2 * A₁ w), hMmax_nn]
      have hle4 : (2 * A₂ w) ^ 2 ≤ Mmax ^ 2 := by
        have h : |2 * A₂ w| ≤ Mmax := by
          rw [abs_mul, abs_of_pos two_pos]
          exact (mul_le_mul_of_nonneg_left (hMA2 w hwc) two_pos.le).trans
            ((le_max_right (2 * MA1) (2 * MA2)).trans ((le_max_left _ _).trans (le_max_right _ _)))
        calc _ = |2 * A₂ w| ^ 2 := (sq_abs _).symm
          _ ≤ Mmax ^ 2 := by nlinarith only [h, abs_nonneg (2 * A₂ w), hMmax_nn]
      have hle5 : ((dx k w * A₁ w + dy k w * A₂ w) / k w + dx A₁ w + dy A₂ w) ^ 2 ≤ Mmax ^ 2 := by
        have h : |(dx k w * A₁ w + dy k w * A₂ w) / k w + dx A₁ w + dy A₂ w| ≤ Mmax :=
          (hMb w hwc).trans ((le_max_left Mb Mc).trans ((le_max_right _ _).trans (le_max_right _ _)))
        calc _ = |(dx k w * A₁ w + dy k w * A₂ w) / k w + dx A₁ w + dy A₂ w| ^ 2 := (sq_abs _).symm
          _ ≤ Mmax ^ 2 := by nlinarith only [h, abs_nonneg ((dx k w * A₁ w + dy k w * A₂ w) / k w + dx A₁ w + dy A₂ w), hMmax_nn]
      have hle6 : (s w / (2 * k w) * (q w - ‖U.1 w‖ ^ 2) - (A₁ w ^ 2 + A₂ w ^ 2)) ^ 2 ≤ Mmax ^ 2 := by
        have h : |s w / (2 * k w) * (q w - ‖U.1 w‖ ^ 2) - (A₁ w ^ 2 + A₂ w ^ 2)| ≤ Mmax :=
          (hMc w hwc).trans ((le_max_right Mb Mc).trans ((le_max_right _ _).trans (le_max_right _ _)))
        calc _ = |s w / (2 * k w) * (q w - ‖U.1 w‖ ^ 2) - (A₁ w ^ 2 + A₂ w ^ 2)| ^ 2 := (sq_abs _).symm
          _ ≤ Mmax ^ 2 := by nlinarith only [h, abs_nonneg (s w / (2 * k w) * (q w - ‖U.1 w‖ ^ 2) - (A₁ w ^ 2 + A₂ w ^ 2)), hMmax_nn]
      have hu_bd : (dx (dx u) w + dy (dy u) w) ^ 2 ≤
          6 * Mmax ^ 2 * (dx u w ^ 2 + dy u w ^ 2 + dx v w ^ 2 + dy v w ^ 2 + u w ^ 2 + v w ^ 2) := by
        rw [hu_eq, neg_sq]
        have hs := hsq6 (dx k w / k w * dx u w) (dy k w / k w * dy u w) (2 * A₁ w * dx v w)
          (2 * A₂ w * dy v w) (((dx k w * A₁ w + dy k w * A₂ w) / k w + dx A₁ w + dy A₂ w) * v w)
          ((s w / (2 * k w) * (q w - ‖U.1 w‖ ^ 2) - (A₁ w ^ 2 + A₂ w ^ 2)) * u w)
        have hstep1 : (dx k w / k w * dx u w + dy k w / k w * dy u w +
              2 * (A₁ w * dx v w + A₂ w * dy v w) +
              ((dx k w * A₁ w + dy k w * A₂ w) / k w + dx A₁ w + dy A₂ w) * v w +
              (s w / (2 * k w) * (q w - ‖U.1 w‖ ^ 2) - (A₁ w ^ 2 + A₂ w ^ 2)) * u w) ^ 2 ≤
            6 * ((dx k w / k w) ^ 2 * dx u w ^ 2 + (dy k w / k w) ^ 2 * dy u w ^ 2 +
              (2 * A₁ w) ^ 2 * dx v w ^ 2 + (2 * A₂ w) ^ 2 * dy v w ^ 2 +
              ((dx k w * A₁ w + dy k w * A₂ w) / k w + dx A₁ w + dy A₂ w) ^ 2 * v w ^ 2 +
              (s w / (2 * k w) * (q w - ‖U.1 w‖ ^ 2) - (A₁ w ^ 2 + A₂ w ^ 2)) ^ 2 * u w ^ 2) := by
          have hl : (dx k w / k w * dx u w + dy k w / k w * dy u w +
                2 * (A₁ w * dx v w + A₂ w * dy v w) +
                ((dx k w * A₁ w + dy k w * A₂ w) / k w + dx A₁ w + dy A₂ w) * v w +
                (s w / (2 * k w) * (q w - ‖U.1 w‖ ^ 2) - (A₁ w ^ 2 + A₂ w ^ 2)) * u w) ^ 2 =
              (dx k w / k w * dx u w + dy k w / k w * dy u w + 2 * A₁ w * dx v w +
                2 * A₂ w * dy v w +
                ((dx k w * A₁ w + dy k w * A₂ w) / k w + dx A₁ w + dy A₂ w) * v w +
                (s w / (2 * k w) * (q w - ‖U.1 w‖ ^ 2) - (A₁ w ^ 2 + A₂ w ^ 2)) * u w) ^ 2 := by ring
          rw [hl]; exact hs.trans_eq (by ring)
        have h1 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg (dx u w))
        have h2 := mul_le_mul_of_nonneg_right hle2 (sq_nonneg (dy u w))
        have h3 := mul_le_mul_of_nonneg_right hle3 (sq_nonneg (dx v w))
        have h4 := mul_le_mul_of_nonneg_right hle4 (sq_nonneg (dy v w))
        have h5 := mul_le_mul_of_nonneg_right hle5 (sq_nonneg (v w))
        have h6 := mul_le_mul_of_nonneg_right hle6 (sq_nonneg (u w))
        linarith only [hstep1, h1, h2, h3, h4, h5, h6]
      have hv_bd : (dx (dx v) w + dy (dy v) w) ^ 2 ≤
          6 * Mmax ^ 2 * (dx u w ^ 2 + dy u w ^ 2 + dx v w ^ 2 + dy v w ^ 2 + u w ^ 2 + v w ^ 2) := by
        rw [hv_eq, neg_sq]
        have hs := hsq6 (dx k w / k w * dx v w) (dy k w / k w * dy v w) (-(2 * A₁ w * dx u w))
          (-(2 * A₂ w * dy u w)) (-(((dx k w * A₁ w + dy k w * A₂ w) / k w + dx A₁ w + dy A₂ w) * u w))
          ((s w / (2 * k w) * (q w - ‖U.1 w‖ ^ 2) - (A₁ w ^ 2 + A₂ w ^ 2)) * v w)
        have hstep1 : (dx k w / k w * dx v w + dy k w / k w * dy v w -
              2 * (A₁ w * dx u w + A₂ w * dy u w) -
              ((dx k w * A₁ w + dy k w * A₂ w) / k w + dx A₁ w + dy A₂ w) * u w +
              (s w / (2 * k w) * (q w - ‖U.1 w‖ ^ 2) - (A₁ w ^ 2 + A₂ w ^ 2)) * v w) ^ 2 ≤
            6 * ((dx k w / k w) ^ 2 * dx v w ^ 2 + (dy k w / k w) ^ 2 * dy v w ^ 2 +
              (2 * A₁ w) ^ 2 * dx u w ^ 2 + (2 * A₂ w) ^ 2 * dy u w ^ 2 +
              ((dx k w * A₁ w + dy k w * A₂ w) / k w + dx A₁ w + dy A₂ w) ^ 2 * u w ^ 2 +
              (s w / (2 * k w) * (q w - ‖U.1 w‖ ^ 2) - (A₁ w ^ 2 + A₂ w ^ 2)) ^ 2 * v w ^ 2) := by
          have hl : (dx k w / k w * dx v w + dy k w / k w * dy v w -
                2 * (A₁ w * dx u w + A₂ w * dy u w) -
                ((dx k w * A₁ w + dy k w * A₂ w) / k w + dx A₁ w + dy A₂ w) * u w +
                (s w / (2 * k w) * (q w - ‖U.1 w‖ ^ 2) - (A₁ w ^ 2 + A₂ w ^ 2)) * v w) ^ 2 =
              (dx k w / k w * dx v w + dy k w / k w * dy v w + -(2 * A₁ w * dx u w) +
                -(2 * A₂ w * dy u w) +
                -(((dx k w * A₁ w + dy k w * A₂ w) / k w + dx A₁ w + dy A₂ w) * u w) +
                (s w / (2 * k w) * (q w - ‖U.1 w‖ ^ 2) - (A₁ w ^ 2 + A₂ w ^ 2)) * v w) ^ 2 := by ring
          rw [hl]; exact hs.trans_eq (by ring)
        have h1 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg (dx v w))
        have h2 := mul_le_mul_of_nonneg_right hle2 (sq_nonneg (dy v w))
        have h3 := mul_le_mul_of_nonneg_right hle3 (sq_nonneg (dx u w))
        have h4 := mul_le_mul_of_nonneg_right hle4 (sq_nonneg (dy u w))
        have h5 := mul_le_mul_of_nonneg_right hle5 (sq_nonneg (u w))
        have h6 := mul_le_mul_of_nonneg_right hle6 (sq_nonneg (v w))
        linarith only [hstep1, h1, h2, h3, h4, h5, h6]
      dsimp [C]; linarith only [hu_bd, hv_bd]
    have hvan : ∀ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ Metric.ball z R,
        u w ^ 2 + v w ^ 2 + dx u w ^ 2 + dy u w ^ 2 + dx v w ^ 2 + dy v w ^ 2 +
          (dx (dx u) w + dy (dy u) w) ^ 2 + (dx (dx v) w + dy (dy v) w) ^ 2 ≤
          K * ‖w - z‖ ^ (2 * N) := fun N => by
      have hterm : ∀ {g : ℂ → ℝ}, ContDiff ℝ smTop g → (∀ i j : ℕ, dxy i j g z = 0) →
          ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ Metric.ball z R, g w ^ 2 ≤ K * ‖w - z‖ ^ (2 * N) := fun {g} hg hg0 => by
        obtain ⟨K, hK, hbd⟩ := taylor_big_O N hg z hR (fun k _ w' => dirPow_van_all (fun i j _ => hg0 i j) k (by omega) w')
        refine ⟨K ^ 2, sq_nonneg K, fun w hw => ?_⟩
        have h1 := hbd (w - z) (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hw).le)
        rw [add_sub_cancel] at h1
        calc g w ^ 2 = |g w| ^ 2 := (sq_abs _).symm
          _ ≤ (K * ‖w - z‖ ^ N) ^ 2 := by nlinarith only [h1, abs_nonneg (g w), hK, pow_nonneg (norm_nonneg (w - z)) N]
          _ = K ^ 2 * ‖w - z‖ ^ (2 * N) := by rw [mul_pow, ← pow_mul, mul_comm N 2]
      have hdxy_u : ∀ i j, dxy i j u z = 0 := fun i j => (hz.2 i j).1
      have hdxy_v : ∀ i j, dxy i j v z = 0 := fun i j => (hz.2 i j).2
      have hdu_x : ∀ i j, dxy i j (dx u) z = 0 := fun i j => by
        dsimp [dxy]; rw [← dx_dy_iter_comm j hu, ← Function.iterate_succ_apply]
        exact hdxy_u (i + 1) j
      have hdu_y : ∀ i j, dxy i j (dy u) z = 0 := fun i j => hdxy_u i (j + 1)
      have hdv_x : ∀ i j, dxy i j (dx v) z = 0 := fun i j => by
        dsimp [dxy]; rw [← dx_dy_iter_comm j hv, ← Function.iterate_succ_apply]
        exact hdxy_v (i + 1) j
      have hdv_y : ∀ i j, dxy i j (dy v) z = 0 := fun i j => hdxy_v i (j + 1)
      obtain ⟨K1, hK1, h1⟩ := hterm hu hdxy_u
      obtain ⟨K2, hK2, h2⟩ := hterm hv hdxy_v
      obtain ⟨K3, hK3, h3⟩ := hterm (contDiff_dx hu) hdu_x
      obtain ⟨K4, hK4, h4⟩ := hterm (contDiff_dy hu) hdu_y
      obtain ⟨K5, hK5, h5⟩ := hterm (contDiff_dx hv) hdv_x
      obtain ⟨K6, hK6, h6⟩ := hterm (contDiff_dy hv) hdv_y
      refine ⟨(1 + C) * (K1 + K2 + K3 + K4 + K5 + K6), by positivity, fun w hw => ?_⟩
      have hp := hpde w hw
      have hsum : u w ^ 2 + v w ^ 2 + dx u w ^ 2 + dy u w ^ 2 + dx v w ^ 2 + dy v w ^ 2 ≤
          (K1 + K2 + K3 + K4 + K5 + K6) * ‖w - z‖ ^ (2 * N) := by
        linarith only [h1 w hw, h2 w hw, h3 w hw, h4 w hw, h5 w hw, h6 w hw]
      nlinarith only [hp, hsum, hC_nn]
    let ρ : ℝ := min (R / 8) (min (1 / 4) (1 / (16 * (C + 1))))
    have hρ_pos : 0 < ρ := by positivity
    have hρ_le_R : ρ ≤ R := (min_le_left _ _).trans (by linarith only [hR])
    have hzero := Carleman.eq_zero_of_infinite_vanishing hR hC_nn hu hv hpde hvan
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds z hρ_pos) fun w hw => ?_
    refine ⟨hball_sub (Metric.ball_subset_ball hρ_le_R hw), fun i j => ?_⟩
    exact ⟨dxy_zero_of_eq_zero_on_ball hρ_pos hu (fun t ht => (hzero t ht).1) i j w hw,
           dxy_zero_of_eq_zero_on_ball hρ_pos hv (fun t ht => (hzero t ht).2) i j w hw⟩
  have hS_empty : S = ∅ := by
    by_contra hne
    have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    let T : Set ℂ := Ω \ {z : ℂ | ∀ i j : ℕ, dxy i j u z = 0 ∧ dxy i j v z = 0}
    have hT_open : IsOpen T := hΩ.1.sdiff hS_closed
    have hT_ne : T.Nonempty := ⟨z₁, hz₁, fun h => by
      have hu0 := (h 0 0).1; have hv0 := (h 0 0).2
      exact hP₁ (Complex.ext (by simpa [dxy, u] using hu0) (by simpa [dxy, v] using hv0))⟩
    obtain ⟨w, _, hwS, hwT⟩ := hΩ.2.1.isPreconnected S T hS_open hT_open
      (fun w hw => by by_cases h : w ∈ S; exact Or.inl h; exact Or.inr ⟨hw, fun h2 => h ⟨hw, h2⟩⟩)
      (hS_ne.mono fun (w : ℂ) (hw : w ∈ S) => ⟨hw.1, hw⟩)
      (hT_ne.mono fun (w : ℂ) (hw : w ∈ T) => ⟨hw.1, hw⟩)
    exact hwT.2 hwS.2
  have hz₀_not : z₀ ∉ S := by rw [hS_empty]; exact Set.notMem_empty z₀
  have hex : ∃ n : ℕ, ∃ i j : ℕ, i + j = n ∧ (dxy i j u z₀ ≠ 0 ∨ dxy i j v z₀ ≠ 0) := by
    by_contra hall; push Not at hall
    exact hz₀_not ⟨hz₀, fun i j => hall (i + j) i j rfl⟩
  let m : ℕ := Nat.find hex
  refine ⟨m, fun i j hij => ?_, Nat.find_spec hex⟩
  by_contra hne
  exact Nat.find_min hex hij ⟨i, j, rfl, by tauto⟩

/-- Leading harmonic complex expansion `P(z₀ + w) = C w^m + D conj(w)^m + O(‖w‖^(m+1))`
    at any interior zero `z₀` of a nontrivial minimizer `U`! -/
lemma leading_complex_P {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hU : okS U)
    (hel : LocalEL Ω k a s q H U)
    {z₁ : ℂ} (hz₁ : z₁ ∈ Ω) (hP₁ : U.1 z₁ ≠ 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hP₀ : U.1 z₀ = 0) :
    ∃ (m : ℕ) (u_c v_c : ℂ), 1 ≤ m ∧ (u_c ≠ 0 ∨ v_c ≠ 0) ∧
      (∀ i j : ℕ, i + j < m → dxy i j (fun z => (U.1 z).re) z₀ = 0 ∧
        dxy i j (fun z => (U.1 z).im) z₀ = 0) ∧
      (∀ w : ℂ, dirPow m (fun z => (U.1 z).re) w z₀ / (Nat.factorial m : ℝ) = (u_c * w ^ m).re) ∧
      (∀ w : ℂ, dirPow m (fun z => (U.1 z).im) w z₀ / (Nat.factorial m : ℝ) = (v_c * w ^ m).re) ∧
      ∃ (R K : ℝ), 0 < R ∧ 0 ≤ K ∧ Metric.closedBall z₀ R ⊆ Ω ∧
        ∀ w : ℂ, ‖w‖ ≤ R →
          let C := (u_c + Complex.I * v_c) / 2
          let D := (starRingEnd ℂ u_c + Complex.I * starRingEnd ℂ v_c) / 2
          ‖U.1 (z₀ + w) - (C * w ^ m + D * (starRingEnd ℂ w) ^ m)‖ ≤ K * ‖w‖ ^ (m + 1) := by
  let u : ℂ → ℝ := fun z => (U.1 z).re
  let v : ℂ → ℝ := fun z => (U.1 z).im
  let A₁ : ℂ → ℝ := U.2.1; let A₂ : ℂ → ℝ := U.2.2
  have hu := contDiff_re hU.1; have hv := contDiff_im hU.1
  have hA1 := hU.2.1; have hA2 := hU.2.2
  obtain ⟨m, hvan, i₀, j₀, hij₀, hne₀⟩ := finite_vanishing_of_nonzero hΩ hc hU hel hz₁ hP₁ hz₀
  have hm_ge1 : 1 ≤ m := by
    by_contra hm0; have hm : m = 0 := by omega
    have hi0 : i₀ = 0 := by omega
    have hj0 : j₀ = 0 := by omega
    subst hm; subst hi0; subst hj0
    simp [dxy, hP₀] at hne₀
  obtain ⟨R₀, hR₀, hR₀_sub⟩ := Metric.isOpen_iff.mp hΩ.1 z₀ hz₀
  let R : ℝ := R₀ / 2
  have hR : 0 < R := half_pos hR₀
  have hcl_sub : Metric.closedBall z₀ R ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hR₀)).trans hR₀_sub
  have hvan_u : ∀ k < m, ∀ w : ℂ, dirPow k u w z₀ = 0 :=
    dirPow_van_all fun i j hij => (hvan i j hij).1
  have hvan_v : ∀ k < m, ∀ w : ℂ, dirPow k v w z₀ = 0 :=
    dirPow_van_all fun i j hij => (hvan i j hij).2
  obtain ⟨Ku, hKu, hO_u⟩ := taylor_big_O m hu z₀ hR hvan_u
  obtain ⟨Kv, hKv, hO_v⟩ := taylor_big_O m hv z₀ hR hvan_v
  obtain ⟨hdux_van, hduy_van⟩ := dxy_van_shift hu fun i j hij => (hvan i j hij).1
  obtain ⟨hdvx_van, hdvy_van⟩ := dxy_van_shift hv fun i j hij => (hvan i j hij).2
  obtain ⟨Kux, hKux, hO_ux⟩ := taylor_big_O (m - 1) (contDiff_dx hu) z₀ hR hdux_van
  obtain ⟨Kuy, hKuy, hO_uy⟩ := taylor_big_O (m - 1) (contDiff_dy hu) z₀ hR hduy_van
  obtain ⟨Kvx, hKvx, hO_vx⟩ := taylor_big_O (m - 1) (contDiff_dx hv) z₀ hR hdvx_van
  obtain ⟨Kvy, hKvy, hO_vy⟩ := taylor_big_O (m - 1) (contDiff_dy hv) z₀ hR hdvy_van
  have hbd_on : ∀ {g : ℂ → ℝ}, ContinuousOn g (Metric.closedBall z₀ R) →
      ∃ M ≥ 0, ∀ w ∈ Metric.closedBall z₀ R, |g w| ≤ M := fun {g} hg => by
    obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn hg
    exact ⟨max M 0, le_max_right _ _, fun w hw =>
      (by simpa [Real.norm_eq_abs] using hM w hw : |g w| ≤ M).trans (le_max_left _ _)⟩
  have hkc : ∀ w ∈ Metric.closedBall z₀ R, k w ≠ 0 := fun w hw => (hc.2.2.2.2.2 w (subset_closure (hcl_sub hw))).1.ne'
  obtain ⟨Mkx, hMkx_nn, hMkx⟩ := hbd_on ((contDiff_dx hc.1).continuous.continuousOn.div hc.1.continuous.continuousOn hkc)
  obtain ⟨Mky, hMky_nn, hMky⟩ := hbd_on ((contDiff_dy hc.1).continuous.continuousOn.div hc.1.continuous.continuousOn hkc)
  obtain ⟨MA1, hMA1_nn, hMA1⟩ := hbd_on hA1.continuous.continuousOn
  obtain ⟨MA2, hMA2_nn, hMA2⟩ := hbd_on hA2.continuous.continuousOn
  obtain ⟨Mb, hMb_nn, hMb⟩ := hbd_on (((((contDiff_dx hc.1).continuous.continuousOn.mul hA1.continuous.continuousOn).add
    ((contDiff_dy hc.1).continuous.continuousOn.mul hA2.continuous.continuousOn)).div hc.1.continuous.continuousOn hkc).add
    (contDiff_dx hA1).continuous.continuousOn |>.add (contDiff_dy hA2).continuous.continuousOn)
  obtain ⟨Mc, hMc_nn, hMc⟩ := hbd_on (((hc.2.2.1.continuous.continuousOn.div
    (continuousOn_const.mul hc.1.continuous.continuousOn) fun w hw => mul_ne_zero two_ne_zero (hkc w hw)).mul
    (hc.2.2.2.1.continuous.continuousOn.sub (hU.1.continuous.norm.pow 2).continuousOn)).sub
    ((hA1.continuous.pow 2).add (hA2.continuous.pow 2)).continuousOn)
  have hpow_le : ∀ w : ℂ, ‖w‖ ≤ R → ‖w‖ ^ m ≤ R * ‖w‖ ^ (m - 1) := fun w hw => by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
    exact mul_le_mul_of_nonneg_right hw (pow_nonneg (norm_nonneg w) _)
  let Klap : ℝ := Mkx * (Kux + Kvx) + Mky * (Kuy + Kvy) + 2 * MA1 * (Kux + Kvx) +
    2 * MA2 * (Kuy + Kvy) + (Mb + Mc) * R * (Ku + Kv)
  have hlap_u : ∃ K R' : ℝ, 0 ≤ K ∧ 0 < R' ∧ ∀ w : ℂ, ‖w‖ ≤ R' →
      |dx (dx u) (z₀ + w) + dy (dy u) (z₀ + w)| ≤ K * ‖w‖ ^ (m - 1) := by
    refine ⟨Klap, R, by positivity, hR, fun w hw => ?_⟩
    have hmem : z₀ + w ∈ Metric.closedBall z₀ R := by rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have h1 := (strong_el_P_expanded hΩ hc hU hel (z₀ + w) (hcl_sub hmem)).1
    rw [h1, abs_neg]
    have hpm := hpow_le w hw
    have ha1 := mul_le_mul (hMkx _ hmem) (hO_ux w hw) (abs_nonneg _) hMkx_nn
    have ha2 := mul_le_mul (hMky _ hmem) (hO_uy w hw) (abs_nonneg _) hMky_nn
    have ha3 := mul_le_mul (hMA1 _ hmem) (hO_vx w hw) (abs_nonneg _) hMA1_nn
    have ha4 := mul_le_mul (hMA2 _ hmem) (hO_vy w hw) (abs_nonneg _) hMA2_nn
    have ha5 := mul_le_mul (hMb _ hmem) ((hO_v w hw).trans (mul_le_mul_of_nonneg_left hpm hKv)) (abs_nonneg _) hMb_nn
    have ha6 := mul_le_mul (hMc _ hmem) ((hO_u w hw).trans (mul_le_mul_of_nonneg_left hpm hKu)) (abs_nonneg _) hMc_nn
    have ht1 := abs_add_le (dx k (z₀ + w) / k (z₀ + w) * dx u (z₀ + w) + dy k (z₀ + w) / k (z₀ + w) * dy u (z₀ + w) +
      2 * (A₁ (z₀ + w) * dx v (z₀ + w) + A₂ (z₀ + w) * dy v (z₀ + w)) +
      ((dx k (z₀ + w) * A₁ (z₀ + w) + dy k (z₀ + w) * A₂ (z₀ + w)) / k (z₀ + w) + dx A₁ (z₀ + w) + dy A₂ (z₀ + w)) * v (z₀ + w))
      ((s (z₀ + w) / (2 * k (z₀ + w)) * (q (z₀ + w) - ‖U.1 (z₀ + w)‖ ^ 2) - (A₁ (z₀ + w) ^ 2 + A₂ (z₀ + w) ^ 2)) * u (z₀ + w))
    have ht2 := abs_add_le (dx k (z₀ + w) / k (z₀ + w) * dx u (z₀ + w) + dy k (z₀ + w) / k (z₀ + w) * dy u (z₀ + w) +
      2 * (A₁ (z₀ + w) * dx v (z₀ + w) + A₂ (z₀ + w) * dy v (z₀ + w)))
      (((dx k (z₀ + w) * A₁ (z₀ + w) + dy k (z₀ + w) * A₂ (z₀ + w)) / k (z₀ + w) + dx A₁ (z₀ + w) + dy A₂ (z₀ + w)) * v (z₀ + w))
    have ht3 := abs_add_le (dx k (z₀ + w) / k (z₀ + w) * dx u (z₀ + w) + dy k (z₀ + w) / k (z₀ + w) * dy u (z₀ + w))
      (2 * (A₁ (z₀ + w) * dx v (z₀ + w) + A₂ (z₀ + w) * dy v (z₀ + w)))
    have ht4 := abs_add_le (dx k (z₀ + w) / k (z₀ + w) * dx u (z₀ + w)) (dy k (z₀ + w) / k (z₀ + w) * dy u (z₀ + w))
    have ht5 := abs_add_le (A₁ (z₀ + w) * dx v (z₀ + w)) (A₂ (z₀ + w) * dy v (z₀ + w))
    have h2abs : |(2 : ℝ)| = 2 := abs_of_pos two_pos
    rw [abs_mul (2 : ℝ) (A₁ (z₀ + w) * dx v (z₀ + w) + A₂ (z₀ + w) * dy v (z₀ + w)), h2abs] at ht3
    simp only [abs_mul] at ha1 ha2 ha3 ha4 ha5 ha6 ht4 ht5
    have hnn := pow_nonneg (norm_nonneg w) (m - 1)
    have hcoeff_le : Mkx * Kux + Mky * Kuy + 2 * MA1 * Kvx + 2 * MA2 * Kvy +
        Mb * R * Kv + Mc * R * Ku ≤ Klap := by
      have hex : 0 ≤ Mkx * Kvx + Mky * Kvy + 2 * MA1 * Kux + 2 * MA2 * Kuy +
          Mb * R * Ku + Mc * R * Kv := by positivity
      dsimp [Klap]; linarith only [hex]
    calc |dx k (z₀ + w) / k (z₀ + w) * dx u (z₀ + w) + dy k (z₀ + w) / k (z₀ + w) * dy u (z₀ + w) +
            2 * (A₁ (z₀ + w) * dx v (z₀ + w) + A₂ (z₀ + w) * dy v (z₀ + w)) +
            ((dx k (z₀ + w) * A₁ (z₀ + w) + dy k (z₀ + w) * A₂ (z₀ + w)) / k (z₀ + w) + dx A₁ (z₀ + w) + dy A₂ (z₀ + w)) * v (z₀ + w) +
            (s (z₀ + w) / (2 * k (z₀ + w)) * (q (z₀ + w) - ‖U.1 (z₀ + w)‖ ^ 2) - (A₁ (z₀ + w) ^ 2 + A₂ (z₀ + w) ^ 2)) * u (z₀ + w)|
        ≤ (Mkx * Kux + Mky * Kuy + 2 * MA1 * Kvx + 2 * MA2 * Kvy + Mb * R * Kv + Mc * R * Ku) * ‖w‖ ^ (m - 1) := by
          simp only [abs_mul] at ht1 ht2
          dsimp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply] at ha1 ha2 ha5 ha6
          linarith only [ht1, ht2, ht3, ht4, ht5, ha1, ha2, ha3, ha4, ha5, ha6]
      _ ≤ Klap * ‖w‖ ^ (m - 1) := mul_le_mul_of_nonneg_right hcoeff_le hnn
  have hlap_v : ∃ K R' : ℝ, 0 ≤ K ∧ 0 < R' ∧ ∀ w : ℂ, ‖w‖ ≤ R' →
      |dx (dx v) (z₀ + w) + dy (dy v) (z₀ + w)| ≤ K * ‖w‖ ^ (m - 1) := by
    refine ⟨Klap, R, by positivity, hR, fun w hw => ?_⟩
    have hmem : z₀ + w ∈ Metric.closedBall z₀ R := by rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have h1 := (strong_el_P_expanded hΩ hc hU hel (z₀ + w) (hcl_sub hmem)).2
    rw [h1, abs_neg]
    have hpm := hpow_le w hw
    have ha1 := mul_le_mul (hMkx _ hmem) (hO_vx w hw) (abs_nonneg _) hMkx_nn
    have ha2 := mul_le_mul (hMky _ hmem) (hO_vy w hw) (abs_nonneg _) hMky_nn
    have ha3 := mul_le_mul (hMA1 _ hmem) (hO_ux w hw) (abs_nonneg _) hMA1_nn
    have ha4 := mul_le_mul (hMA2 _ hmem) (hO_uy w hw) (abs_nonneg _) hMA2_nn
    have ha5 := mul_le_mul (hMb _ hmem) ((hO_u w hw).trans (mul_le_mul_of_nonneg_left hpm hKu)) (abs_nonneg _) hMb_nn
    have ha6 := mul_le_mul (hMc _ hmem) ((hO_v w hw).trans (mul_le_mul_of_nonneg_left hpm hKv)) (abs_nonneg _) hMc_nn
    have ht1 := abs_add_le (dx k (z₀ + w) / k (z₀ + w) * dx v (z₀ + w) + dy k (z₀ + w) / k (z₀ + w) * dy v (z₀ + w) -
      2 * (A₁ (z₀ + w) * dx u (z₀ + w) + A₂ (z₀ + w) * dy u (z₀ + w)) -
      ((dx k (z₀ + w) * A₁ (z₀ + w) + dy k (z₀ + w) * A₂ (z₀ + w)) / k (z₀ + w) + dx A₁ (z₀ + w) + dy A₂ (z₀ + w)) * u (z₀ + w))
      ((s (z₀ + w) / (2 * k (z₀ + w)) * (q (z₀ + w) - ‖U.1 (z₀ + w)‖ ^ 2) - (A₁ (z₀ + w) ^ 2 + A₂ (z₀ + w) ^ 2)) * v (z₀ + w))
    have ht2 := abs_sub (dx k (z₀ + w) / k (z₀ + w) * dx v (z₀ + w) + dy k (z₀ + w) / k (z₀ + w) * dy v (z₀ + w) -
      2 * (A₁ (z₀ + w) * dx u (z₀ + w) + A₂ (z₀ + w) * dy u (z₀ + w)))
      (((dx k (z₀ + w) * A₁ (z₀ + w) + dy k (z₀ + w) * A₂ (z₀ + w)) / k (z₀ + w) + dx A₁ (z₀ + w) + dy A₂ (z₀ + w)) * u (z₀ + w))
    have ht3 := abs_sub (dx k (z₀ + w) / k (z₀ + w) * dx v (z₀ + w) + dy k (z₀ + w) / k (z₀ + w) * dy v (z₀ + w))
      (2 * (A₁ (z₀ + w) * dx u (z₀ + w) + A₂ (z₀ + w) * dy u (z₀ + w)))
    have ht4 := abs_add_le (dx k (z₀ + w) / k (z₀ + w) * dx v (z₀ + w)) (dy k (z₀ + w) / k (z₀ + w) * dy v (z₀ + w))
    have ht5 := abs_add_le (A₁ (z₀ + w) * dx u (z₀ + w)) (A₂ (z₀ + w) * dy u (z₀ + w))
    have h2abs : |(2 : ℝ)| = 2 := abs_of_pos two_pos
    rw [abs_mul (2 : ℝ) (A₁ (z₀ + w) * dx u (z₀ + w) + A₂ (z₀ + w) * dy u (z₀ + w)), h2abs] at ht3
    simp only [abs_mul] at ha1 ha2 ha3 ha4 ha5 ha6 ht4 ht5
    have hnn := pow_nonneg (norm_nonneg w) (m - 1)
    have hcoeff_le : Mkx * Kvx + Mky * Kvy + 2 * MA1 * Kux + 2 * MA2 * Kuy +
        Mb * R * Ku + Mc * R * Kv ≤ Klap := by
      have hex : 0 ≤ Mkx * Kux + Mky * Kuy + 2 * MA1 * Kvx + 2 * MA2 * Kvy +
          Mb * R * Kv + Mc * R * Ku := by positivity
      dsimp [Klap]; linarith only [hex]
    calc |dx k (z₀ + w) / k (z₀ + w) * dx v (z₀ + w) + dy k (z₀ + w) / k (z₀ + w) * dy v (z₀ + w) -
            2 * (A₁ (z₀ + w) * dx u (z₀ + w) + A₂ (z₀ + w) * dy u (z₀ + w)) -
            ((dx k (z₀ + w) * A₁ (z₀ + w) + dy k (z₀ + w) * A₂ (z₀ + w)) / k (z₀ + w) + dx A₁ (z₀ + w) + dy A₂ (z₀ + w)) * u (z₀ + w) +
            (s (z₀ + w) / (2 * k (z₀ + w)) * (q (z₀ + w) - ‖U.1 (z₀ + w)‖ ^ 2) - (A₁ (z₀ + w) ^ 2 + A₂ (z₀ + w) ^ 2)) * v (z₀ + w)|
        ≤ (Mkx * Kvx + Mky * Kvy + 2 * MA1 * Kux + 2 * MA2 * Kuy + Mb * R * Ku + Mc * R * Kv) * ‖w‖ ^ (m - 1) := by
          simp only [abs_mul] at ht1 ht2
          dsimp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply] at ha1 ha2 ha5 ha6
          linarith only [ht1, ht2, ht3, ht4, ht5, ha1, ha2, ha3, ha4, ha5, ha6]
      _ ≤ Klap * ‖w‖ ^ (m - 1) := mul_le_mul_of_nonneg_right hcoeff_le hnn
  obtain ⟨u_c, huc⟩ := harmonic_leading_complex hu (fun i j hij => (hvan i j hij).1) hlap_u
  obtain ⟨v_c, hvc⟩ := harmonic_leading_complex hv (fun i j hij => (hvan i j hij).2) hlap_v
  have hne_pair : u_c ≠ 0 ∨ v_c ≠ 0 := by
    by_contra hall; push Not at hall
    have hdu0 : ∀ w : ℂ, dirPow m u w z₀ = 0 := fun w => by
      have := huc w; rw [hall.1, zero_mul, Complex.zero_re] at this
      exact (div_eq_zero_iff.mp this).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    have hdv0 : ∀ w : ℂ, dirPow m v w z₀ = 0 := fun w => by
      have := hvc w; rw [hall.2, zero_mul, Complex.zero_re] at this
      exact (div_eq_zero_iff.mp this).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    have hzero_coeff : ∀ {g : ℂ → ℝ}, (∀ w : ℂ, dirPow m g w z₀ = 0) →
        ∀ j ≤ m, dxy j (m - j) g z₀ = 0 := fun {g} hg0 j hj => by
      let P : Polynomial ℝ := ∑ i ∈ Finset.range (m + 1), Polynomial.monomial i ((Nat.choose m i : ℝ) * dxy i (m - i) g z₀)
      have hP0 : P = 0 := Polynomial.funext fun x => by
        dsimp only [P]
        rw [show Polynomial.eval x _ = ∑ i ∈ Finset.range (m + 1), Polynomial.eval x _ from
          map_sum (Polynomial.evalRingHom x) _ _, Polynomial.eval_zero]
        have heq := hg0 ⟨x, 1⟩
        dsimp [dirPow] at heq
        simpa [Polynomial.eval_monomial, mul_assoc, mul_left_comm, mul_comm] using heq
      have hc : P.coeff j = 0 := by rw [hP0, Polynomial.coeff_zero]
      have hc' : (Nat.choose m j : ℝ) * dxy j (m - j) g z₀ = 0 := by
        rw [← hc]
        have hlc : P.coeff j = ∑ i ∈ Finset.range (m + 1),
            (Polynomial.monomial i ((Nat.choose m i : ℝ) * dxy i (m - i) g z₀)).coeff j := by
          change (Polynomial.lcoeff ℝ j) P =
            ∑ i ∈ Finset.range (m + 1), (Polynomial.lcoeff ℝ j)
              (Polynomial.monomial i ((Nat.choose m i : ℝ) * dxy i (m - i) g z₀))
          exact map_sum (Polynomial.lcoeff ℝ j) _ _
        rw [hlc, Finset.sum_eq_single j]
        · simp [Polynomial.coeff_monomial]
        · intro i _ hij; simp [Polynomial.coeff_monomial, hij]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      exact (mul_eq_zero.mp hc').resolve_left (Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne')
    rcases hne₀ with hu_ne | hv_ne
    · exact hu_ne (by simpa [show m - i₀ = j₀ by omega] using hzero_coeff hdu0 i₀ (by omega))
    · exact hv_ne (by simpa [show m - i₀ = j₀ by omega] using hzero_coeff hdv0 i₀ (by omega))
  obtain ⟨Kru, hKru, hru⟩ := taylor_leading_bound m hu z₀ hR hvan_u
  obtain ⟨Krv, hKrv, hrv⟩ := taylor_leading_bound m hv z₀ hR hvan_v
  refine ⟨m, u_c, v_c, hm_ge1, hne_pair, hvan, huc, hvc, R, Kru + Krv, hR, by positivity, hcl_sub, fun w hw => ?_⟩
  dsimp only
  have hre_id : (((u_c + Complex.I * v_c) / 2) * w ^ m +
      ((starRingEnd ℂ u_c + Complex.I * starRingEnd ℂ v_c) / 2) * (starRingEnd ℂ w) ^ m).re = (u_c * w ^ m).re := by
    have hconj : (starRingEnd ℂ u_c) * (starRingEnd ℂ w) ^ m = starRingEnd ℂ (u_c * w ^ m) := by simp
    have hconj2 : (starRingEnd ℂ v_c) * (starRingEnd ℂ w) ^ m = starRingEnd ℂ (v_c * w ^ m) := by simp
    have hlin : ((u_c + Complex.I * v_c) / 2) * w ^ m +
        ((starRingEnd ℂ u_c + Complex.I * starRingEnd ℂ v_c) / 2) * (starRingEnd ℂ w) ^ m =
        ((u_c * w ^ m) + starRingEnd ℂ (u_c * w ^ m)) / 2 +
        Complex.I * (((v_c * w ^ m) + starRingEnd ℂ (v_c * w ^ m)) / 2) := by
      rw [← hconj, ← hconj2]; ring
    rw [hlin]
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.div_ofNat_im, Complex.conj_im]
    ring
  have him_id : (((u_c + Complex.I * v_c) / 2) * w ^ m +
      ((starRingEnd ℂ u_c + Complex.I * starRingEnd ℂ v_c) / 2) * (starRingEnd ℂ w) ^ m).im = (v_c * w ^ m).re := by
    have hconj : (starRingEnd ℂ u_c) * (starRingEnd ℂ w) ^ m = starRingEnd ℂ (u_c * w ^ m) := by simp
    have hconj2 : (starRingEnd ℂ v_c) * (starRingEnd ℂ w) ^ m = starRingEnd ℂ (v_c * w ^ m) := by simp
    have hlin : ((u_c + Complex.I * v_c) / 2) * w ^ m +
        ((starRingEnd ℂ u_c + Complex.I * starRingEnd ℂ v_c) / 2) * (starRingEnd ℂ w) ^ m =
        ((u_c * w ^ m) + starRingEnd ℂ (u_c * w ^ m)) / 2 +
        Complex.I * (((v_c * w ^ m) + starRingEnd ℂ (v_c * w ^ m)) / 2) := by
      rw [← hconj, ← hconj2]; ring
    rw [hlin]
    simp only [Complex.add_im, Complex.div_ofNat_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.add_re, Complex.div_ofNat_re]
    ring
  have hu_e := hru w hw; rw [huc w] at hu_e
  have hv_e := hrv w hw; rw [hvc w] at hv_e
  calc ‖U.1 (z₀ + w) - (((u_c + Complex.I * v_c) / 2) * w ^ m +
          ((starRingEnd ℂ u_c + Complex.I * starRingEnd ℂ v_c) / 2) * (starRingEnd ℂ w) ^ m)‖
      ≤ |(U.1 (z₀ + w) - (((u_c + Complex.I * v_c) / 2) * w ^ m +
          ((starRingEnd ℂ u_c + Complex.I * starRingEnd ℂ v_c) / 2) * (starRingEnd ℂ w) ^ m)).re| +
        |(U.1 (z₀ + w) - (((u_c + Complex.I * v_c) / 2) * w ^ m +
          ((starRingEnd ℂ u_c + Complex.I * starRingEnd ℂ v_c) / 2) * (starRingEnd ℂ w) ^ m)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |u (z₀ + w) - (u_c * w ^ m).re| + |v (z₀ + w) - (v_c * w ^ m).re| := by
        simp only [Complex.sub_re, Complex.sub_im, hre_id, him_id]; rfl
    _ ≤ (Kru + Krv) * ‖w‖ ^ (m + 1) := by linarith only [hu_e, hv_e]

/-! ### Part 2: Radial derivative identity in central radial gauge & `‖C‖ ≤ ‖D‖` -/

lemma b_radial_deriv_id {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {h : ℝ} {U' : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hH : ∀ z ∈ closure Ω, H z = h)
    (hU' : okS U') (hel : LocalEL Ω k a s q H U')
    {z₀ : ℂ}
    (hA1_rad : ∀ z, U'.2.1 z = -(z - z₀).im * ∫ t in Set.Ioc (0 : ℝ) 1, t * B U' (z₀ + (t : ℂ) * (z - z₀)))
    (hA2_rad : ∀ z, U'.2.2 z = (z - z₀).re * ∫ t in Set.Ioc (0 : ℝ) 1, t * B U' (z₀ + (t : ℂ) * (z - z₀)))
    {z : ℂ} (hz : z ∈ Ω) :
    let u : ℂ → ℝ := fun w => (U'.1 w).re
    let v : ℂ → ℝ := fun w => (U'.1 w).im
    let b : ℂ → ℝ := fun w => a w * B U' w
    let w : ℂ := z - z₀
    w.re * dx b z + w.im * dy b z =
      k z * (v z * (w.re * dy u z - w.im * dx u z) - u z * (w.re * dy v z - w.im * dx v z)) +
      k z * ‖U'.1 z‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) *
        ∫ t in Set.Ioc (0 : ℝ) 1, t * B U' (z₀ + (t : ℂ) * w) := by
  intro u v b w
  have hu := contDiff_re hU'.1; have hv := contDiff_im hU'.1
  have hev : (fun t => Yfield a H U' t) =ᶠ[nhds z] fun t => b t - h :=
    Filter.eventually_of_mem (hΩ.1.mem_nhds hz) fun t ht => by dsimp [Yfield, b]; rw [hH t (subset_closure ht)]
  have hdx_b : dx b z = -k z * (starRingEnd ℂ (U'.1 z) * covY U' z).im := by
    have h1 := hel.hdxY z hz
    rw [show dx (Yfield a H U') z = dx b z by
      rw [dx_eq_fderiv ((contDiff_Yfield hc hU').differentiable smTop_ne_zero z), hev.fderiv_eq,
          fderiv_sub_const, ← dx_eq_fderiv ((hc.2.1.mul (contDiff_B hU')).differentiable smTop_ne_zero z)]] at h1
    exact h1
  have hdy_b : dy b z = k z * (starRingEnd ℂ (U'.1 z) * covX U' z).im := by
    have h1 := hel.hdyY z hz
    rw [show dy (Yfield a H U') z = dy b z by
      rw [dy_eq_fderiv ((contDiff_Yfield hc hU').differentiable smTop_ne_zero z), hev.fderiv_eq,
          fderiv_sub_const, ← dy_eq_fderiv ((hc.2.1.mul (contDiff_B hU')).differentiable smTop_ne_zero z)]] at h1
    exact h1
  have hdrX : deriv (fun t : ℝ => U'.1 (z + (t : ℂ))) 0 = ⟨dx u z, dx v z⟩ := by
    rw [deriv_x_eq_fderiv (hU'.1.differentiable smTop_ne_zero z)]
    apply Complex.ext
    · rw [dx_eq_fderiv (hu.differentiable smTop_ne_zero z)]
      exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) (Complex.reCLM.hasFDerivAt.comp z (hU'.1.differentiable smTop_ne_zero z).hasFDerivAt).fderiv).symm
    · rw [dx_eq_fderiv (hv.differentiable smTop_ne_zero z)]
      exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) (Complex.imCLM.hasFDerivAt.comp z (hU'.1.differentiable smTop_ne_zero z).hasFDerivAt).fderiv).symm
  have hdrY : deriv (fun t : ℝ => U'.1 (z + Complex.I * (t : ℂ))) 0 = ⟨dy u z, dy v z⟩ := by
    rw [deriv_y_eq_fderiv (hU'.1.differentiable smTop_ne_zero z)]
    apply Complex.ext
    · rw [dy_eq_fderiv (hu.differentiable smTop_ne_zero z)]
      exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) (Complex.reCLM.hasFDerivAt.comp z (hU'.1.differentiable smTop_ne_zero z).hasFDerivAt).fderiv).symm
    · rw [dy_eq_fderiv (hv.differentiable smTop_ne_zero z)]
      exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) (Complex.imCLM.hasFDerivAt.comp z (hU'.1.differentiable smTop_ne_zero z).hasFDerivAt).fderiv).symm
  have hns : (U'.1 z).re ^ 2 + (U'.1 z).im ^ 2 = ‖U'.1 z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  let J : ℝ := ∫ t in Set.Ioc (0 : ℝ) 1, t * B U' (z₀ + (t : ℂ) * w)
  have hA1z : U'.2.1 z = -w.im * J := hA1_rad z
  have hA2z : U'.2.2 z = w.re * J := hA2_rad z
  have hcovX_eq : covX U' z = ⟨dx u z, dx v z⟩ - Complex.I * ((-w.im * J : ℝ) : ℂ) * U'.1 z := by
    dsimp [covX]; rw [hdrX, hA1z]
  have hcovY_eq : covY U' z = ⟨dy u z, dy v z⟩ - Complex.I * ((w.re * J : ℝ) : ℂ) * U'.1 z := by
    dsimp [covY]; rw [hdrY, hA2z]
  rw [hdx_b, hdy_b, hcovX_eq, hcovY_eq]
  change w.re * (-k z * ((starRingEnd ℂ (U'.1 z)) * (⟨dy u z, dy v z⟩ - Complex.I * ((w.re * J : ℝ) : ℂ) * U'.1 z)).im) +
    w.im * (k z * ((starRingEnd ℂ (U'.1 z)) * (⟨dx u z, dx v z⟩ - Complex.I * ((-w.im * J : ℝ) : ℂ) * U'.1 z)).im) =
    k z * (v z * (w.re * dy u z - w.im * dx u z) - u z * (w.re * dy v z - w.im * dx v z)) +
    k z * ‖U'.1 z‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) * J
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [← hns]; dsimp [u, v]; ring

lemma dirPow_ang_eq {m : ℕ} (hm_ge1 : 1 ≤ m) {f : ℂ → ℝ} {c : ℂ} (hf : ContDiff ℝ smTop f) {z₀ : ℂ}
    (hlead : ∀ w : ℂ, dirPow m f w z₀ / (Nat.factorial m : ℝ) = (c * w ^ m).re)
    (w : ℂ) :
    (w.re * dirPow (m - 1) (dy f) w z₀ - w.im * dirPow (m - 1) (dx f) w z₀) / (Nat.factorial (m - 1) : ℝ) =
      (m : ℝ) * (c * Complex.I * w ^ m).re := by
  have hp_cd : ContDiff ℝ smTop (fun z : ℂ => (c * z ^ m).re) :=
    Complex.reCLM.contDiff.comp (contDiff_const.mul (contDiff_id.pow m))
  have hdx_p : ∀ z : ℂ, dx (fun t => dirPow m f t z₀ / (Nat.factorial m : ℝ)) z =
      dirPow (m - 1) (dx f) z z₀ / (Nat.factorial (m - 1) : ℝ) := fun z => by
    have hdx_mon : ∀ (j : ℕ), dx (fun t : ℂ => t.re ^ j * t.im ^ (m - j)) z =
        if j = 0 then 0 else (j : ℝ) * z.re ^ (j - 1) * z.im ^ (m - j) := fun j => by
      have hre : HasFDerivAt (fun t : ℂ => t.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
      have him : HasFDerivAt (fun t : ℂ => t.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
      have hfd := (hre.pow j).mul (him.pow (m - j))
      rw [show dx (fun t : ℂ => t.re ^ j * t.im ^ (m - j)) z = fderiv ℝ ((fun t : ℂ => t.re ^ j) * (fun t : ℂ => t.im ^ (m - j))) z 1 from dx_eq_fderiv hfd.differentiableAt,
          hfd.fderiv, add_apply, smul_apply, smul_apply]
      cases j <;> simp [smul_eq_mul]; ring
    have hsum_d : dx (fun t : ℂ => ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * dxy j (m - j) f z₀ * t.re ^ j * t.im ^ (m - j)) z =
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * dxy j (m - j) f z₀ * dx (fun t : ℂ => t.re ^ j * t.im ^ (m - j)) z := by
      have hfd_each : ∀ j : ℕ, DifferentiableAt ℝ (fun t : ℂ => (Nat.choose m j : ℝ) * dxy j (m - j) f z₀ * t.re ^ j * t.im ^ (m - j)) z := fun j =>
        ((contDiff_const.mul (Complex.reCLM.contDiff.pow j)).mul (Complex.imCLM.contDiff.pow (m - j))).differentiable smTop_ne_zero z
      have hsum_fn : (fun t : ℂ => ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * dxy j (m - j) f z₀ * t.re ^ j * t.im ^ (m - j)) =
          ∑ j ∈ Finset.range (m + 1), fun t : ℂ => (Nat.choose m j : ℝ) * dxy j (m - j) f z₀ * t.re ^ j * t.im ^ (m - j) :=
        funext fun _ => by simp [Finset.sum_apply]
      rw [hsum_fn, dx_eq_fderiv (DifferentiableAt.sum fun j _ => hfd_each j),
          fderiv_sum fun j _ => hfd_each j, sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm_d : DifferentiableAt ℝ (fun t : ℂ => t.re ^ j * t.im ^ (m - j)) z :=
        ((Complex.reCLM.contDiff.pow j).mul (Complex.imCLM.contDiff.pow (m - j))).differentiable smTop_ne_zero z
      have hfc := ((hm_d.hasFDerivAt).const_mul ((Nat.choose m j : ℝ) * dxy j (m - j) f z₀))
      rw [show (fun t : ℂ => (Nat.choose m j : ℝ) * dxy j (m - j) f z₀ * t.re ^ j * t.im ^ (m - j)) =
            fun t => ((Nat.choose m j : ℝ) * dxy j (m - j) f z₀) * (t.re ^ j * t.im ^ (m - j)) from funext fun _ => by ring,
          hfc.fderiv, smul_apply, smul_eq_mul, ← dx_eq_fderiv hm_d]
    have hdiv_d : dx (fun t : ℂ => dirPow m f t z₀ / (Nat.factorial m : ℝ)) z =
        dx (fun t : ℂ => dirPow m f t z₀) z / (Nat.factorial m : ℝ) := by
      have hdp : DifferentiableAt ℝ (fun t : ℂ => dirPow m f t z₀) z := by
        have he : (fun t : ℂ => dirPow m f t z₀) = fun t => ∑ j ∈ Finset.range (m + 1),
            (Nat.choose m j : ℝ) * dxy j (m - j) f z₀ * t.re ^ j * t.im ^ (m - j) := funext fun _ => by
          dsimp only [dirPow]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [he]
        exact DifferentiableAt.fun_sum fun j _ =>
          ((contDiff_const.mul (Complex.reCLM.contDiff.pow j)).mul (Complex.imCLM.contDiff.pow (m - j))).differentiable smTop_ne_zero z
      have heq_mul : (fun t : ℂ => dirPow m f t z₀ / (Nat.factorial m : ℝ)) =
          fun t => (Nat.factorial m : ℝ)⁻¹ * dirPow m f t z₀ := funext fun _ => by ring
      rw [heq_mul, dx_eq_fderiv (hdp.const_mul _),
          (hdp.hasFDerivAt.const_mul _).fderiv, smul_apply, smul_eq_mul,
          ← dx_eq_fderiv hdp]; ring
    rw [hdiv_d, show (fun t : ℂ => dirPow m f t z₀) = fun t => ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * dxy j (m - j) f z₀ * t.re ^ j * t.im ^ (m - j) from funext fun _ => by
      dsimp only [dirPow]; exact Finset.sum_congr rfl fun _ _ => by ring]
    have hdx_m : ∀ j, dx (fun t : ℂ => t.re ^ j * t.im ^ (m - 1 + 1 - j)) z =
        if j = 0 then 0 else (j : ℝ) * z.re ^ (j - 1) * z.im ^ (m - 1 + 1 - j) := by
      simpa [show m - 1 + 1 = m by omega] using hdx_mon
    rw [hsum_d, show m = (m - 1) + 1 by omega, Finset.sum_range_succ',
        hdx_m 0, ite_eq_left rfl, mul_zero, add_zero,
        Nat.factorial_succ, Nat.cast_mul]
    rw [Finset.sum_div]
    dsimp only [dirPow]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hdx_m (j + 1), ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
    have hj_le : j ≤ m - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (Nat.choose ((m - 1) + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (((m - 1) + 1 : ℕ) : ℝ) * (Nat.choose (m - 1) j : ℝ) := by
      have hnat : (m - 1 + 1).choose (j + 1) * (j + 1) = (m - 1 + 1) * (m - 1).choose j := by
        have := Nat.add_one_mul_choose_eq (m - 1) j; linarith
      exact_mod_cast hnat
    have hdxy : dxy (j + 1) (m - 1 + 1 - (j + 1)) f z₀ = dxy j (m - 1 - j) (dx f) z₀ := by
      rw [show m - 1 + 1 - (j + 1) = m - 1 - j by omega]
      dsimp [dxy]
      exact (congrFun (congrArg (dx^[j]) (dx_dy_iter_comm (m - 1 - j) hf)) z₀)
    have hm_ne : (((m - 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hf_ne : (Nat.factorial (m - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show m - 1 + 1 - (j + 1) = m - 1 - j by omega, show m - 1 + 1 - 1 = m - 1 by omega] at *
    rw [hdxy]; field_simp [hm_ne, hf_ne]
    calc (Nat.choose (m - 1 + 1) (j + 1) : ℝ) * dxy j (m - 1 - j) (dx f) z₀ *
            ((j + 1 : ℕ) : ℝ) * z.re ^ j * z.im ^ (m - 1 - j)
        = ((Nat.choose (m - 1 + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
            dxy j (m - 1 - j) (dx f) z₀ * z.re ^ j * z.im ^ (m - 1 - j) := by ring
      _ = (((m - 1) + 1 : ℕ) : ℝ) * (Nat.choose (m - 1) j : ℝ) *
            dxy j (m - 1 - j) (dx f) z₀ * z.re ^ j * z.im ^ (m - 1 - j) := by rw [hch]
      _ = _ := by ring
  have hdy_p : ∀ z : ℂ, dy (fun t => dirPow m f t z₀ / (Nat.factorial m : ℝ)) z =
      dirPow (m - 1) (dy f) z z₀ / (Nat.factorial (m - 1) : ℝ) := fun z => by
    have hdy_mon : ∀ (j : ℕ), dy (fun t : ℂ => t.re ^ j * t.im ^ (m - j)) z =
        if m - j = 0 then 0 else ((m - j : ℕ) : ℝ) * z.re ^ j * z.im ^ (m - j - 1) := fun j => by
      have hre : HasFDerivAt (fun t : ℂ => t.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
      have him : HasFDerivAt (fun t : ℂ => t.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
      have hfd := (hre.pow j).mul (him.pow (m - j))
      rw [show dy (fun t : ℂ => t.re ^ j * t.im ^ (m - j)) z = fderiv ℝ ((fun t : ℂ => t.re ^ j) * (fun t : ℂ => t.im ^ (m - j))) z Complex.I from dy_eq_fderiv hfd.differentiableAt,
          hfd.fderiv, add_apply, smul_apply, smul_apply]
      cases hm_j : m - j <;> simp [smul_eq_mul]; ring
    have hsum_d : dy (fun t : ℂ => ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * dxy j (m - j) f z₀ * t.re ^ j * t.im ^ (m - j)) z =
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * dxy j (m - j) f z₀ * dy (fun t : ℂ => t.re ^ j * t.im ^ (m - j)) z := by
      have hfd_each : ∀ j : ℕ, DifferentiableAt ℝ (fun t : ℂ => (Nat.choose m j : ℝ) * dxy j (m - j) f z₀ * t.re ^ j * t.im ^ (m - j)) z := fun j =>
        ((contDiff_const.mul (Complex.reCLM.contDiff.pow j)).mul (Complex.imCLM.contDiff.pow (m - j))).differentiable smTop_ne_zero z
      have hsum_fn : (fun t : ℂ => ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * dxy j (m - j) f z₀ * t.re ^ j * t.im ^ (m - j)) =
          ∑ j ∈ Finset.range (m + 1), fun t : ℂ => (Nat.choose m j : ℝ) * dxy j (m - j) f z₀ * t.re ^ j * t.im ^ (m - j) :=
        funext fun _ => by simp [Finset.sum_apply]
      rw [hsum_fn, dy_eq_fderiv (DifferentiableAt.sum fun j _ => hfd_each j),
          fderiv_sum fun j _ => hfd_each j, sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm_d : DifferentiableAt ℝ (fun t : ℂ => t.re ^ j * t.im ^ (m - j)) z :=
        ((Complex.reCLM.contDiff.pow j).mul (Complex.imCLM.contDiff.pow (m - j))).differentiable smTop_ne_zero z
      have hfc := ((hm_d.hasFDerivAt).const_mul ((Nat.choose m j : ℝ) * dxy j (m - j) f z₀))
      rw [show (fun t : ℂ => (Nat.choose m j : ℝ) * dxy j (m - j) f z₀ * t.re ^ j * t.im ^ (m - j)) =
            fun t => ((Nat.choose m j : ℝ) * dxy j (m - j) f z₀) * (t.re ^ j * t.im ^ (m - j)) from funext fun _ => by ring,
          hfc.fderiv, smul_apply, smul_eq_mul, ← dy_eq_fderiv hm_d]
    have hdiv_d : dy (fun t : ℂ => dirPow m f t z₀ / (Nat.factorial m : ℝ)) z =
        dy (fun t : ℂ => dirPow m f t z₀) z / (Nat.factorial m : ℝ) := by
      have hdp : DifferentiableAt ℝ (fun t : ℂ => dirPow m f t z₀) z := by
        have he : (fun t : ℂ => dirPow m f t z₀) = fun t => ∑ j ∈ Finset.range (m + 1),
            (Nat.choose m j : ℝ) * dxy j (m - j) f z₀ * t.re ^ j * t.im ^ (m - j) := funext fun _ => by
          dsimp only [dirPow]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [he]
        exact DifferentiableAt.fun_sum fun j _ =>
          ((contDiff_const.mul (Complex.reCLM.contDiff.pow j)).mul (Complex.imCLM.contDiff.pow (m - j))).differentiable smTop_ne_zero z
      have heq_mul : (fun t : ℂ => dirPow m f t z₀ / (Nat.factorial m : ℝ)) =
          fun t => (Nat.factorial m : ℝ)⁻¹ * dirPow m f t z₀ := funext fun _ => by ring
      rw [heq_mul, dy_eq_fderiv (hdp.const_mul _),
          (hdp.hasFDerivAt.const_mul _).fderiv, smul_apply, smul_eq_mul,
          ← dy_eq_fderiv hdp]; ring
    rw [hdiv_d, show (fun t : ℂ => dirPow m f t z₀) = fun t => ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * dxy j (m - j) f z₀ * t.re ^ j * t.im ^ (m - j) from funext fun _ => by
      dsimp only [dirPow]; exact Finset.sum_congr rfl fun _ _ => by ring]
    have hdy_m : ∀ j, dy (fun t : ℂ => t.re ^ j * t.im ^ (m - 1 + 1 - j)) z =
        if m - 1 + 1 - j = 0 then 0 else ((m - 1 + 1 - j : ℕ) : ℝ) * z.re ^ j * z.im ^ (m - 1 + 1 - j - 1) := by
      simpa [show m - 1 + 1 = m by omega] using hdy_mon
    rw [hsum_d, show m = (m - 1) + 1 by omega, Finset.sum_range_succ,
        hdy_m ((m - 1) + 1), Nat.sub_self, ite_eq_left rfl, mul_zero, add_zero,
        Nat.factorial_succ, Nat.cast_mul]
    rw [Finset.sum_div]
    dsimp only [dirPow]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hdy_m j]
    have hj_le : j ≤ m - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub_ne : (m - 1) + 1 - j ≠ 0 := by omega
    rw [ite_eq_right hsub_ne]
    have hch : (Nat.choose ((m - 1) + 1) j : ℝ) * (((m - 1) + 1 - j : ℕ) : ℝ) =
        (((m - 1) + 1 : ℕ) : ℝ) * (Nat.choose (m - 1) j : ℝ) := by
      have h6 : Nat.choose (m - 1 + 1) (m - 1 - j + 1) * (m - 1 - j + 1) =
          (m - 1 + 1) * Nat.choose (m - 1) (m - 1 - j) := by
        have := Nat.add_one_mul_choose_eq (m - 1) (m - 1 - j); linarith
      have hs1 : Nat.choose (m - 1 + 1) (m - 1 - j + 1) = Nat.choose (m - 1 + 1) j := by
        rw [show m - 1 - j + 1 = m - 1 + 1 - j by omega, Nat.choose_symm (by omega)]
      have hs2 : Nat.choose (m - 1) (m - 1 - j) = Nat.choose (m - 1) j := Nat.choose_symm hj_le
      rw [hs1, hs2, show m - 1 - j + 1 = m - 1 + 1 - j by omega] at h6
      exact_mod_cast h6
    have hdxy : dxy j (m - 1 + 1 - j) f z₀ = dxy j (m - 1 - j) (dy f) z₀ := by
      rw [show m - 1 + 1 - j = (m - 1 - j) + 1 by omega]; rfl
    have hm_ne : (((m - 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hf_ne : (Nat.factorial (m - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show m - 1 + 1 - j - 1 = m - 1 - j by omega, show m - 1 + 1 - 1 = m - 1 by omega, hdxy]
    field_simp [hm_ne, hf_ne]
    calc (Nat.choose (m - 1 + 1) j : ℝ) * dxy j (m - 1 - j) (dy f) z₀ *
            (((m - 1) + 1 - j : ℕ) : ℝ) * z.re ^ j * z.im ^ (m - 1 - j)
        = ((Nat.choose (m - 1 + 1) j : ℝ) * (((m - 1) + 1 - j : ℕ) : ℝ)) *
            dxy j (m - 1 - j) (dy f) z₀ * z.re ^ j * z.im ^ (m - 1 - j) := by ring
      _ = (((m - 1) + 1 : ℕ) : ℝ) * (Nat.choose (m - 1) j : ℝ) *
            dxy j (m - 1 - j) (dy f) z₀ * z.re ^ j * z.im ^ (m - 1 - j) := by rw [hch]
      _ = _ := by ring
  -- Now differentiate `t ↦ (c * (exp (I t) * w)^m).re` at `t = 0` in two ways!
  have hγ : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)) * w) (Complex.I * w) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I
    have h2 := (Complex.hasDerivAt_exp _).comp (0 : ℝ) h1
    simpa using h2.mul_const w
  have hlhs : HasDerivAt (fun t : ℝ => (c * (Complex.exp (Complex.I * (t : ℂ)) * w) ^ m).re)
      (w.re * dirPow (m - 1) (dy f) w z₀ / (Nat.factorial (m - 1) : ℝ) -
        w.im * dirPow (m - 1) (dx f) w z₀ / (Nat.factorial (m - 1) : ℝ)) 0 := by
    have hfun : (fun t : ℝ => (c * (Complex.exp (Complex.I * (t : ℂ)) * w) ^ m).re) =
        fun t : ℝ => dirPow m f (Complex.exp (Complex.I * (t : ℂ)) * w) z₀ / (Nat.factorial m : ℝ) :=
      funext fun t => (hlead _).symm
    rw [hfun]
    have hp_eq : (fun z : ℂ => dirPow m f z z₀ / (Nat.factorial m : ℝ)) = fun z => (c * z ^ m).re := funext hlead
    have hfd : HasFDerivAt (fun z : ℂ => dirPow m f z z₀ / (Nat.factorial m : ℝ))
        (fderiv ℝ (fun z : ℂ => dirPow m f z z₀ / (Nat.factorial m : ℝ)) w) (Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) * w) := by
      simpa using ((hp_eq ▸ hp_cd).differentiable smTop_ne_zero w).hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hγ
    refine hcomp.congr_deriv ?_
    have hv_eq : Complex.I * w = (-w.im) • (1 : ℂ) + w.re • Complex.I := by apply Complex.ext <;> simp
    have hfdd : DifferentiableAt ℝ (fun z : ℂ => dirPow m f z z₀ / (Nat.factorial m : ℝ)) w :=
      (hp_eq ▸ hp_cd).differentiable smTop_ne_zero w
    rw [hv_eq, map_add, map_smul, map_smul,
        ← dx_eq_fderiv hfdd, ← dy_eq_fderiv hfdd, hdx_p w, hdy_p w]
    simp [smul_eq_mul]; ring
  have hrhs : HasDerivAt (fun t : ℝ => (c * (Complex.exp (Complex.I * (t : ℂ)) * w) ^ m).re)
      ((m : ℝ) * (c * Complex.I * w ^ m).re) 0 := by
    have hpow := (hγ.pow m).const_mul c
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hpow
    refine hre.congr_deriv ?_
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Complex.reCLM_apply]
    have hmul : c * ((m : ℂ) * w ^ (m - 1) * (Complex.I * w)) = (m : ℂ) * (c * Complex.I * w ^ m) := by
      have : w ^ (m - 1) * w = w ^ m := by conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      calc _ = (m : ℂ) * (c * Complex.I * (w ^ (m - 1) * w)) := by ring
        _ = _ := by rw [this]
    rw [hmul, Complex.mul_re]; simp
  have heq := hlhs.unique hrhs
  rw [sub_div]; exact heq

/-! ### Part 3: Ruling out `‖C‖ < ‖D‖` and `‖C‖ = ‖D‖` -/

lemma rule_out_lt_mod {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {h : ℝ} {U' : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hH : ∀ z ∈ closure Ω, H z = h)
    (hU' : okS U') (hel : LocalEL Ω k a s q H U')
    (hb_nn : ∀ z ∈ Ω, 0 ≤ a z * B U' z)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hb₀ : a z₀ * B U' z₀ = 0)
    (hA1_rad : ∀ z, U'.2.1 z = -(z - z₀).im * ∫ t in Set.Ioc (0 : ℝ) 1, t * B U' (z₀ + (t : ℂ) * (z - z₀)))
    (hA2_rad : ∀ z, U'.2.2 z = (z - z₀).re * ∫ t in Set.Ioc (0 : ℝ) 1, t * B U' (z₀ + (t : ℂ) * (z - z₀)))
    {m : ℕ} (hm : 1 ≤ m) {u_c v_c : ℂ}
    (hvan : ∀ i j : ℕ, i + j < m → dxy i j (fun z => (U'.1 z).re) z₀ = 0 ∧
      dxy i j (fun z => (U'.1 z).im) z₀ = 0)
    (huc : ∀ w : ℂ, dirPow m (fun z => (U'.1 z).re) w z₀ / (Nat.factorial m : ℝ) = (u_c * w ^ m).re)
    (hvc : ∀ w : ℂ, dirPow m (fun z => (U'.1 z).im) w z₀ / (Nat.factorial m : ℝ) = (v_c * w ^ m).re) :
    ‖(u_c + Complex.I * v_c) / 2‖ ≤ ‖(starRingEnd ℂ u_c + Complex.I * starRingEnd ℂ v_c) / 2‖ := by
  by_contra hlt; push Not at hlt
  let C : ℂ := (u_c + Complex.I * v_c) / 2
  let D : ℂ := (starRingEnd ℂ u_c + Complex.I * starRingEnd ℂ v_c) / 2
  have hgap : 0 < ‖C‖ ^ 2 - ‖D‖ ^ 2 := sub_pos.mpr (by nlinarith only [hlt, norm_nonneg D])
  let u : ℂ → ℝ := fun z => (U'.1 z).re
  let v : ℂ → ℝ := fun z => (U'.1 z).im
  let b : ℂ → ℝ := fun z => a z * B U' z
  have hu := contDiff_re hU'.1; have hv := contDiff_im hU'.1
  have hb_cd : ContDiff ℝ smTop b := hc.2.1.mul (contDiff_B hU')
  obtain ⟨R₀, hR₀, hR₀_sub⟩ := Metric.isOpen_iff.mp hΩ.1 z₀ hz₀
  let R : ℝ := R₀ / 2
  have hR : 0 < R := half_pos hR₀
  have hcl_sub : Metric.closedBall z₀ R ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hR₀)).trans hR₀_sub
  have hvan_u : ∀ k < m, ∀ w : ℂ, dirPow k u w z₀ = 0 := dirPow_van_all fun i j hij => (hvan i j hij).1
  have hvan_v : ∀ k < m, ∀ w : ℂ, dirPow k v w z₀ = 0 := dirPow_van_all fun i j hij => (hvan i j hij).2
  obtain ⟨Ku, hKu, hO_u⟩ := taylor_big_O m hu z₀ hR hvan_u
  obtain ⟨Kv, hKv, hO_v⟩ := taylor_big_O m hv z₀ hR hvan_v
  obtain ⟨Kru, hKru, hru⟩ := taylor_leading_bound m hu z₀ hR hvan_u
  obtain ⟨Krv, hKrv, hrv⟩ := taylor_leading_bound m hv z₀ hR hvan_v
  obtain ⟨hdux_van, hduy_van⟩ := dxy_van_shift hu fun i j hij => (hvan i j hij).1
  obtain ⟨hdvx_van, hdvy_van⟩ := dxy_van_shift hv fun i j hij => (hvan i j hij).2
  obtain ⟨Krux, hKrux, hrux⟩ := taylor_leading_bound (m - 1) (contDiff_dx hu) z₀ hR hdux_van
  obtain ⟨Kruy, hKruy, hruy⟩ := taylor_leading_bound (m - 1) (contDiff_dy hu) z₀ hR hduy_van
  obtain ⟨Krvx, hKrvx, hrvx⟩ := taylor_leading_bound (m - 1) (contDiff_dx hv) z₀ hR hdvx_van
  obtain ⟨Krvy, hKrvy, hrvy⟩ := taylor_leading_bound (m - 1) (contDiff_dy hv) z₀ hR hdvy_van
  obtain ⟨Kux, hKux, hO_ux⟩ := taylor_big_O (m - 1) (contDiff_dx hu) z₀ hR hdux_van
  obtain ⟨Kuy, hKuy, hO_uy⟩ := taylor_big_O (m - 1) (contDiff_dy hu) z₀ hR hduy_van
  obtain ⟨Kvx, hKvx, hO_vx⟩ := taylor_big_O (m - 1) (contDiff_dx hv) z₀ hR hdvx_van
  obtain ⟨Kvy, hKvy, hO_vy⟩ := taylor_big_O (m - 1) (contDiff_dy hv) z₀ hR hdvy_van
  have halg_CD : ∀ w : ℂ,
      (v_c * w ^ m).re * ((m : ℝ) * (u_c * Complex.I * w ^ m).re) -
        (u_c * w ^ m).re * ((m : ℝ) * (v_c * Complex.I * w ^ m).re) =
      (m : ℝ) * (‖D‖ ^ 2 - ‖C‖ ^ 2) * ‖w‖ ^ (2 * m) := fun w => by
    have h1 : (v_c * w ^ m).re * (u_c * Complex.I * w ^ m).re - (u_c * w ^ m).re * (v_c * Complex.I * w ^ m).re =
        (u_c.re * v_c.im - v_c.re * u_c.im) * ((w ^ m).re ^ 2 + (w ^ m).im ^ 2) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
    have h2 : ‖D‖ ^ 2 - ‖C‖ ^ 2 = u_c.re * v_c.im - v_c.re * u_c.im := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      dsimp [C, D]; simp [Complex.div_ofNat_re, Complex.div_ofNat_im]; ring
    have h3 : (w ^ m).re ^ 2 + (w ^ m).im ^ 2 = ‖w‖ ^ (2 * m) := by
      have : ‖w ^ m‖ ^ 2 = ‖w‖ ^ (2 * m) := by rw [norm_pow, ← pow_mul, mul_comm m 2]
      rw [← this, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    calc (v_c * w ^ m).re * ((m : ℝ) * (u_c * Complex.I * w ^ m).re) -
            (u_c * w ^ m).re * ((m : ℝ) * (v_c * Complex.I * w ^ m).re)
        = (m : ℝ) * ((v_c * w ^ m).re * (u_c * Complex.I * w ^ m).re -
            (u_c * w ^ m).re * (v_c * Complex.I * w ^ m).re) := by ring
      _ = (m : ℝ) * (‖D‖ ^ 2 - ‖C‖ ^ 2) * ‖w‖ ^ (2 * m) := by rw [h1, h2, h3]; ring
  obtain ⟨MB0, hMB0⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn (contDiff_B hU').continuous.continuousOn
  let M_B : ℝ := max MB0 0
  have hMB_nn : 0 ≤ M_B := le_max_right _ _
  have hB_bd : ∀ z ∈ Metric.closedBall z₀ R, |B U' z| ≤ M_B := fun z hz =>
    (by simpa [Real.norm_eq_abs] using hMB0 z hz : |B U' z| ≤ MB0).trans (le_max_left _ _)
  have hk0_pos : 0 < k z₀ := (hc.2.2.2.2.2 z₀ (subset_closure hz₀)).1
  have hrad_err : ∃ K_r : ℝ, 0 ≤ K_r ∧ ∀ w : ℂ, ‖w‖ ≤ R →
      |(w.re * dx b (z₀ + w) + w.im * dy b (z₀ + w)) - k (z₀ + w) * ((m : ℝ) * (‖D‖ ^ 2 - ‖C‖ ^ 2) * ‖w‖ ^ (2 * m))| ≤
      K_r * ‖w‖ ^ (2 * m + 1) := by
    obtain ⟨Mk0, hMk0⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn hc.1.continuous.continuousOn
    let M_k : ℝ := max Mk0 0
    have hMk_nn : 0 ≤ M_k := le_max_right _ _
    let K_th : ℝ := (m : ℝ) * (‖u_c‖ + ‖v_c‖) * (Kruy + Krux + Krvy + Krvx) +
      (Kru + Krv) * (Kuy + Kux + Kvy + Kvx)
    refine ⟨M_k * (K_th + (Ku ^ 2 + Kv ^ 2) * R * M_B), by positivity, fun w hw => ?_⟩
    have hmem : z₀ + w ∈ Metric.closedBall z₀ R := by rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have hid := b_radial_deriv_id hΩ hc hH hU' hel hA1_rad hA2_rad (hcl_sub hmem)
    simp only [add_sub_cancel_left] at hid
    change w.re * dx b (z₀ + w) + w.im * dy b (z₀ + w) = _ at hid
    rw [hid]
    have hBint_bd : |∫ t in Set.Ioc (0 : ℝ) 1, t * B U' (z₀ + (t : ℂ) * w)| ≤ M_B := by
      have h1 : |∫ t in Set.Ioc (0 : ℝ) 1, t * B U' (z₀ + (t : ℂ) * w)| ≤
          ∫ t in Set.Ioc (0 : ℝ) 1, |t * B U' (z₀ + (t : ℂ) * w)| := abs_integral_le_integral_abs
      have h2 : ∫ t in Set.Ioc (0 : ℝ) 1, |t * B U' (z₀ + (t : ℂ) * w)| ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, M_B := by
        refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioc fun t ht => ?_
        · exact (continuous_id.mul ((contDiff_B hU').continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).abs.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        · rw [abs_mul, abs_of_pos ht.1]
          have htm : z₀ + (t : ℂ) * w ∈ Metric.closedBall z₀ R := by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
            exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans hw
          calc t * |B U' (z₀ + (t : ℂ) * w)| ≤ 1 * M_B := mul_le_mul ht.2 (hB_bd _ htm) (abs_nonneg _) zero_le_one
            _ = M_B := one_mul _
      simpa [Real.volume_Ioc] using h1.trans h2
    have hP2_bd : ‖U'.1 (z₀ + w)‖ ^ 2 ≤ (Ku ^ 2 + Kv ^ 2) * ‖w‖ ^ (2 * m) := by
      have hns : ‖U'.1 (z₀ + w)‖ ^ 2 = u (z₀ + w) ^ 2 + v (z₀ + w) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [u, v]; ring
      rw [hns]
      have hu2 : u (z₀ + w) ^ 2 ≤ Ku ^ 2 * ‖w‖ ^ (2 * m) := by
        calc _ = |u (z₀ + w)| ^ 2 := (sq_abs _).symm
          _ ≤ (Ku * ‖w‖ ^ m) ^ 2 := by nlinarith only [hO_u w hw, abs_nonneg (u (z₀ + w)), hKu, pow_nonneg (norm_nonneg w) m]
          _ = Ku ^ 2 * ‖w‖ ^ (2 * m) := by rw [mul_pow, ← pow_mul, mul_comm m 2]
      have hv2 : v (z₀ + w) ^ 2 ≤ Kv ^ 2 * ‖w‖ ^ (2 * m) := by
        calc _ = |v (z₀ + w)| ^ 2 := (sq_abs _).symm
          _ ≤ (Kv * ‖w‖ ^ m) ^ 2 := by nlinarith only [hO_v w hw, abs_nonneg (v (z₀ + w)), hKv, pow_nonneg (norm_nonneg w) m]
          _ = Kv ^ 2 * ‖w‖ ^ (2 * m) := by rw [mul_pow, ← pow_mul, mul_comm m 2]
      linarith only [hu2, hv2]
    have hBterm : |k (z₀ + w) * ‖U'.1 (z₀ + w)‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) *
        ∫ t in Set.Ioc (0 : ℝ) 1, t * B U' (z₀ + (t : ℂ) * w)| ≤
        M_k * ((Ku ^ 2 + Kv ^ 2) * R * M_B) * ‖w‖ ^ (2 * m + 1) := by
      have hw2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hkr : |k (z₀ + w)| ≤ M_k := (by simpa [Real.norm_eq_abs] using hMk0 _ hmem : |k (z₀ + w)| ≤ Mk0).trans (le_max_left _ _)
      rw [hw2, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖U'.1 (z₀ + w)‖), abs_of_nonneg (sq_nonneg ‖w‖)]
      have hw_p : ‖w‖ ^ (2 * m) * ‖w‖ ^ 2 ≤ R * ‖w‖ ^ (2 * m + 1) := by
        calc _ = ‖w‖ * ‖w‖ ^ (2 * m + 1) := by ring
          _ ≤ R * ‖w‖ ^ (2 * m + 1) := mul_le_mul_of_nonneg_right hw (pow_nonneg (norm_nonneg w) _)
      calc |k (z₀ + w)| * ‖U'.1 (z₀ + w)‖ ^ 2 * ‖w‖ ^ 2 * |∫ t in Set.Ioc (0 : ℝ) 1, t * B U' (z₀ + (t : ℂ) * w)|
          ≤ M_k * ((Ku ^ 2 + Kv ^ 2) * ‖w‖ ^ (2 * m)) * ‖w‖ ^ 2 * M_B := by
            have h1 := mul_le_mul hkr hP2_bd (sq_nonneg _) hMk_nn
            have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖w‖)
            exact mul_le_mul h2 hBint_bd (abs_nonneg _) (by positivity)
        _ = M_k * (Ku ^ 2 + Kv ^ 2) * M_B * (‖w‖ ^ (2 * m) * ‖w‖ ^ 2) := by ring
        _ ≤ M_k * (Ku ^ 2 + Kv ^ 2) * M_B * (R * ‖w‖ ^ (2 * m + 1)) := mul_le_mul_of_nonneg_left hw_p (by positivity)
        _ = _ := by ring
    let pu : ℝ := (u_c * w ^ m).re; let pv : ℝ := (v_c * w ^ m).re
    let duθ : ℝ := w.re * dy u (z₀ + w) - w.im * dx u (z₀ + w)
    let dvθ : ℝ := w.re * dy v (z₀ + w) - w.im * dx v (z₀ + w)
    let dpuθ : ℝ := (m : ℝ) * (u_c * Complex.I * w ^ m).re
    let dpvθ : ℝ := (m : ℝ) * (v_c * Complex.I * w ^ m).re
    have hpow_m : ‖w‖ * ‖w‖ ^ (m - 1) = ‖w‖ ^ m := by conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hdu_err : |duθ - dpuθ| ≤ (Kruy + Krux) * ‖w‖ ^ (m + 1) := by
      have hang := dirPow_ang_eq hm hu huc w
      dsimp only [dpuθ]; rw [← hang]
      have hx := hrux w hw; have hy := hruy w hw
      have heq : duθ - (w.re * dirPow (m - 1) (dy u) w z₀ - w.im * dirPow (m - 1) (dx u) w z₀) / (Nat.factorial (m - 1) : ℝ) =
          w.re * (dy u (z₀ + w) - dirPow (m - 1) (dy u) w z₀ / (Nat.factorial (m - 1) : ℝ)) -
          w.im * (dx u (z₀ + w) - dirPow (m - 1) (dx u) w z₀ / (Nat.factorial (m - 1) : ℝ)) := by ring
      rw [heq]
      calc _ ≤ |w.re| * |dy u (z₀ + w) - dirPow (m - 1) (dy u) w z₀ / (Nat.factorial (m - 1) : ℝ)| +
               |w.im| * |dx u (z₀ + w) - dirPow (m - 1) (dx u) w z₀ / (Nat.factorial (m - 1) : ℝ)| :=
              (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ ‖w‖ * (Kruy * ‖w‖ ^ (m - 1 + 1)) + ‖w‖ * (Krux * ‖w‖ ^ (m - 1 + 1)) := add_le_add (mul_le_mul (Complex.abs_re_le_norm w) hy (abs_nonneg _) (norm_nonneg w))
                (mul_le_mul (Complex.abs_im_le_norm w) hx (abs_nonneg _) (norm_nonneg w))
        _ = (Kruy + Krux) * ‖w‖ ^ (m + 1) := by rw [show m - 1 + 1 = m by omega]; ring
    have hdv_err : |dvθ - dpvθ| ≤ (Krvy + Krvx) * ‖w‖ ^ (m + 1) := by
      have hang := dirPow_ang_eq hm hv hvc w
      dsimp only [dpvθ]; rw [← hang]
      have hx := hrvx w hw; have hy := hrvy w hw
      have heq : dvθ - (w.re * dirPow (m - 1) (dy v) w z₀ - w.im * dirPow (m - 1) (dx v) w z₀) / (Nat.factorial (m - 1) : ℝ) =
          w.re * (dy v (z₀ + w) - dirPow (m - 1) (dy v) w z₀ / (Nat.factorial (m - 1) : ℝ)) -
          w.im * (dx v (z₀ + w) - dirPow (m - 1) (dx v) w z₀ / (Nat.factorial (m - 1) : ℝ)) := by ring
      rw [heq]
      calc _ ≤ |w.re| * |dy v (z₀ + w) - dirPow (m - 1) (dy v) w z₀ / (Nat.factorial (m - 1) : ℝ)| +
               |w.im| * |dx v (z₀ + w) - dirPow (m - 1) (dx v) w z₀ / (Nat.factorial (m - 1) : ℝ)| :=
              (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ ‖w‖ * (Krvy * ‖w‖ ^ (m - 1 + 1)) + ‖w‖ * (Krvx * ‖w‖ ^ (m - 1 + 1)) := add_le_add (mul_le_mul (Complex.abs_re_le_norm w) hy (abs_nonneg _) (norm_nonneg w))
                (mul_le_mul (Complex.abs_im_le_norm w) hx (abs_nonneg _) (norm_nonneg w))
        _ = (Krvy + Krvx) * ‖w‖ ^ (m + 1) := by rw [show m - 1 + 1 = m by omega]; ring
    have hdu_bd : |duθ| ≤ (Kuy + Kux) * ‖w‖ ^ m := by
      calc |duθ| ≤ |w.re| * |dy u (z₀ + w)| + |w.im| * |dx u (z₀ + w)| := (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ ‖w‖ * (Kuy * ‖w‖ ^ (m - 1)) + ‖w‖ * (Kux * ‖w‖ ^ (m - 1)) := add_le_add (mul_le_mul (Complex.abs_re_le_norm w) (hO_uy w hw) (abs_nonneg _) (norm_nonneg w))
              (mul_le_mul (Complex.abs_im_le_norm w) (hO_ux w hw) (abs_nonneg _) (norm_nonneg w))
        _ = (Kuy + Kux) * (‖w‖ * ‖w‖ ^ (m - 1)) := by ring
        _ = (Kuy + Kux) * ‖w‖ ^ m := by rw [hpow_m]
    have hdv_bd : |dvθ| ≤ (Kvy + Kvx) * ‖w‖ ^ m := by
      calc |dvθ| ≤ |w.re| * |dy v (z₀ + w)| + |w.im| * |dx v (z₀ + w)| := (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ ‖w‖ * (Kvy * ‖w‖ ^ (m - 1)) + ‖w‖ * (Kvx * ‖w‖ ^ (m - 1)) := add_le_add (mul_le_mul (Complex.abs_re_le_norm w) (hO_vy w hw) (abs_nonneg _) (norm_nonneg w))
              (mul_le_mul (Complex.abs_im_le_norm w) (hO_vx w hw) (abs_nonneg _) (norm_nonneg w))
        _ = (Kvy + Kvx) * (‖w‖ * ‖w‖ ^ (m - 1)) := by ring
        _ = (Kvy + Kvx) * ‖w‖ ^ m := by rw [hpow_m]
    have hpu_bd : |pu| ≤ ‖u_c‖ * ‖w‖ ^ m :=
      (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_pow])
    have hpv_bd : |pv| ≤ ‖v_c‖ * ‖w‖ ^ m :=
      (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_pow])
    have hru' : |u (z₀ + w) - pu| ≤ Kru * ‖w‖ ^ (m + 1) := by have := hru w hw; rwa [huc w] at this
    have hrv' : |v (z₀ + w) - pv| ≤ Krv * ‖w‖ ^ (m + 1) := by have := hrv w hw; rwa [hvc w] at this
    have hcross : |(v (z₀ + w) * duθ - u (z₀ + w) * dvθ) - (pv * dpuθ - pu * dpvθ)| ≤ K_th * ‖w‖ ^ (2 * m + 1) := by
      have hid2 : (v (z₀ + w) * duθ - u (z₀ + w) * dvθ) - (pv * dpuθ - pu * dpvθ) =
          (v (z₀ + w) - pv) * duθ + pv * (duθ - dpuθ) - ((u (z₀ + w) - pu) * dvθ + pu * (dvθ - dpvθ)) := by ring
      rw [hid2]
      have ht := (abs_sub ((v (z₀ + w) - pv) * duθ + pv * (duθ - dpuθ))
          ((u (z₀ + w) - pu) * dvθ + pu * (dvθ - dpvθ))).trans
        (add_le_add (abs_add_le ((v (z₀ + w) - pv) * duθ) (pv * (duθ - dpuθ)))
          (abs_add_le ((u (z₀ + w) - pu) * dvθ) (pu * (dvθ - dpvθ))))
      simp only [abs_mul] at ht
      have h1 := mul_le_mul hrv' hdu_bd (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul hpv_bd hdu_err (abs_nonneg _) (by positivity)
      have h3 := mul_le_mul hru' hdv_bd (abs_nonneg _) (by positivity)
      have h4 := mul_le_mul hpu_bd hdv_err (abs_nonneg _) (by positivity)
      have hp1 : ‖w‖ ^ (m + 1) * ‖w‖ ^ m = ‖w‖ ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega
      have hp2 : ‖w‖ ^ m * ‖w‖ ^ (m + 1) = ‖w‖ ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega
      have h1' : |v (z₀ + w) - pv| * |duθ| ≤ Krv * (Kuy + Kux) * ‖w‖ ^ (2 * m + 1) :=
        h1.trans_eq (by rw [← hp1]; ring)
      have h2' : |pv| * |duθ - dpuθ| ≤ ‖v_c‖ * (Kruy + Krux) * ‖w‖ ^ (2 * m + 1) :=
        h2.trans_eq (by rw [← hp2]; ring)
      have h3' : |u (z₀ + w) - pu| * |dvθ| ≤ Kru * (Kvy + Kvx) * ‖w‖ ^ (2 * m + 1) :=
        h3.trans_eq (by rw [← hp1]; ring)
      have h4' : |pu| * |dvθ - dpvθ| ≤ ‖u_c‖ * (Krvy + Krvx) * ‖w‖ ^ (2 * m + 1) :=
        h4.trans_eq (by rw [← hp2]; ring)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hsum_le : Krv * (Kuy + Kux) + ‖v_c‖ * (Kruy + Krux) +
          (Kru * (Kvy + Kvx) + ‖u_c‖ * (Krvy + Krvx)) ≤ K_th := by
        have hK1 : Krv * (Kuy + Kux) + Kru * (Kvy + Kvx) ≤ (Kru + Krv) * (Kuy + Kux + Kvy + Kvx) := by
          have : 0 ≤ Krv * (Kvy + Kvx) + Kru * (Kuy + Kux) := by positivity
          linarith only [this]
        have hK2 : ‖v_c‖ * (Kruy + Krux) + ‖u_c‖ * (Krvy + Krvx) ≤
            (‖u_c‖ + ‖v_c‖) * (Kruy + Krux + Krvy + Krvx) := by
          have : 0 ≤ ‖v_c‖ * (Krvy + Krvx) + ‖u_c‖ * (Kruy + Krux) := by positivity
          linarith only [this]
        have hK3 : (‖u_c‖ + ‖v_c‖) * (Kruy + Krux + Krvy + Krvx) ≤
            (m : ℝ) * (‖u_c‖ + ‖v_c‖) * (Kruy + Krux + Krvy + Krvx) := by
          have hnn : 0 ≤ (‖u_c‖ + ‖v_c‖) * (Kruy + Krux + Krvy + Krvx) := by positivity
          have := mul_le_mul_of_nonneg_right hm1 hnn
          linarith only [this]
        dsimp [K_th]; linarith only [hK1, hK2, hK3]
      calc _ ≤ (Krv * (Kuy + Kux) + ‖v_c‖ * (Kruy + Krux) +
              (Kru * (Kvy + Kvx) + ‖u_c‖ * (Krvy + Krvx))) * ‖w‖ ^ (2 * m + 1) := by
            linarith only [ht, h1', h2', h3', h4']
        _ ≤ K_th * ‖w‖ ^ (2 * m + 1) :=
            mul_le_mul_of_nonneg_right hsum_le (pow_nonneg (norm_nonneg w) _)
    have hkr : |k (z₀ + w)| ≤ M_k := (by simpa [Real.norm_eq_abs] using hMk0 _ hmem : |k (z₀ + w)| ≤ Mk0).trans (le_max_left _ _)
    rw [← halg_CD w]
    calc |k (z₀ + w) * (v (z₀ + w) * duθ - u (z₀ + w) * dvθ) +
            k (z₀ + w) * ‖U'.1 (z₀ + w)‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) *
              (∫ t in Set.Ioc (0 : ℝ) 1, t * B U' (z₀ + (t : ℂ) * w)) -
            k (z₀ + w) * (pv * dpuθ - pu * dpvθ)|
        ≤ |k (z₀ + w)| * |(v (z₀ + w) * duθ - u (z₀ + w) * dvθ) - (pv * dpuθ - pu * dpvθ)| +
          |k (z₀ + w) * ‖U'.1 (z₀ + w)‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) *
            (∫ t in Set.Ioc (0 : ℝ) 1, t * B U' (z₀ + (t : ℂ) * w))| := by
          have := abs_add_le (k (z₀ + w) * ((v (z₀ + w) * duθ - u (z₀ + w) * dvθ) - (pv * dpuθ - pu * dpvθ)))
            (k (z₀ + w) * ‖U'.1 (z₀ + w)‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) *
              (∫ t in Set.Ioc (0 : ℝ) 1, t * B U' (z₀ + (t : ℂ) * w)))
          rw [abs_mul (k (z₀ + w))] at this
          convert this using 2; ring
      _ ≤ M_k * (K_th * ‖w‖ ^ (2 * m + 1)) + M_k * ((Ku ^ 2 + Kv ^ 2) * R * M_B) * ‖w‖ ^ (2 * m + 1) := add_le_add (mul_le_mul hkr hcross (abs_nonneg _) hMk_nn) hBterm
      _ = _ := by ring
  obtain ⟨K_r, hKr_nn, hKr⟩ := hrad_err
  obtain ⟨r₁, hr₁_pos, hr₁_k⟩ := Metric.continuousAt_iff.mp (hc.1.continuous.continuousAt (x := z₀)) (k z₀ / 2) (half_pos hk0_pos)
  let r : ℝ := min (min R (r₁ / 2)) ((k z₀ / 2 * (m : ℝ) * (‖C‖ ^ 2 - ‖D‖ ^ 2)) / (2 * (K_r + 1)))
  have hr_pos : 0 < r := lt_min (lt_min hR (half_pos hr₁_pos)) (by positivity)
  have hr_le_R : r ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have hr_lt_r1 : r < r₁ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hr₁_pos)
  have hKr_r : K_r * r < (k z₀ / 2) * (m : ℝ) * (‖C‖ ^ 2 - ‖D‖ ^ 2) := by
    have hle : r ≤ (k z₀ / 2 * (m : ℝ) * (‖C‖ ^ 2 - ‖D‖ ^ 2)) / (2 * (K_r + 1)) := min_le_right _ _
    have h1 : K_r * r < (K_r + 1) * r := mul_lt_mul_of_pos_right (by linarith only []) hr_pos
    have h2 : (K_r + 1) * r ≤ (k z₀ / 2 * (m : ℝ) * (‖C‖ ^ 2 - ‖D‖ ^ 2)) / 2 := by
      calc _ ≤ (K_r + 1) * ((k z₀ / 2 * (m : ℝ) * (‖C‖ ^ 2 - ‖D‖ ^ 2)) / (2 * (K_r + 1))) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = _ := by field_simp [(by positivity : K_r + 1 ≠ 0)]
    linarith only [h1, h2, mul_pos (mul_pos (half_pos hk0_pos) (by positivity : (0 : ℝ) < m)) hgap]
  let w₀ : ℂ := (r : ℂ)
  have hw₀_n : ‖w₀‖ = r := by simp [w₀, Real.norm_of_nonneg hr_pos.le]
  have hder_neg : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      deriv (fun s : ℝ => b (z₀ + (s : ℂ) * w₀)) t < 0 := fun t ht => by
    let w : ℂ := (t : ℂ) * w₀
    have hwn : ‖w‖ = t * r := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, hw₀_n]
    have hwn_pos : 0 < ‖w‖ := by rw [hwn]; exact mul_pos ht.1 hr_pos
    have hwn_le_r : ‖w‖ ≤ r := by rw [hwn]; exact mul_le_of_le_one_left hr_pos.le ht.2
    have hdir := dir_deriv_line hb_cd z₀ w₀ t
    rw [hdir.deriv]
    have hmul_t : t * (w₀.re * dx b (z₀ + w) + w₀.im * dy b (z₀ + w)) =
        w.re * dx b (z₀ + w) + w.im * dy b (z₀ + w) := by
      dsimp [w]; simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hkr_err := (abs_le.mp (hKr w (hwn_le_r.trans hr_le_R))).2
    have hk_lo : k z₀ / 2 ≤ k (z₀ + w) := by
      have hd : |k (z₀ + w) - k z₀| < k z₀ / 2 := by
        simpa [Real.dist_eq] using hr₁_k (by rw [dist_eq_norm, add_sub_cancel_left]; exact lt_of_le_of_lt hwn_le_r hr_lt_r1)
      linarith only [(abs_lt.mp hd).1]
    have hneg_w : w.re * dx b (z₀ + w) + w.im * dy b (z₀ + w) < 0 := by
      have hmain : k (z₀ + w) * ((m : ℝ) * (‖D‖ ^ 2 - ‖C‖ ^ 2) * ‖w‖ ^ (2 * m)) ≤
          -(k z₀ / 2 * (m : ℝ) * (‖C‖ ^ 2 - ‖D‖ ^ 2)) * ‖w‖ ^ (2 * m) := by
        have hpos_f : 0 ≤ (m : ℝ) * (‖C‖ ^ 2 - ‖D‖ ^ 2) * ‖w‖ ^ (2 * m) := by positivity
        nlinarith only [hk_lo, hpos_f]
      have hrem_lt : K_r * ‖w‖ ^ (2 * m + 1) < (k z₀ / 2 * (m : ℝ) * (‖C‖ ^ 2 - ‖D‖ ^ 2)) * ‖w‖ ^ (2 * m) := by
        rw [pow_succ']
        calc K_r * (‖w‖ * ‖w‖ ^ (2 * m)) = (K_r * ‖w‖) * ‖w‖ ^ (2 * m) := by ring
          _ ≤ (K_r * r) * ‖w‖ ^ (2 * m) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwn_le_r hKr_nn) (by positivity)
          _ < _ := mul_lt_mul_of_pos_right hKr_r (pow_pos hwn_pos _)
      linarith only [hkr_err, hmain, hrem_lt]
    rw [← hmul_t] at hneg_w
    exact (mul_neg_iff.mp hneg_w).resolve_right (fun h => by linarith only [h.1, ht.1]) |>.2
  have hmem_end : z₀ + w₀ ∈ Ω := hcl_sub (by rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hw₀_n])
  have hftc : b (z₀ + w₀) - b z₀ = ∫ t in (0 : ℝ)..1, deriv (fun s : ℝ => b (z₀ + (s : ℂ) * w₀)) t := by
    let df : ℝ → ℝ := fun t => w₀.re * dx b (z₀ + (t : ℂ) * w₀) + w₀.im * dy b (z₀ + (t : ℂ) * w₀)
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => b (z₀ + (s : ℂ) * w₀)) (df t) t :=
      fun t _ => dir_deriv_line hb_cd z₀ w₀ t
    have hdeq : ∀ t : ℝ, deriv (fun s : ℝ => b (z₀ + (s : ℂ) * w₀)) t = df t :=
      fun t => (dir_deriv_line hb_cd z₀ w₀ t).deriv
    simp_rw [hdeq]
    have hline_c : Continuous (fun t : ℝ => z₀ + (t : ℂ) * w₀) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hc_d : Continuous df :=
      (continuous_const.mul ((contDiff_dx hb_cd).continuous.comp hline_c)).add
        (continuous_const.mul ((contDiff_dy hb_cd).continuous.comp hline_c))
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_d.intervalIntegrable 0 1)
    simpa using this.symm
  have hint_neg : ∫ t in (0 : ℝ)..1, deriv (fun s : ℝ => b (z₀ + (s : ℂ) * w₀)) t < 0 := by
    have hline_c : Continuous (fun t : ℝ => z₀ + (t : ℂ) * w₀) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hcont_d : Continuous (fun t : ℝ => deriv (fun s : ℝ => b (z₀ + (s : ℂ) * w₀)) t) := by
      have : (fun t : ℝ => deriv (fun s : ℝ => b (z₀ + (s : ℂ) * w₀)) t) =
          fun (t : ℝ) => w₀.re * dx b (z₀ + (t : ℂ) * w₀) + w₀.im * dy b (z₀ + (t : ℂ) * w₀) :=
        funext fun t => (dir_deriv_line hb_cd z₀ w₀ t).deriv
      rw [this]
      exact (continuous_const.mul ((contDiff_dx hb_cd).continuous.comp hline_c)).add
        (continuous_const.mul ((contDiff_dy hb_cd).continuous.comp hline_c))
    have hneg_half : deriv (fun s : ℝ => b (z₀ + (s : ℂ) * w₀)) (1 / 2) < 0 :=
      hder_neg (1 / 2) ⟨by norm_num, by norm_num⟩
    have hlt_int := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (a := (0 : ℝ)) (b := 1) zero_lt_one hcont_d.continuousOn continuousOn_const
      (fun t ht => by
        by_cases ht0 : t = 0
        · subst ht0
          have hseq := (isClosed_le hcont_d continuous_const).closure_subset_iff.mpr
            (fun s (hs : s ∈ Set.Ioc (0 : ℝ) 1) => (hder_neg s hs).le)
          exact hseq (by rw [closure_Ioc zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
        · exact (hder_neg t ⟨lt_of_le_of_ne ht.1.le (Ne.symm ht0), ht.2⟩).le)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hneg_half⟩
    simpa using hlt_int
  have hbz_nn : 0 ≤ b (z₀ + w₀) := hb_nn _ hmem_end
  linarith only [hftc, hint_neg, hb₀, hbz_nn]

/-! ### Part 4: Ruling out `‖C‖ = ‖D‖` via elementary angular monotonicity + `cone_lower_bound_origin` + `trig_cross_sign_change` -/

end StrictPos
end GeoFreeBdy
