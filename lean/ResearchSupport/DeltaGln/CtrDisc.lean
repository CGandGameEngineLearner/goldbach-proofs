import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LogDeriv

/-!
Adapted from constantterm/gln, 9924a353b78b2920c20fdf585ae0e302d6206451,
ForMathlib/Calculus/HolomorphicLog.lean and ForMathlib/Analysis/ZerosInDisc/Factor.lean,
Apache 2.0. New namespace, direct differentiability assumption, explicit strip estimate.
-/
set_option autoImplicit false
set_option linter.style.longLine false
namespace GoldbachGL
open Complex Metric Set Filter Topology
namespace Perron

theorem exists_log_on_ball {Ξ : ℂ → ℂ} {c w : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ Ξ (ball c r)) (h0 : ∀ z ∈ ball c r, Ξ z ≠ 0) (hw : Complex.exp w = Ξ c) :
    ∃ F, DifferentiableOn ℂ F (ball c r) ∧ F c = w ∧ ∀ z ∈ ball c r, Complex.exp (F z) = Ξ z := by
  obtain ⟨F, hc, hF⟩ := (((hd.deriv isOpen_ball).div hd h0).isExactOn_ball).with_val_at c w
  refine ⟨F, fun z hz => (hF z hz).differentiableAt.differentiableWithinAt, hc, fun z hz => ?_⟩
  have der : ∀ z ∈ ball c r, HasDerivAt (fun z => Complex.exp (F z) / Ξ z) 0 z := fun z hz => by
    have := h0 z hz
    refine ((hF z hz).cexp.fun_div (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt this).congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp
    ring
  have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
    (fun z hz => (der z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (der z hz).deriv) hz (mem_ball_self hr)
  rw [hc, hw, div_self (h0 c (mem_ball_self hr)), div_eq_one_iff_eq (h0 z hz)] at this
  exact this

theorem norm_logDeriv_le_of_ne_zero {g : ℂ → ℂ} {c s : ℂ} {r r₁ K : ℝ} (hr₁ : 0 ≤ r₁)
    (hr : r₁ < r) (hK : 0 < K) (hg : DifferentiableOn ℂ g (ball c r))
    (h0 : ∀ z ∈ ball c r, g z ≠ 0) (hb : ∀ z ∈ ball c r, ‖g z‖ ≤ Real.exp K * ‖g c‖)
    (hs : s ∈ closedBall c r₁) : ‖logDeriv g s‖ ≤ 8 * K * r / (r - r₁) ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hc0 := h0 c (mem_ball_self hr0)
  obtain ⟨h, hd, hc, he⟩ := exists_log_on_ball (Ξ := fun z => g z / g c) (w := 0) hr0
    (hg.div_const _) (fun z hz => div_ne_zero (h0 z hz) hc0) (by simp [hc0])
  have hexp : ∀ z ∈ ball c r, g z = g c * exp (h z) := fun z hz => by rw [he z hz, mul_div_cancel₀ _ hc0]
  have hh : ∀ z ∈ ball c r, HasDerivAt h (logDeriv g z) z := fun z hz => by
    have h1 := (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h2 := (h1.cexp.const_mul (g c)).congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds hz) hexp)
    rwa [logDeriv_apply, h2.deriv, ← mul_assoc, ← hexp z hz, mul_div_cancel_left₀ _ (h0 z hz)]
  have hgc : 0 < ‖g c‖ := norm_pos_iff.2 (h0 c (mem_ball_self hr0))
  have hre : ∀ z ∈ ball c r, (h z).re ≤ K := by
    intro z hz
    have := hb z hz
    rw [hexp z hz, norm_mul, norm_exp, mul_comm] at this
    exact Real.exp_le_exp.1 (le_of_mul_le_mul_right this hgc)
  have hsh : ∀ w ∈ ball (0 : ℂ) r, c + w ∈ ball c r := by
    intro w hw
    simpa [dist_eq_norm] using hw
  have hBC : ∀ z ∈ ball c r, ‖h z‖ ≤ 2 * K * ‖z - c‖ / (r - ‖z - c‖) := by
    intro z hz
    have := borelCaratheodory_zero (f := fun w => h (c + w)) (z := z - c) hK
      (fun w hw => ((hh _ (hsh w hw)).differentiableAt.comp w (by fun_prop)).differentiableWithinAt)
      (fun w hw => hre _ (hsh w hw)) hr0 (by simpa [dist_eq_norm] using hz) (by simpa using hc)
    simpa using this
  set δ := (r - r₁) / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  have hsc : ‖s - c‖ ≤ r₁ := by simpa [dist_eq_norm] using hs
  have hsub : ∀ z ∈ closedBall s δ, ‖z - c‖ ≤ r - δ := by
    intro z hz
    have h1 : ‖z - s‖ ≤ δ := by simpa [dist_eq_norm] using hz
    have := norm_sub_le_norm_sub_add_norm_sub z s c
    linarith
  have hsub' : closedBall s δ ⊆ ball c r := fun z hz => by
    have := hsub z hz
    rw [mem_ball, dist_eq_norm]; linarith
  have hd : DiffContOnCl ℂ h (ball s δ) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball s hδ0.ne']
    exact fun z hz => (hh z (hsub' hz)).differentiableAt.differentiableWithinAt
  have := norm_deriv_le_of_forall_mem_sphere_norm_le (C := 2 * K * r / δ) hδ0 hd (by
    intro z hz
    have hz' := sphere_subset_closedBall hz
    have h1 := hsub z hz'
    refine (hBC z (hsub' hz')).trans ?_
    gcongr <;> linarith)
  rw [(hh s (hsub' (mem_closedBall_self hδ0.le))).deriv] at this
  refine this.trans (le_of_eq ?_)
  have : r - r₁ ≠ 0 := by linarith
  rw [hδ]; field_simp; ring

end Perron

/-- Logarithmic derivative estimate, with a uniform constant and no global choice of a logarithm. -/
theorem logDeriv_disc {F : ℂ → ℂ} {B : ℝ} {s : ℂ} (hB : 0 < B)
    (hσ : 11 / 20 ≤ s.re) (hσ' : s.re ≤ 2)
    (hF : DifferentiableOn ℂ F (ball ((2:ℂ) + s.im * I) (3 / 2)))
    (h0 : ∀ z ∈ ball ((2:ℂ) + s.im * I) (3 / 2), F z ≠ 0)
    (hb : ∀ z ∈ ball ((2:ℂ) + s.im * I) (3 / 2), ‖F z‖ ≤ Real.exp B * ‖F (2 + s.im * I)‖) :
    ‖logDeriv F s‖ ≤ 4800 * B := by
  have hs : s ∈ closedBall ((2:ℂ) + s.im * I) (29 / 20) := by
    have he : s - (2 + s.im * I) = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [mem_closedBall, dist_eq_norm, he, norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  refine (Perron.norm_logDeriv_le_of_ne_zero (by norm_num : (0 : ℝ) ≤ 29 / 20)
    (by norm_num : (29 : ℝ)/20 < 3/2) hB hF h0 hb hs).trans ?_
  exact le_of_eq (by ring)

end GoldbachGL
