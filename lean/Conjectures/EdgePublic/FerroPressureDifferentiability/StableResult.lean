import Conjectures.EdgePublic.FerroPressureDifferentiability.StableBound
import Conjectures.EdgePublic.FerroPressureDifferentiability.ScalarDisc

noncomputable section
namespace FTOD.Press
open Finset Disc
open scoped Classical

variable {l : ℕ} {J : Type} [Fintype J] {β t α m : ℝ}

theorem reading_ne (e : Pairs l J) (hb : 0 < β) (ht : 0 < t) (ha : 0 < α)
    (ha' : α ≤ 1/1000) (hm : |m| ≤ 1/2) (ι : J → Option Bool) (z : ℂ)
    (hz : ‖z‖ ≤ 1/1000) : reading e β t α m ι z ≠ 0 :=
  read_ne e hb ht ha ha' hm ι z hz

theorem diag_moment (e : Pairs l J) (hb : 0 < β) (ht : 0 < t) :
    ∃ m : ℝ, |m| ≤ 1/2 ∧ ∀ c : J → ℝ, (∀ j, |c j| ≤ 1) →
      ∀ d : ℝ, 0 ≤ d → d ≤ t/2 →
      (∑ u, diagLaw l β t u * Real.exp (d*∑ j, c j * edgeSum e m u j)) ≤
        Real.exp (16*d^2*Fintype.card J/t) := by
  let m := Axis.mean l β t (spinZ (0 : X l))
  have hm : |m| ≤ 1/2 := magnet l hb t
  refine ⟨m,hm,?_⟩
  intro c hc d hd _
  let F := generating e β t m c
  have he : (∑ u, diagLaw l β t u * Real.exp (d*∑ j, c j * edgeSum e m u j)) ≤
      ‖F d‖ := by
    dsimp only [F]
    rw [generating_real, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  apply he.trans
  by_cases h : d ≤ t/2/2
  · have hs : ∀ z ∈ Metric.sphere (0:ℂ) (t/2), ‖F z‖^2 ≤
        Real.exp (2*t*Fintype.card J) := by
      intro z hz
      rw [Metric.mem_sphere, dist_zero_right] at hz
      apply (pow_le_pow_left₀ (norm_nonneg _) (generating_bound e hb t hm c hc z) 2).trans
      rw [hz, sq, ← Real.exp_add, Real.exp_le_exp]
      exact le_of_eq (by ring)
    have h0 : ‖F 0‖^2 ≤ Real.exp 0 := by
      rw [show F 0 = 1 from generating_zero e hb t m c, norm_one,one_pow,Real.exp_zero]
    have hp := signed_one F (by positivity : 0 < t/2) hd h
      (fun z _ => generating_analytic e β t m c z)
      (fun z hz => generating_ne e hb ht hm c hc z
        (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)) h0 hs
    rw [norm_mul] at hp
    have hl : 1 ≤ ‖F (-(d:ℂ))‖ := by
      simpa only [Complex.ofReal_neg] using generating_lb e hb t c (-d)
    refine (le_mul_of_one_le_right (norm_nonneg _) hl).trans (hp.trans ?_)
    rw [Real.exp_le_exp]
    exact le_of_eq (by field_simp; ring)
  · apply (generating_bound e hb t hm c hc d).trans
    rw [Real.exp_le_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd,le_div_iff₀ ht]
    have hh : d * (2 * t) ≤ 16 * d^2 := by
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) hd]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))

end FTOD.Press
