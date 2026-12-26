import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Alphabet
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Radii2

/- Finite-alphabet realization using openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
Adapted to the verified BSD exports under Apache-2.0. -/

noncomputable section FromTrapezoidRays

noncomputable section
namespace Conjectures.Bsd.BookModel.Print

open Filter Stamp Moment
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology

private lemma bare_gaussian_limits {X Y : Plate} {B : Desk X Y} [B.Laws]
    {x : X} {y : Y} (hx : B.Good x) (hy : B.rev.Good y) {c : ℝ}
    (hQ : ∀ {J : ℝ}, 0 < J →
      B.Q x y J = ENNReal.ofReal (Real.exp (c / (2 * J^2)))) :
    B.v x + B.rev.v y = 0 ∧ Tendsto (B.err x y) atTop (𝓝 (c / 2)) := by
  have hq {J : ℝ} (hJ : 0 < J) : B.q x y J = c / 2 / J := by
    rw [Desk.q, Desk.R, hQ hJ, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Real.log_exp, ← div_div, sq, ← div_div, mul_div_cancel₀ _ hJ.ne']
  have hq0 : Tendsto (B.q x y) atTop (𝓝 0) := by
    refine (tendsto_const_nhds.div_atTop (a := c / 2) tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with J hJ
    exact (hq hJ).symm
  have hv := tendsto_nhds_unique (hx.q_lim hy) hq0
  refine ⟨hv, ?_⟩
  have lo : Tendsto (fun J => J * (B.q x y J - (B.v x + B.rev.v y)))
      atTop (𝓝 (c / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with J hJ
    rw [hq hJ, hv, sub_zero, mul_div_cancel₀ _ hJ.ne']
  have hi := lo.add ((hx.T_lim hy).mul hq0)
  rw [mul_zero, add_zero] at hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    ((eventually_gt_atTop 0).mono fun _ hJ => hx.qerr_le hy hJ)
    ((eventually_gt_atTop 0).mono fun _ hJ => hx.err_le hy hJ)

theorem Printer.rays_of_bare_Q
    {I : Type 1} [Nonempty I] {S : Setup ℚ I} {D : Decor Empty}
    (F : Printer S D) [F.Ink] [F.Core] (A : Rows I) (R : ℝ → F.X A)
    {rate : ℝ} (h0 : R 0 = (F.X A).o) (hrate : 0 ≤ rate)
    (hQ : ∀ {t u J : ℝ}, 0 ≤ t → 0 ≤ u → 0 < J →
      (F.bare A).Q (R t) (R u) J =
        ENNReal.ofReal (Real.exp (((t-u)^2 * rate) / (2 * J^2)))) :
    (∀ {t : ℝ}, 0 ≤ t → F.Lit (R t)) ∧
    (∀ {t : ℝ}, 0 ≤ t → len (F.point (R t)) = 0) ∧
    (∀ {t u : ℝ}, 0 ≤ t → 0 ≤ u →
      dist (F.point (R t)) (F.point (R u)) = |u-t| * Real.sqrt rate) := by
  have aligned {t : ℝ} (ht : 0 ≤ t) : (F.bare A).Align (R t) (R t) := by
    refine ⟨?_, ?_, ?_⟩
    · intro J hJ
      rw [← h0, hQ ht le_rfl hJ]
      exact ENNReal.ofReal_ne_top
    · intro J hJ
      rw [Desk.rev_Q, ← h0, hQ le_rfl ht hJ]
      exact ENNReal.ofReal_ne_top
    · intro J hJ
      rw [hQ ht ht hJ]
      simp
  have limits {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :=
    bare_gaussian_limits (aligned ht).good (aligned hu).rev.good
      (c := (t-u)^2 * rate) (fun {_} hJ => hQ ht hu hJ)
  refine ⟨fun {_} ht => (aligned ht).rev.gen, ?_, ?_⟩
  · intro t ht
    rw [F.len_point (aligned ht).rev.gen]
    have hv := (limits (le_refl 0) ht).1
    rwa [h0, Desk.v_o, zero_add] at hv
  · intro t u ht hu
    have he := (F.bare_match A).exact (aligned ht).rev (aligned hu).rev
    rw [Desk.rev_err] at he
    rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)),
      abs_sub_comm u t, mul_pow, sq_abs, Real.sq_sqrt hrate]
    exact (div_left_inj' (two_ne_zero' ℝ)).mp
      (tendsto_nhds_unique he (limits ht hu).2)

end Conjectures.Bsd.BookModel.Print

end
end FromTrapezoidRays
