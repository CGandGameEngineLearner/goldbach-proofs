import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U09MxPathA
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U03AnalyticB2
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.PVX Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Disc/Eval.lean -/
/-!
# Elementary polynomial bound
-/

section

namespace Conjectures.Bsd.ShaAvCoarseShiftLaw.W

open MvPolynomial

variable (w : World) {σ : Type*}

lemma v_eval_le_of_support (P : MvPolynomial σ ℂ) {B C D : ℝ}
    (hD : 0 ≤ D) (hd : ∀ d ∈ P.support, B ^ d.degree ≤ D)
    (hc : ∀ d, w.v (P.coeff d) ≤ C) {x : σ → ℂ} (hx : ∀ i, w.v (x i) ≤ B) :
    w.v (eval x P) ≤ w.loss P.support.card * C * D := by
  have hC := (w.v.nonneg _).trans (hc 0)
  rw [mul_assoc, eval_eq]
  refine W.v_sum w _ _ (mul_nonneg hC hD) fun d hd' => ?_
  rw [map_mul]
  refine mul_le_mul (hc d) (le_trans ?_ (hd d hd')) (w.v.nonneg _) hC
  rw [map_prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => w.v.nonneg _)
  intro i _
  rw [map_pow]
  exact pow_le_pow_left₀ (w.v.nonneg _) (hx i) _

lemma v_eval_le (P : MvPolynomial σ ℂ) {B C : ℝ}
    (hB : 1 ≤ B)
    (hc : ∀ d, w.v (P.coeff d) ≤ C) {x : σ → ℂ} (hx : ∀ i, w.v (x i) ≤ B) :
    w.v (eval x P) ≤ w.loss P.support.card * C * B ^ P.totalDegree :=
  W.v_eval_le_of_support w P (pow_nonneg (by positivity) _)
    (fun _ hd => pow_le_pow_right₀ hB (le_totalDegree hd)) hc hx

lemma v_eval_le_of_isHomogeneous {P : MvPolynomial σ ℂ} {n : ℕ}
    (hP : P.IsHomogeneous n) {B C : ℝ} (hB : 0 ≤ B)
    (hc : ∀ d, w.v (P.coeff d) ≤ C) {x : σ → ℂ} (hx : ∀ i, w.v (x i) ≤ B) :
    w.v (eval x P) ≤ w.loss P.support.card * C * B ^ n := by
  refine W.v_eval_le_of_support w P (pow_nonneg hB _) ?_ hc hx
  intro d hd
  rw [Finsupp.degree_apply, ← hP.degree_eq_sum_deg_support hd]

end Conjectures.Bsd.ShaAvCoarseShiftLaw.W
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Disc/Reversion.lean -/
/-!
# Effective reversion of multivariate series

Suppose the linear part is the identity. Bounds on the inverse are
propagated through the coefficient-stabilizing iteration defining the
formal inverse. In the nonarchimedean, unit-radius case there is no loss
of radius.
-/

section

namespace Conjectures.Bsd.ShaAvCoarseShiftLaw.W

open MvPowerSeries Filter

variable {ι : Type*} [Finite ι] (w : World)
  {f : ι → MvPowerSeries ι ℂ}

lemma gauss_revert (hf : Unipotent f) {r B s : ℝ}
    (hr : 0 < r) (hrB : r ≤ B)
    (hg : ∀ i, w.Gauss (fun _ => r) (f i) B)
    (hs : 0 < s) (hsmall : s ≤ r ^ 2 / (w.loss 8 * B)) (i : ι) :
    w.Gauss (fun _ => s) (revert f i) (w.loss 2 * s) := by
  have hs' : 0 < w.loss 2 * s := mul_pos (W.loss_pos w (by norm_num)) hs
  have hcut (j : ι) (d : ι →₀ ℕ) (hd : d.degree < 2) :
      coeff d (f j - X j) = 0 := by
    rw [map_sub]
    rcases (show d.degree = 0 ∨ d.degree = 1 by omega) with h|h
    · rw [(Finsupp.degree_eq_zero_iff d).mp h, coeff_zero_eq_constantCoeff, hf.cc]
      simp
    · obtain ⟨k, rfl⟩ : d ∈ Set.range (fun a => Finsupp.single a 1) := by
        rw [Finsupp.range_single_one]
        exact h
      rw [hf.lin, sub_self]
  have hg' (j) : w.Gauss (fun _ => w.loss 2 * s) (f j - X j) s := by
    have ha : 0 < w.loss 2 * s / r := div_pos hs' hr
    have ha' : w.loss 2 * s / r ≤ 1 := by
      have hB : 0 < B := hr.trans_le hrB
      have hl2 : 0 < w.loss 2 := W.loss_pos w (by norm_num)
      have hl8 : w.loss 2 ≤ w.loss 8 := by cases w <;> simp [World.loss] <;> norm_num
      have h2B : w.loss 2 * s ≤ r := by
        calc w.loss 2 * s ≤ w.loss 2 * (r ^ 2 / (w.loss 8 * B)) := mul_le_mul_of_nonneg_left hsmall hl2.le
          _ ≤ w.loss 8 * (r ^ 2 / (w.loss 8 * B)) := mul_le_mul_of_nonneg_right hl8 (div_nonneg (sq_nonneg r) (mul_pos (W.loss_pos w (by norm_num)) hB).le)
          _ = r * (r / B) := by field_simp [(W.loss_pos w (by norm_num : (0 : ℝ) < 8)).ne', hB.ne']
          _ ≤ r * 1 := mul_le_mul_of_nonneg_left ((div_le_one hB).mpr hrB) hr.le
          _ = r := mul_one r
      exact (div_le_one hr).mpr h2B
    have h := ((hg j).sub (w.gauss_X _ j)).shrink_pow 2 (hcut j) ha ha'
    simp only [div_mul_cancel₀ _ hr.ne'] at h
    refine h.mono ?_
    have hB : 0 < B := hr.trans_le hrB
    have hl2 : 0 < w.loss 2 := W.loss_pos w (by norm_num)
    have hl8 : w.loss 2 ^ 3 ≤ w.loss 8 := by cases w <;> simp [World.loss] <;> norm_num
    have hmul : (w.loss 2 * s / r) ^ 2 * (w.loss 2 * B) ≤ s := by
      have h1 : w.loss 2 ^ 3 * s ≤ w.loss 8 * s := mul_le_mul_of_nonneg_right hl8 hs.le
      have h2 : w.loss 8 * s ≤ r ^ 2 / B := by
        have := mul_le_mul_of_nonneg_left hsmall (W.loss_pos w (by norm_num : (0 : ℝ) < 8)).le
        calc w.loss 8 * s ≤ w.loss 8 * (r ^ 2 / (w.loss 8 * B)) := this
          _ = r ^ 2 / B := by field_simp [(W.loss_pos w (by norm_num : (0 : ℝ) < 8)).ne']
      calc (w.loss 2 * s / r) ^ 2 * (w.loss 2 * B)
          = s * ((w.loss 2 ^ 3 * s) * B / r ^ 2) := by ring
        _ ≤ s * ((r ^ 2 / B) * B / r ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ hs.le
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right (h1.trans h2) hB.le
        _ = s := by field_simp [hB.ne', hr.ne']
    simpa [max_eq_left hrB] using hmul
  have hit (n : ℕ) : ∀ j, w.Gauss (fun _ => s) (revertIter f n j) (w.loss 2 * s) := by
    induction n with
    | zero =>
      intro j
      rw [revertIter]
      exact (w.gauss_zero _).mono hs'.le
    | succ n ih =>
      intro j
      rw [revertIter]
      have h := (hg' j).subst ih (fun _ => hs') (hf.cc_revertIter n)
      simpa only [max_self] using (w.gauss_X (fun _ => s) j).sub h
  apply w.gauss_limit (l := (atTop : Filter ℕ)) (Eventually.of_forall fun n => hit n i)
  intro d
  filter_upwards [eventually_ge_atTop d.degree] with n hn
  exact hf.coeff_revertIter hn i

end Conjectures.Bsd.ShaAvCoarseShiftLaw.W
end
