import Conjectures.Bsd.ClosureDotPort02.SPDChord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
SPDX-License-Identifier: Apache-2.0
SPD/Binary blob 25969c3b5994a6806671e2f3d0c549e6dded596b.
Changes: retain algebraic and squared-distance bounds; omit continuity
and midpoint manufacturing, which are not dependencies of the budget receiver.
-/
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix

open Real (exp)

abbrev B := Fin 2

def shear (t : ℝ) : GL B ℝ where
  val := !![1, 0; t, 1]
  inv := !![1, 0; -t, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

theorem val_shear (t : ℝ) : (shear t).val = !![1,0;t,1] := rfl

theorem shear_add (s t : ℝ) : shear (s+t) = shear s * shear t := by
  apply Units.ext
  simp [val_shear]

@[simp] theorem shear_zero : shear 0 = 1 := Units.ext (by simp [val_shear, Matrix.one_fin_two])

theorem shear_neg (t : ℝ) : shear (-t) = (shear t)⁻¹ := Units.ext rfl


def hv (a b θ : ℝ) : SPD B := flat (shear θ) ![a,b]

variable (a b c d θ φ : ℝ)

theorem hv_zero : hv a b 0 = diagE ![a,b] := by simp [hv]

theorem hv_origin : hv 0 0 0 = 1 := by
  have z : (![0,0] : B → ℝ) = 0 := by ext i; fin_cases i <;> rfl
  rw [hv_zero, z, diagE_zero]

theorem logdet_hv : (hv a b θ).logdet = a + b := by
  simp [hv, logdet_flat, val_shear, Fin.sum_univ_two]

theorem eval_hv (x : B → ℝ) :
    (hv a b θ).eval x = exp a * x 0^2 + exp b * (θ*x 0 + x 1)^2 := by
  simp [hv, eval_flat, val_shear, mulVec, dotProduct, Fin.sum_univ_two]

theorem mat_hv :
    (hv a b θ).mat = !![exp a + exp b * θ^2, exp b * θ; exp b * θ, exp b] := by
  rw [hv, flat, mat_pull, mat_diagE, val_shear]
  ext i j
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem pull_shear_hv : (hv a b θ).pull (shear φ) = hv a b (θ + φ) := by
  rw [hv, hv, pull_flat, shear_add]

theorem scale_hv (r : ℝ) : (hv a b θ).scale r = hv (r+a) (r+b) θ := by
  rw [hv, hv, scale_flat]
  congr 1; ext i; fin_cases i <;> rfl

theorem chord_hv (t : ℝ) :
    (hv a b θ).chord (hv c d θ) t = hv ((1-t)*a+t*c) ((1-t)*b+t*d) θ := by
  unfold hv; rw [chord_flat]
  congr 1; ext i; fin_cases i <;> rfl

theorem dsq_hv : (hv a b θ).dsq (hv c d θ) = (c-a)^2 + (d-b)^2 := by
  simp [hv, dsq_flat, Fin.sum_univ_two]


section
variable (p : SPD B)

def logV : ℝ := Real.log (p.mat 1 1)

def logH : ℝ := p.logdet - p.logV

def theta : ℝ := p.mat 0 1 / p.mat 1 1

theorem exp_logV : exp p.logV = p.mat 1 1 := Real.exp_log p.posDef.diag_pos

theorem exp_logH : exp p.logH = p.mat.det / p.mat 1 1 := by
  rw [logH, Real.exp_sub, exp_logV, exp_logdet]

theorem hv_coords : hv p.logH p.logV p.theta = p := by
  have h : 0 < p.mat 1 1 := p.posDef.diag_pos
  apply SPD.ext
  rw [mat_hv, exp_logH, exp_logV, theta, Matrix.det_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [p.symm 1 0] <;> field_simp
  ring

@[simp] theorem logV_hv : (hv a b θ).logV = b := by simp [logV, mat_hv]

@[simp] theorem logH_hv : (hv a b θ).logH = a := by simp [logH, logdet_hv]

@[simp] theorem theta_hv : (hv a b θ).theta = θ := by
  simp [theta, mat_hv]


end

def swapXY : GL B ℝ where
  val := !![0,1;1,0]
  inv := !![0,1;1,0]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

theorem mat_swap (p : SPD B) :
    (p.pull swapXY).mat = !![p.mat 1 1, p.mat 1 0; p.mat 0 1, p.mat 0 0] := by
  rw [mat_pull, show swapXY.val = !![0,1;1,0] from rfl]
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

theorem logdet_swap (p : SPD B) : (p.pull swapXY).logdet = p.logdet := by
  rw [logdet_pull, show swapXY.val = !![0,1;1,0] from rfl]
  simp

theorem swap_hv_zero : (hv a b 0).pull swapXY = hv b a 0 :=
  SPD.ext (by simp [mat_swap, mat_hv])

/-! ## The squared distance and its bounds -/

theorem trace_ratio_pull {n : Type*} [Fintype n] [DecidableEq n] (p q : SPD n) (k : GL n ℝ) :
    ((p.pull k).ratio (q.pull k)).trace = (p.ratio q).trace := by
  obtain ⟨g,v,w,rfl,rfl⟩ := exists_flat p q
  simp only [pull_flat, ratio_flat, trace_flatOp]

theorem trace_ratio_hv :
    ((hv a b θ).ratio (hv c d φ)).trace =
      exp (c-a) + exp (d-b) + exp (d-a) * (φ-θ)^2 := by
  rw [← trace_ratio_pull _ _ (shear (-θ)), pull_shear_hv, pull_shear_hv, add_neg_cancel,
    ← sub_eq_add_neg, hv_zero, ratio, ← mat_inv, inv_diagE, mat_hv, mat_diagE]
  simp [trace, Fin.sum_univ_two, sub_eq_add_neg, Real.exp_add]
  ring

open Real (cosh)

theorem dsq_via_cosh (p q : SPD B) (u : ℝ) (hu : q.logdet - p.logdet = 2*u) :
    ∃ r : ℝ, p.dsq q = 2*(u^2+r^2) ∧ (p.ratio q).trace = exp u * (2 * cosh r) := by
  obtain ⟨g,v,rfl,rfl⟩ := exists_flat_zero p q
  simp [logdet_flat, Fin.sum_univ_two] at hu
  let r := (v 0 - v 1)/2
  have e : v 0 = u + r := by unfold r; linarith
  have f : v 1 = u + -r := by unfold r; linarith
  use r
  simp only [dsq_flat, ratio_flat, trace_flatOp, Pi.zero_apply, sub_zero, Fin.sum_univ_two,
    e, f, Real.cosh_eq, Real.exp_add]
  constructor <;> ring

private theorem sq_gap {x y : ℝ} (h : cosh x ≤ cosh y) :
    0 ≤ y^2 - x^2 ∧ y^2 - x^2 ≤ 2 * (cosh y - cosh x) := by
  have xy := Real.cosh_le_cosh.mp h
  refine ⟨sub_nonneg.mpr (sq_le_sq.mpr xy), ?_⟩
  let u := (|y| + |x|)/2
  let v := (|y| - |x|)/2
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr xy) (by norm_num)
  rw [← sq_abs y, ← sq_abs x, ← Real.cosh_abs y, ← Real.cosh_abs x,
    show |y| = u + v by unfold u v; ring, show |x| = u - v by unfold u v; ring,
    Real.cosh_add, Real.cosh_sub]
  have ht : u*v ≤ Real.sinh u * Real.sinh v :=
    mul_le_mul (Real.self_le_sinh_iff.mpr hu) (Real.self_le_sinh_iff.mpr hv) hv
      (Real.sinh_nonneg_iff.mpr hu)
  linear_combination 4*ht

theorem dsq_excess_hv :
    (hv a b θ).dsq (hv c d φ) - ((c-a)^2+(d-b)^2) ∈
      Set.Icc 0 (2 * (exp ((b-a+d-c)/2) * (φ-θ)^2)) := by
  let u := (c+d-(a+b))/2
  have hu (z : ℝ) : (hv c d z).logdet - (hv a b θ).logdet = 2*u := by
    rw [logdet_hv, logdet_hv]; unfold u; ring
  obtain ⟨x,hx,ex⟩ := dsq_via_cosh _ _ _ (hu θ)
  obtain ⟨y,hy,ey⟩ := dsq_via_cosh _ _ _ (hu φ)
  rw [dsq_hv] at hx
  rw [hy, hx]
  rw [trace_ratio_hv] at ex ey
  have gap : 2*(cosh y - cosh x) = exp ((b-a+d-c)/2) * (φ-θ)^2 := by
    apply mul_left_cancel₀ (Real.exp_pos u).ne'
    rw [← mul_assoc _ (exp _) _, ← Real.exp_add,
      show u + (b-a+d-c)/2 = d-a by unfold u; ring]
    linear_combination ex - ey
  have le : cosh x ≤ cosh y := by
    have h : 0 ≤ 2*(cosh y - cosh x) := by rw [gap]; positivity
    linarith only [h]
  obtain ⟨h, k⟩ := sq_gap le
  rw [← gap]
  exact ⟨by linear_combination 2*h, by linear_combination 2*k⟩

theorem coord_le_dsq_hv :
    (c-a)^2 + (d-b)^2 ≤ (hv a b θ).dsq (hv c d φ) :=
  sub_nonneg.mp (dsq_excess_hv ..).1

theorem dsq_hv_le :
    (hv a b θ).dsq (hv c d φ) ≤
      (c-a)^2 + (d-b)^2 + 2 * (exp ((b-a+d-c)/2) * (φ-θ)^2) :=
  sub_le_iff_le_add'.mp (dsq_excess_hv ..).2

theorem dsq_shear_le :
    (hv a b θ).dsq (hv a b φ) ≤ 2 * exp (b-a) * (φ-θ)^2 := by
  apply (dsq_hv_le ..).trans
  rw [show (b-a+b-a)/2 = b-a by ring]; exact le_of_eq (by ring)

theorem coord_le_dsq (p q : SPD B) :
    (q.logH - p.logH)^2 + (q.logV - p.logV)^2 ≤ p.dsq q := by
  simpa only [hv_coords] using
    coord_le_dsq_hv p.logH p.logV q.logH q.logV p.theta q.theta

end OAI.NumberTheory.RankCircuits.SPD
