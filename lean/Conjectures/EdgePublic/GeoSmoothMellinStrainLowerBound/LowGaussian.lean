import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay

/-!
  Low-parameter Gaussian bounds (LB2) and rotation-invariant probability measure on S^2,
  following EDGE-Public D1/paper.md sections LB1-LB2.
-/

noncomputable section
namespace GeoSmoothMellin

open GeoCD MeasureTheory Set Filter Topology Real
open scoped BigOperators Classical ENNReal

abbrev b : ℝ := Real.sqrt 3 / 2

lemma b_pos : 0 < b := by unfold b; positivity

lemma b_sq : b ^ 2 = 3 / 4 := by
  unfold b
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

lemma H_sq (n : ℕ) : H n ^ 2 = b * (n : ℝ) / (4 * Real.pi) := by
  unfold H b
  exact Real.sq_sqrt (by positivity)

lemma four_pi_H_sq (n : ℕ) : 4 * Real.pi * H n ^ 2 = b * (n : ℝ) := by
  rw [H_sq]
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp

def latL (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * ((1 : ℂ) / 2 + Complex.I * (b : ℂ))

def dualL (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) + Complex.I * ((((p.2 : ℝ) - (p.1 : ℝ) / 2) / b : ℝ) : ℂ)

lemma latL_norm_sq (p : ℤ × ℤ) :
    ‖latL p‖ ^ 2 = (p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (latL p).re = (p.1 : ℝ) + (p.2 : ℝ) / 2 := by
    simp [latL, Complex.add_re, Complex.mul_re]
    ring
  have him : (latL p).im = b * (p.2 : ℝ) := by
    simp [latL, Complex.add_im, Complex.mul_im]
    ring
  rw [hre, him]
  nlinarith [b_sq]

lemma dualL_norm_sq (p : ℤ × ℤ) :
    ‖dualL p‖ ^ 2 = (4 / 3 : ℝ) * ((p.1 : ℝ) ^ 2 - (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (dualL p).re = (p.1 : ℝ) := by
    unfold dualL
    rw [Complex.add_re, Complex.intCast_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero]
  have him : (dualL p).im = ((p.2 : ℝ) - (p.1 : ℝ) / 2) / b := by
    unfold dualL
    rw [Complex.add_im, Complex.intCast_im, zero_add, Complex.I_mul_im, Complex.ofReal_re]
  rw [hre, him, ← sq, ← sq, div_pow, b_sq]
  ring

lemma int_quad_ge_one {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 - (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2 := by
  have h : (1 : ℤ) ≤ p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 := by
    have hnn : 0 ≤ p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 := by nlinarith [sq_nonneg (2 * p.1 - p.2), sq_nonneg p.2]
    have hne : p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 ≠ 0 := by
      intro hz
      have h1 : (2 * p.1 - p.2) ^ 2 + 3 * p.2 ^ 2 = 0 := by linarith
      have h2 : p.2 = 0 := by nlinarith [sq_nonneg (2 * p.1 - p.2)]
      have h3 : p.1 = 0 := by rw [h2] at h1; nlinarith
      exact hp (Prod.ext h3 h2)
    omega
  exact_mod_cast h

lemma int_quad_pos_ge_one {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2 := by
  have h := int_quad_ge_one (p := (p.1, -p.2)) (by
    intro heq
    apply hp
    have h1 : p.1 = 0 := congrArg Prod.fst heq
    have h2 : -p.2 = 0 := congrArg Prod.snd heq
    exact Prod.ext h1 (neg_eq_zero.mp h2))
  push_cast at h
  linarith

lemma dualL_norm_sq_ge {p : ℤ × ℤ} (hp : p ≠ (0, 0)) : (4 / 3 : ℝ) ≤ ‖dualL p‖ ^ 2 := by
  rw [dualL_norm_sq]
  linarith [int_quad_ge_one hp]

lemma quad_ge_half_sum (a c : ℝ) : (a ^ 2 + c ^ 2) / 2 ≤ a ^ 2 - a * c + c ^ 2 := by
  nlinarith [sq_nonneg (a - c)]

lemma quad_pos_ge_half_sum (a c : ℝ) : (a ^ 2 + c ^ 2) / 2 ≤ a ^ 2 + a * c + c ^ 2 := by
  nlinarith [sq_nonneg (a + c)]

lemma summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℤ => Real.exp (-c * (m : ℝ) ^ 2)) := by
  have h1 : Summable (fun m : ℕ => Real.exp (-c * (m : ℝ))) := by
    have hlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).congr fun m => ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 : Summable (fun m : ℕ => Real.exp (-c * (m : ℝ) ^ 2)) := by
    refine h1.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun m => ?_
    apply Real.exp_le_exp.mpr
    have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : (m : ℕ) ≤ m * m := by cases m with | zero => simp | succ k => nlinarith
      exact_mod_cast (by simpa [sq] using this : m ≤ m ^ 2)
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨h2, h2.congr fun m => ?_⟩
  push_cast; ring_nf

lemma summable_exp_neg_mul_pair {c : ℝ} (hc : 0 < c) :
    Summable (fun p : ℤ × ℤ => Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) := by
  have h1 := summable_exp_neg_mul_int_sq hc
  have hprod : Summable (fun p : ℤ × ℤ =>
      Real.exp (-c * (p.1 : ℝ) ^ 2) * Real.exp (-c * (p.2 : ℝ) ^ 2)) :=
    h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  exact hprod.congr fun p => by rw [← Real.exp_add]; congr 1; ring

lemma summable_latL {v : ℝ} (hv : 0 < v) :
    Summable (fun p : ℤ × ℤ => Real.exp (-v * ‖latL p‖ ^ 2)) := by
  refine (summable_exp_neg_mul_pair (half_pos hv)).of_nonneg_of_le
    (fun _ => (Real.exp_pos _).le) fun p => ?_
  apply Real.exp_le_exp.mpr
  rw [latL_norm_sq]
  nlinarith [quad_pos_ge_half_sum (p.1 : ℝ) (p.2 : ℝ)]

lemma summable_dualL {a : ℝ} (ha : 0 < a) :
    Summable (fun p : ℤ × ℤ => Real.exp (-a * ‖dualL p‖ ^ 2)) := by
  refine (summable_exp_neg_mul_pair (by linarith : 0 < (2 / 3 : ℝ) * a)).of_nonneg_of_le
    (fun _ => (Real.exp_pos _).le) fun p => ?_
  apply Real.exp_le_exp.mpr
  rw [dualL_norm_sq]
  nlinarith [quad_ge_half_sum (p.1 : ℝ) (p.2 : ℝ)]

def Theta (v : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, Real.exp (-v * ‖latL p‖ ^ 2)

def Gsum {n : ℕ} (x : Fin n → X) (v : ℝ) : ℝ :=
  ∑ i, ∑ j, Real.exp (-v * (H n * chord (x i) (x j)) ^ 2)

def Mcont (n : ℕ) (v : ℝ) : ℝ :=
  (n : ℝ) * Real.pi / (b * v) * (1 - Real.exp (-4 * H n ^ 2 * v))

def difVal {n : ℕ} (x : Fin n → X) (v : ℝ) : ℝ :=
  Gsum x v - Mcont n v - (n : ℝ) * (Theta v - Real.pi / (b * v))

def Mval (s κ : ℝ) {n : ℕ} (x : Fin n → X) : ℝ :=
  ∫ v in Set.Ioi (κ ^ 2), difVal x v * v ^ (s / 2 - 1)

/-! ### 1. 2D Gaussian Poisson summation on the triangular lattice -/

private lemma cpow_half_inv {r : ℝ} (hr : 0 < r) :
    (1 : ℂ) / ((r : ℂ) ^ (1 / 2 : ℂ)) = ((Real.sqrt r⁻¹ : ℝ) : ℂ) := by
  have h1 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [h1, ← Complex.ofReal_cpow hr.le, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  norm_cast; rw [one_div]

private lemma theta_step1 {v : ℝ} (hv : 0 < v) (m : ℤ) :
    (∑' k : ℤ, Complex.exp (-(v : ℂ) * (((k : ℝ) + (m : ℝ) / 2 : ℝ) : ℂ) ^ 2)) =
      ((Real.sqrt (Real.pi / v) : ℝ) : ℂ) *
        ∑' r : ℤ, Complex.exp (-((Real.pi ^ 2 / v : ℝ) : ℂ) * (r : ℂ) ^ 2 +
          Complex.I * Real.pi * (r : ℂ) * (m : ℂ)) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have ha1 : 0 < ((v / Real.pi : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; exact div_pos hv hpi
  have hshift :
      (∑' k : ℤ, Complex.exp (-(v : ℂ) * (((k : ℝ) + (m : ℝ) / 2 : ℝ) : ℂ) ^ 2)) =
        Complex.exp (-(v : ℂ) * (((m : ℝ) / 2 : ℝ) : ℂ) ^ 2) *
          ∑' k : ℤ, Complex.exp (-Real.pi * ((v / Real.pi : ℝ) : ℂ) * (k : ℂ) ^ 2 +
            2 * Real.pi * ((-(v * (m : ℝ) / (2 * Real.pi)) : ℝ) : ℂ) * (k : ℂ)) := by
    rw [← tsum_mul_left]; congr 1; ext k; rw [← Complex.exp_add]; congr 1
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hpi.ne']; ring
  rw [hshift, Complex.tsum_exp_neg_quadratic ha1 ((-(v * (m : ℝ) / (2 * Real.pi)) : ℝ) : ℂ)]
  rw [cpow_half_inv (div_pos hv hpi), inv_div]
  rw [← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc]
  congr 1; rw [← tsum_mul_left]; congr 1; ext r; rw [← Complex.exp_add]; congr 1
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
  have hrew : -((v : ℂ)) * (((m : ℝ) / 2 : ℝ) : ℂ) ^ 2 +
      -((Real.pi : ℂ)) / ((v / Real.pi : ℝ) : ℂ) *
        ((r : ℂ) + Complex.I * ((-(v * (m : ℝ) / (2 * Real.pi)) : ℝ) : ℂ)) ^ 2 =
      -((Real.pi ^ 2 / v : ℝ) : ℂ) * (r : ℂ) ^ 2 +
        Complex.I * Real.pi * (r : ℂ) * (m : ℂ) := by
    push_cast; field_simp [hvC, hpiC]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf
    rw [hI2]
    ring
  rw [hrew]

private lemma theta_step2_alg {v pi bb : ℝ} (hv : v ≠ 0) (hpi : pi ≠ 0) (hbb : bb ≠ 0) (r s : ℤ) :
    -((pi : ℂ)) / ((v * bb ^ 2 / pi : ℝ) : ℂ) *
        ((s : ℂ) + Complex.I * (Complex.I * (((r : ℝ) / 2 : ℝ) : ℂ))) ^ 2 =
      -((pi ^ 2 / (v * bb ^ 2) : ℝ) : ℂ) * (((s : ℝ) - (r : ℝ) / 2 : ℝ) : ℂ) ^ 2 := by
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have hpiC : (pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi
  have hbC : (bb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbb
  push_cast
  rw [show Complex.I * (Complex.I * ((r : ℂ) / 2)) = -((r : ℂ) / 2) by
    rw [← mul_assoc, Complex.I_mul_I]; ring]
  field_simp [hvC, hpiC, hbC]
  ring

private lemma theta_step2 {v : ℝ} (hv : 0 < v) (r : ℤ) :
    (∑' m : ℤ, Complex.exp (-Real.pi * ((v * b ^ 2 / Real.pi : ℝ) : ℂ) * (m : ℂ) ^ 2 +
        2 * Real.pi * (Complex.I * (((r : ℝ) / 2 : ℝ) : ℂ)) * (m : ℂ))) =
      ((Real.sqrt (Real.pi / (v * b ^ 2)) : ℝ) : ℂ) *
        ∑' s : ℤ, Complex.exp (-((Real.pi ^ 2 / (v * b ^ 2) : ℝ) : ℂ) *
          (((s : ℝ) - (r : ℝ) / 2 : ℝ) : ℂ) ^ 2) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hvpi : 0 < v * b ^ 2 / Real.pi := div_pos (mul_pos hv (sq_pos_of_pos b_pos)) hpi
  have ha2 : 0 < ((v * b ^ 2 / Real.pi : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact hvpi
  rw [Complex.tsum_exp_neg_quadratic ha2 (Complex.I * (((r : ℝ) / 2 : ℝ) : ℂ))]
  rw [cpow_half_inv hvpi, inv_div]
  refine congrArg _ (tsum_congr fun s => congrArg Complex.exp ?_)
  exact theta_step2_alg hv.ne' hpi.ne' b_pos.ne' r s

private lemma tsum_swap_C {f : ℤ × ℤ → ℂ} (hf : Summable f) :
    (∑' a : ℤ, ∑' c : ℤ, f (a, c)) = ∑' c : ℤ, ∑' a : ℤ, f (a, c) := by
  rw [← hf.tsum_prod, ← (Equiv.prodComm ℤ ℤ).tsum_eq f]
  exact (hf.comp_injective (Equiv.prodComm ℤ ℤ).injective).tsum_prod

private lemma sqrt_pi_prod_alg {v pi bb : ℝ} (hv : 0 < v) (hpi : 0 < pi) (hbb : 0 < bb) :
    Real.sqrt (pi / v) * Real.sqrt (pi / (v * bb ^ 2)) = pi / (bb * v) := by
  rw [← Real.sqrt_mul (by positivity)]
  have : pi / v * (pi / (v * bb ^ 2)) = (pi / (bb * v)) ^ 2 := by
    field_simp [hbb.ne', hv.ne']
  rw [this, Real.sqrt_sq (by positivity)]

private lemma dualL_exp_alg {v pi bb : ℝ} (hv : v ≠ 0) (hbb : bb ≠ 0) (r s : ℤ) :
    -((pi ^ 2 / v : ℝ) : ℂ) * (r : ℂ) ^ 2 +
        -((pi ^ 2 / (v * bb ^ 2) : ℝ) : ℂ) * (((s : ℝ) - (r : ℝ) / 2 : ℝ) : ℂ) ^ 2 =
      -((pi ^ 2 * ((r : ℝ) ^ 2 + ((s : ℝ) - (r : ℝ) / 2) ^ 2 / bb ^ 2) / v : ℝ) : ℂ) := by
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have hbC : (bb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbb
  push_cast; field_simp [hvC, hbC]; ring

lemma theta_poisson {v : ℝ} (hv : 0 < v) :
    Theta v = (Real.pi / (b * v)) *
      ∑' q : ℤ × ℤ, Real.exp (-Real.pi ^ 2 * ‖dualL q‖ ^ 2 / v) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsumL : Summable (fun p : ℤ × ℤ =>
      Complex.exp (-(v : ℂ) * ((‖latL p‖ ^ 2 : ℝ) : ℂ))) := by
    refine (summable_latL hv).of_norm_bounded fun p => ?_
    rw [Complex.norm_exp, show (-(v : ℂ) * ((‖latL p‖ ^ 2 : ℝ) : ℂ)).re = -v * ‖latL p‖ ^ 2 by
      norm_cast]
  have hsplit : (Theta v : ℂ) =
      ∑' m : ℤ, Complex.exp (-((v * b ^ 2 : ℝ) : ℂ) * (m : ℂ) ^ 2) *
        ∑' k : ℤ, Complex.exp (-(v : ℂ) * (((k : ℝ) + (m : ℝ) / 2 : ℝ) : ℂ) ^ 2) := by
    have hc : (Theta v : ℂ) =
        ∑' p : ℤ × ℤ, Complex.exp (-(v : ℂ) * ((‖latL p‖ ^ 2 : ℝ) : ℂ)) := by
      unfold Theta; rw [Complex.ofReal_tsum]; congr 1; ext p; simp [Complex.ofReal_exp]
    rw [hc, hsumL.tsum_prod, tsum_swap_C hsumL]
    congr 1; ext m; rw [← tsum_mul_left]; congr 1; ext k
    rw [← Complex.exp_add]; congr 1; rw [latL_norm_sq, b_sq]; push_cast; ring
  have hsum_mr : Summable (fun p : ℤ × ℤ =>
      Complex.exp (-((v * b ^ 2 : ℝ) : ℂ) * (p.1 : ℂ) ^ 2) *
        Complex.exp (-((Real.pi ^ 2 / v : ℝ) : ℂ) * (p.2 : ℂ) ^ 2 +
          Complex.I * Real.pi * (p.2 : ℂ) * (p.1 : ℂ))) := by
    have h1 := summable_exp_neg_mul_int_sq (by positivity : 0 < v * b ^ 2)
    have h2 := summable_exp_neg_mul_int_sq (by positivity : 0 < Real.pi ^ 2 / v)
    refine (h1.mul_of_nonneg h2 (fun _ => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le)).of_norm_bounded fun p => ?_
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hr1 : (-((v * b ^ 2 : ℝ) : ℂ) * (p.1 : ℂ) ^ 2).re = -(v * b ^ 2) * (p.1 : ℝ) ^ 2 := by
      rw [show -((v * b ^ 2 : ℝ) : ℂ) * (p.1 : ℂ) ^ 2 = ((-(v * b ^ 2) * (p.1 : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    have hr2 : (-((Real.pi ^ 2 / v : ℝ) : ℂ) * (p.2 : ℂ) ^ 2 +
        Complex.I * Real.pi * (p.2 : ℂ) * (p.1 : ℂ)).re = -(Real.pi ^ 2 / v) * (p.2 : ℝ) ^ 2 := by
      rw [Complex.add_re,
        show -((Real.pi ^ 2 / v : ℝ) : ℂ) * (p.2 : ℂ) ^ 2 = ((-(Real.pi ^ 2 / v) * (p.2 : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re,
        show Complex.I * (Real.pi : ℂ) * (p.2 : ℂ) * (p.1 : ℂ) = Complex.I * ((Real.pi * (p.2 : ℝ) * (p.1 : ℝ) : ℝ) : ℂ) by push_cast; ring]
      simp [Complex.mul_re]
    rw [hr1, hr2]
  have hS : ∀ r m : ℤ,
      Complex.exp (-((v * b ^ 2 : ℝ) : ℂ) * (m : ℂ) ^ 2) *
        Complex.exp (-((Real.pi ^ 2 / v : ℝ) : ℂ) * (r : ℂ) ^ 2 +
          Complex.I * Real.pi * (r : ℂ) * (m : ℂ)) =
        Complex.exp (-((Real.pi ^ 2 / v : ℝ) : ℂ) * (r : ℂ) ^ 2) *
          Complex.exp (-Real.pi * ((v * b ^ 2 / Real.pi : ℝ) : ℂ) * (m : ℂ) ^ 2 +
            2 * Real.pi * (Complex.I * (((r : ℝ) / 2 : ℝ) : ℂ)) * (m : ℂ)) := by
    intro r m; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hpi.ne']; ring
  have hmainC : (Theta v : ℂ) =
      (((Real.pi / (b * v)) * ∑' q : ℤ × ℤ, Real.exp (-Real.pi ^ 2 * ‖dualL q‖ ^ 2 / v) : ℝ) : ℂ) := by
    rw [hsplit]
    have hrw1 : ∀ m : ℤ, Complex.exp (-((v * b ^ 2 : ℝ) : ℂ) * (m : ℂ) ^ 2) *
        ∑' k : ℤ, Complex.exp (-(v : ℂ) * (((k : ℝ) + (m : ℝ) / 2 : ℝ) : ℂ) ^ 2) =
        ((Real.sqrt (Real.pi / v) : ℝ) : ℂ) *
          ∑' r : ℤ, Complex.exp (-((v * b ^ 2 : ℝ) : ℂ) * (m : ℂ) ^ 2) *
            Complex.exp (-((Real.pi ^ 2 / v : ℝ) : ℂ) * (r : ℂ) ^ 2 +
              Complex.I * Real.pi * (r : ℂ) * (m : ℂ)) := by
      intro m; rw [theta_step1 hv m, ← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc, tsum_mul_left]
    simp_rw [hrw1]
    rw [tsum_mul_left, tsum_swap_C hsum_mr]
    have hrw2 : ∀ r : ℤ, ∑' m : ℤ,
        Complex.exp (-((v * b ^ 2 : ℝ) : ℂ) * (m : ℂ) ^ 2) *
          Complex.exp (-((Real.pi ^ 2 / v : ℝ) : ℂ) * (r : ℂ) ^ 2 +
            Complex.I * Real.pi * (r : ℂ) * (m : ℂ)) =
        ((Real.sqrt (Real.pi / (v * b ^ 2)) : ℝ) : ℂ) *
          ∑' s : ℤ, Complex.exp (-((Real.pi ^ 2 / v : ℝ) : ℂ) * (r : ℂ) ^ 2) *
            Complex.exp (-((Real.pi ^ 2 / (v * b ^ 2) : ℝ) : ℂ) *
              (((s : ℝ) - (r : ℝ) / 2 : ℝ) : ℂ) ^ 2) := by
      intro r; simp_rw [hS r]; rw [tsum_mul_left, theta_step2 hv r, ← mul_assoc,
        mul_comm (Complex.exp _) _, mul_assoc, tsum_mul_left]
    simp_rw [hrw2, tsum_mul_left, ← mul_assoc]
    have hcoef : Real.sqrt (Real.pi / v) * Real.sqrt (Real.pi / (v * b ^ 2)) = Real.pi / (b * v) :=
      sqrt_pi_prod_alg hv hpi b_pos
    have hcoefC : ((Real.sqrt (Real.pi / v) : ℝ) : ℂ) * ((Real.sqrt (Real.pi / (v * b ^ 2)) : ℝ) : ℂ) =
        ((Real.pi / (b * v) : ℝ) : ℂ) := by exact_mod_cast hcoef
    rw [hcoefC, Complex.ofReal_mul]; congr 1
    rw [Complex.ofReal_tsum]
    have hsumR : Summable (fun q : ℤ × ℤ =>
        Complex.exp (-((Real.pi ^ 2 * ‖dualL q‖ ^ 2 / v : ℝ) : ℂ))) := by
      refine (summable_dualL (by positivity : 0 < Real.pi ^ 2 / v)).of_norm_bounded fun q => ?_
      rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
      exact le_of_eq (by congr 1; ring)
    have hcast : (fun q : ℤ × ℤ => ((Real.exp (-Real.pi ^ 2 * ‖dualL q‖ ^ 2 / v) : ℝ) : ℂ)) =
        (fun q : ℤ × ℤ => Complex.exp (-((Real.pi ^ 2 * ‖dualL q‖ ^ 2 / v : ℝ) : ℂ))) := by
      ext q; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hcast, hsumR.tsum_prod]
    refine tsum_congr fun r => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun s => ?_
    rw [← Complex.exp_add]; congr 1
    have hdn : ‖dualL (r, s)‖ ^ 2 = (r : ℝ) ^ 2 + ((s : ℝ) - (r : ℝ) / 2) ^ 2 / b ^ 2 := by
      rw [dualL_norm_sq, b_sq]; ring
    rw [hdn]
    exact dualL_exp_alg hv.ne' b_pos.ne' r s
  exact_mod_cast hmainC

lemma theta_sub_nonneg {v : ℝ} (hv : 0 < v) :
    0 ≤ Theta v - Real.pi / (b * v) := by
  rw [theta_poisson hv]
  have hs := summable_dualL (by positivity : 0 < Real.pi ^ 2 / v)
  have h0 : Real.exp (-Real.pi ^ 2 * ‖dualL (0, 0)‖ ^ 2 / v) = 1 := by
    simp [dualL]
  have hle : (1 : ℝ) ≤ ∑' q : ℤ × ℤ, Real.exp (-Real.pi ^ 2 * ‖dualL q‖ ^ 2 / v) := by
    rw [← h0]
    exact (hs.congr fun q => by congr 1; ring).le_tsum (0, 0) fun _ _ => (Real.exp_pos _).le
  have hc : 0 < Real.pi / (b * v) := by positivity
  nlinarith

lemma theta_sub_bound : ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v → v ≤ 1 →
    Theta v - Real.pi / (b * v) ≤ C * v⁻¹ * Real.exp (-6 / v) := by
  let S := ∑' q : ℤ × ℤ, Real.exp (-(1 / 2 : ℝ) * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2))
  have hS_sum := summable_exp_neg_mul_pair (by norm_num : (0 : ℝ) < 1 / 2)
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (Real.exp_pos _) (hS_sum.le_tsum (0, 0) fun _ _ => (Real.exp_pos _).le)
  refine ⟨(Real.pi / b) * S, by positivity, fun v hv hv1 => ?_⟩
  rw [theta_poisson hv]
  have hsum := (summable_dualL (by positivity : 0 < Real.pi ^ 2 / v)).congr
    (fun q => by congr 1; ring : ∀ q, Real.exp (-(Real.pi ^ 2 / v) * ‖dualL q‖ ^ 2) =
      Real.exp (-Real.pi ^ 2 * ‖dualL q‖ ^ 2 / v))
  have h0 : Real.exp (-Real.pi ^ 2 * ‖dualL (0, 0)‖ ^ 2 / v) = 1 := by simp [dualL]
  have hsplit : (∑' q : ℤ × ℤ, Real.exp (-Real.pi ^ 2 * ‖dualL q‖ ^ 2 / v)) - 1 =
      ∑' q : ℤ × ℤ, if q = (0, 0) then 0 else Real.exp (-Real.pi ^ 2 * ‖dualL q‖ ^ 2 / v) := by
    have hsplit' := hsum.tsum_eq_add_tsum_ite (0, 0)
    rw [h0] at hsplit'
    linarith
  have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hterm : ∀ q : ℤ × ℤ,
      (if q = (0, 0) then 0 else Real.exp (-Real.pi ^ 2 * ‖dualL q‖ ^ 2 / v)) ≤
        Real.exp (-6 / v) * Real.exp (-(1 / 2 : ℝ) * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) := by
    intro q
    split_ifs with hq
    · positivity
    · rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : (4 / 3 : ℝ) ≤ ‖dualL q‖ ^ 2 := dualL_norm_sq_ge hq
      have h2 : (2 / 3 : ℝ) * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) ≤ ‖dualL q‖ ^ 2 := by
        rw [dualL_norm_sq]; nlinarith [quad_ge_half_sum (q.1 : ℝ) (q.2 : ℝ)]
      have h3 : (6 : ℝ) + (1 / 2 : ℝ) * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) ≤
          Real.pi ^ 2 * ‖dualL q‖ ^ 2 := by
        have hpart1 : (6 : ℝ) ≤ (Real.pi ^ 2 / 2) * ‖dualL q‖ ^ 2 := by nlinarith
        have hpart2 : (1 / 2 : ℝ) * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) ≤
            (Real.pi ^ 2 / 2) * ‖dualL q‖ ^ 2 := by nlinarith
        linarith
      have h4 : (1 / 2 : ℝ) * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) ≤
          (1 / 2 : ℝ) * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) / v := by
        rw [le_div_iff₀ hv]; nlinarith [sq_nonneg (q.1 : ℝ), sq_nonneg (q.2 : ℝ)]
      have h5 : (-Real.pi ^ 2 * ‖dualL q‖ ^ 2) / v ≤
          -6 / v - (1 / 2 : ℝ) * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) / v := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by linarith) hv.le
      linarith
  have htsum_bd :
      (∑' q : ℤ × ℤ, if q = (0, 0) then 0 else Real.exp (-Real.pi ^ 2 * ‖dualL q‖ ^ 2 / v)) ≤
        Real.exp (-6 / v) * S := by
    calc _ ≤ ∑' q : ℤ × ℤ, Real.exp (-6 / v) *
          Real.exp (-(1 / 2 : ℝ) * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) :=
          Summable.tsum_le_tsum hterm
            (hsum.of_nonneg_of_le (fun q => by split_ifs <;> positivity) fun q => by
              split_ifs <;> [positivity; exact le_rfl])
            (hS_sum.mul_left _)
      _ = Real.exp (-6 / v) * S := tsum_mul_left
  have hrew : Real.pi / (b * v) *
        (∑' q : ℤ × ℤ, Real.exp (-Real.pi ^ 2 * ‖dualL q‖ ^ 2 / v)) - Real.pi / (b * v) =
      Real.pi / (b * v) *
        ((∑' q : ℤ × ℤ, Real.exp (-Real.pi ^ 2 * ‖dualL q‖ ^ 2 / v)) - 1) := by ring
  rw [hrew, hsplit]
  calc Real.pi / (b * v) * _ ≤ Real.pi / (b * v) * (Real.exp (-6 / v) * S) :=
        mul_le_mul_of_nonneg_left htsum_bd (by positivity)
    _ = (Real.pi / b * S) * v⁻¹ * Real.exp (-6 / v) := by ring

/-! ### 2. Rotation-invariant probability measure on S^2 -/

def cyl (p : ℝ × ℝ) : X :=
  let s := Real.sqrt (1 - p.1 ^ 2)
  ![s * Real.cos p.2, s * Real.sin p.2, p.1]

lemma cyl_sphere {p : ℝ × ℝ} (ht : |p.1| ≤ 1) : sphere (cyl p) := by
  have hsq : p.1 ^ 2 ≤ 1 := by
    have := abs_le.mp ht; nlinarith
  unfold sphere dot cyl
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hs : Real.sqrt (1 - p.1 ^ 2) ^ 2 = 1 - p.1 ^ 2 := Real.sq_sqrt (by linarith)
  have hcs := Real.cos_sq_add_sin_sq p.2
  nlinarith

lemma cyl_measurable : Measurable cyl := by
  rw [measurable_pi_iff]
  intro i
  fin_cases i <;> simp [cyl] <;> fun_prop

def s2Prob : Measure X :=
  (ENNReal.ofReal (4 * Real.pi))⁻¹ • (Measure.map cyl (volume.restrict (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi)))

private lemma vol_cyl_dom :
    volume (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

lemma isProbabilityMeasure_s2Prob : IsProbabilityMeasure s2Prob := by
  constructor
  unfold s2Prob
  rw [smul_apply, smul_eq_mul, Measure.map_apply cyl_measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, vol_cyl_dom]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

lemma s2Prob_ae_sphere : ∀ᵐ y ∂s2Prob, sphere y := by
  have hsub : {p : ℝ × ℝ | sphere (cyl p)} ⊇ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := by
    intro p hp
    exact cyl_sphere (abs_le.mpr ⟨hp.1.1.le, hp.1.2.le⟩)
  unfold s2Prob
  rw [ae_iff]
  have hm : MeasurableSet {y : X | ¬sphere y} := by
    refine (measurableSet_eq_fun ?_ measurable_const).compl
    simp only [dot]
    fun_prop
  rw [smul_apply, smul_eq_mul, Measure.map_apply cyl_measurable hm,
    Measure.restrict_apply (cyl_measurable hm)]
  have hempty : cyl ⁻¹' {y : X | ¬sphere y} ∩ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) = ∅ := by
    ext p; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false,
      not_and]
    intro hns hp; exact hns (hsub hp)
  rw [hempty, measure_empty, mul_zero]

lemma integral_s2Prob {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : AEStronglyMeasurable f s2Prob) :
    ∫ y, f y ∂s2Prob = (4 * Real.pi)⁻¹ •
      ∫ p in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, f (cyl p) := by
  unfold s2Prob at hf ⊢
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]
  congr 1
  have hc : (ENNReal.ofReal (4 * Real.pi))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  exact integral_map cyl_measurable.aemeasurable
    (hf.mono_ac (Measure.absolutelyContinuous_smul hc))

def e3 : X := ![0, 0, 1]

lemma sphere_e3 : sphere e3 := by
  unfold sphere dot e3; simp [Fin.sum_univ_three]

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def toE3 (x : X) : E3 := (WithLp.equiv 2 X).symm x
def ofE3 (w : E3) : X := WithLp.equiv 2 X w

lemma toE3_ofE3 (w : E3) : toE3 (ofE3 w) = w := rfl
lemma ofE3_toE3 (x : X) : ofE3 (toE3 x) = x := rfl

lemma inner_toE3 (a c : X) : inner ℝ (toE3 a) (toE3 c) = dot a c := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dot, dotProduct, toE3, mul_comm]

lemma norm_sq_toE3 (a : X) : ‖toE3 a‖ ^ 2 = dot a a := by
  rw [← real_inner_self_eq_norm_sq, inner_toE3]

lemma chord_eq_norm_toE3 (a c : X) : chord a c = ‖toE3 a - toE3 c‖ := by
  unfold chord
  have h1 : ‖toE3 a - toE3 c‖ ^ 2 = ∑ i, (a i - c i) ^ 2 := by
    rw [show toE3 a - toE3 c = toE3 (a - c) by rfl, norm_sq_toE3, dot]
    congr 1; ext i; simp [sq]
  rw [← h1, Real.sqrt_sq (norm_nonneg _)]

def e3E : E3 := toE3 e3

lemma exists_orth_map {x : X} (hx : sphere x) :
    ∃ U : E3 ≃ₗᵢ[ℝ] E3, U e3E = toE3 x := by
  have hnx : ‖toE3 x‖ = 1 := by
    have : ‖toE3 x‖ ^ 2 = 1 := by rw [norm_sq_toE3]; exact hx
    nlinarith [norm_nonneg (toE3 x)]
  let v : Fin 3 → E3 := fun _ => toE3 x
  have hv : Orthonormal ℝ (({(2 : Fin 3)} : Set (Fin 3)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have : i = j := Subtype.ext (i.2.trans j.2.symm)
    subst this; simp [v, hnx]
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp [E3])
  let stdB : OrthonormalBasis (Fin 3) ℝ E3 := EuclideanSpace.basisFun (Fin 3) ℝ
  refine ⟨stdB.repr.trans B.repr.symm, ?_⟩
  have he3 : e3E = stdB 2 := by
    ext i; fin_cases i <;> simp [e3E, toE3, e3, stdB, EuclideanSpace.basisFun_apply]
  rw [he3]
  have : stdB.repr (stdB 2) = EuclideanSpace.single 2 1 := stdB.repr_self 2
  simp [this, B.repr_symm_single, hB 2 (Set.mem_singleton 2), v]

def sphDom : Set (Fin 3 → ℝ) :=
  {q | q 0 ∈ Ioo (0 : ℝ) 1 ∧ q 1 ∈ Ioo (-1 : ℝ) 1 ∧ q 2 ∈ Ioo (-Real.pi) Real.pi}

lemma measurableSet_sphDom : MeasurableSet sphDom := by
  unfold sphDom
  have m0 : MeasurableSet {q : Fin 3 → ℝ | q 0 ∈ Ioo (0 : ℝ) 1} :=
    measurableSet_Ioo.preimage (measurable_pi_apply 0)
  have m1 : MeasurableSet {q : Fin 3 → ℝ | q 1 ∈ Ioo (-1 : ℝ) 1} :=
    measurableSet_Ioo.preimage (measurable_pi_apply 1)
  have m2 : MeasurableSet {q : Fin 3 → ℝ | q 2 ∈ Ioo (-Real.pi) Real.pi} :=
    measurableSet_Ioo.preimage (measurable_pi_apply 2)
  exact m0.inter (m1.inter m2)

def sphMap (q : Fin 3 → ℝ) : X :=
  let s := Real.sqrt (1 - q 1 ^ 2)
  ![q 0 * (s * Real.cos (q 2)), q 0 * (s * Real.sin (q 2)), q 0 * q 1]

lemma sphMap_eq_smul_cyl (q : Fin 3 → ℝ) : sphMap q = q 0 • cyl (q 1, q 2) := by
  ext i; fin_cases i <;> simp [sphMap, cyl]

def sphMat (q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r := q 0; let t := q 1; let θ := q 2
  let s := Real.sqrt (1 - t ^ 2)
  !![s * Real.cos θ, -r * t / s * Real.cos θ, -r * s * Real.sin θ;
     s * Real.sin θ, -r * t / s * Real.sin θ,  r * s * Real.cos θ;
     t,               r,                       0]

lemma sphMat_det {q : Fin 3 → ℝ} (ht : |q 1| < 1) :
    (sphMat q).det = -(q 0 ^ 2) := by
  have h1 : 0 < 1 - q 1 ^ 2 := by have := abs_lt.mp ht; nlinarith
  have hs : Real.sqrt (1 - q 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hs2 : Real.sqrt (1 - q 1 ^ 2) ^ 2 = 1 - q 1 ^ 2 := Real.sq_sqrt h1.le
  rw [sphMat, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hcs := Real.cos_sq_add_sin_sq (q 2)
  field_simp [hs]
  rw [hs2]; ring_nf
  have : Real.cos (q 2) ^ 2 + Real.sin (q 2) ^ 2 = 1 := hcs
  nlinarith

lemma hasFDerivAt_sphMap {q : Fin 3 → ℝ} (hq : q ∈ sphDom) :
    HasFDerivAt sphMap ((Matrix.toLin' (sphMat q)).toContinuousLinearMap) q := by
  have h1 : 0 < 1 - q 1 ^ 2 := by nlinarith [hq.2.1.1, hq.2.1.2]
  have hne : 1 - q 1 ^ 2 ≠ 0 := h1.ne'
  have hs_pos : 0 < Real.sqrt (1 - q 1 ^ 2) := Real.sqrt_pos.mpr h1
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hp0 : HasFDerivAt (fun x : Fin 3 → ℝ => x 0) p0 q := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Fin 3 → ℝ => x 1) p1 q := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun x : Fin 3 → ℝ => x 2) p2 q := p2.hasFDerivAt
  have hsub : HasFDerivAt (fun x : Fin 3 → ℝ => 1 - x 1 ^ 2) (-(2 * q 1) • p1) q := by
    have := (hasFDerivAt_const (1 : ℝ) q).sub (hp1.pow 2)
    convert this using 1; ext v; simp
  have hs : HasFDerivAt (fun x : Fin 3 → ℝ => Real.sqrt (1 - x 1 ^ 2))
      ((-q 1 / Real.sqrt (1 - q 1 ^ 2)) • p1) q := by
    have := (Real.hasDerivAt_sqrt hne).comp_hasFDerivAt q hsub
    refine this.congr_fderiv ?_
    ext v; simp; field_simp [hs_pos.ne']
  have hcos : HasFDerivAt (fun x : Fin 3 → ℝ => Real.cos (x 2)) (-Real.sin (q 2) • p2) q := by
    have := (Real.hasDerivAt_cos (q 2)).comp_hasFDerivAt q hp2
    convert this using 1; ext v; simp
  have hsin : HasFDerivAt (fun x : Fin 3 → ℝ => Real.sin (x 2)) (Real.cos (q 2) • p2) q := by
    have := (Real.hasDerivAt_sin (q 2)).comp_hasFDerivAt q hp2
    convert this using 1; ext v; simp
  have hpi : HasFDerivAt (fun x i => sphMap x i)
      (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj i).comp
        (Matrix.toLin' (sphMat q)).toContinuousLinearMap) q := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · refine (hp0.mul (hs.mul hcos)).congr_fderiv ?_
      ext v; simp [Matrix.toLin'_apply, sphMat, dotProduct, Fin.sum_univ_three, p0, p1, p2]; ring
    · refine (hp0.mul (hs.mul hsin)).congr_fderiv ?_
      ext v; simp [Matrix.toLin'_apply, sphMat, dotProduct, Fin.sum_univ_three, p0, p1, p2]; ring
    · refine (hp0.mul hp1).congr_fderiv ?_
      ext v; simp [Matrix.toLin'_apply, sphMat, dotProduct, Fin.sum_univ_three, p0, p1]; ring
  refine hpi.congr_fderiv ?_
  ext v i; simp

lemma sphMap_injOn : InjOn sphMap sphDom := by
  intro q1 h1 q2 h2 heq
  rw [sphMap_eq_smul_cyl, sphMap_eq_smul_cyl] at heq
  have hn1 : q1 0 ^ 2 = dot (q1 0 • cyl (q1 1, q1 2)) (q1 0 • cyl (q1 1, q1 2)) := by
    have hs := cyl_sphere (p := (q1 1, q1 2)) (abs_le.mpr ⟨h1.2.1.1.le, h1.2.1.2.le⟩)
    unfold sphere at hs; simp only [dot, Pi.smul_apply, smul_eq_mul] at hs ⊢
    rw [Fin.sum_univ_three] at hs ⊢; nlinarith
  have hn2 : q2 0 ^ 2 = dot (q2 0 • cyl (q2 1, q2 2)) (q2 0 • cyl (q2 1, q2 2)) := by
    have hs := cyl_sphere (p := (q2 1, q2 2)) (abs_le.mpr ⟨h2.2.1.1.le, h2.2.1.2.le⟩)
    unfold sphere at hs; simp only [dot, Pi.smul_apply, smul_eq_mul] at hs ⊢
    rw [Fin.sum_univ_three] at hs ⊢; nlinarith
  have hr : q1 0 = q2 0 := by
    have : q1 0 ^ 2 = q2 0 ^ 2 := by rw [hn1, hn2, heq]
    nlinarith [h1.1.1, h2.1.1]
  have hc : cyl (q1 1, q1 2) = cyl (q2 1, q2 2) := smul_right_injective X h1.1.1.ne' (hr ▸ heq)
  have ht : q1 1 = q2 1 := by simpa [cyl] using congrFun hc 2
  have hs_pos : 0 < Real.sqrt (1 - q2 1 ^ 2) := Real.sqrt_pos.mpr (by nlinarith [h2.2.1.1, h2.2.1.2])
  have hcos : Real.cos (q1 2) = Real.cos (q2 2) := by
    have := congrFun hc 0; simp only [cyl, ht, Matrix.cons_val_zero] at this
    exact mul_left_cancel₀ hs_pos.ne' this
  have hsin : Real.sin (q1 2) = Real.sin (q2 2) := by
    have := congrFun hc 1; simp only [cyl, ht, Matrix.cons_val_one] at this
    exact mul_left_cancel₀ hs_pos.ne' this
  have hθ : q1 2 = q2 2 := by
    have hexp : Complex.exp ((q1 2 : ℂ) * Complex.I) = Complex.exp ((q2 2 : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_sin, hcos, hsin]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    have him := congrArg Complex.im hk
    simp [Complex.mul_im] at him
    have hk0 : k = 0 := by
      by_contra hne
      have h1' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h2' : |q1 2 - q2 2| < 2 * Real.pi := by
        rw [abs_lt]; constructor <;> linarith [h1.2.2.1, h1.2.2.2, h2.2.2.1, h2.2.2.2]
      have : |q1 2 - q2 2| = |(k : ℝ)| * (2 * Real.pi) := by
        rw [show q1 2 - q2 2 = (k : ℝ) * (2 * Real.pi) by linarith, abs_mul,
          abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    subst hk0; simp at him; linarith
  ext i; fin_cases i <;> assumption

def unitBallX : Set X := {w : X | dot w w < 1}

lemma sphMap_image_ae :
    sphMap '' sphDom =ᵐ[volume] unitBallX := by
  have hsub : sphMap '' sphDom ⊆ unitBallX := by
    rintro _ ⟨q, hq, rfl⟩
    rw [sphMap_eq_smul_cyl]
    have hs := cyl_sphere (p := (q 1, q 2)) (abs_le.mpr ⟨hq.2.1.1.le, hq.2.1.2.le⟩)
    change dot (q 0 • cyl (q 1, q 2)) (q 0 • cyl (q 1, q 2)) < 1
    unfold sphere at hs; simp only [dot, Pi.smul_apply, smul_eq_mul] at hs ⊢
    rw [Fin.sum_univ_three] at hs ⊢
    have hfac : q 0 * cyl (q 1, q 2) 0 * (q 0 * cyl (q 1, q 2) 0) +
        q 0 * cyl (q 1, q 2) 1 * (q 0 * cyl (q 1, q 2) 1) +
        q 0 * cyl (q 1, q 2) 2 * (q 0 * cyl (q 1, q 2) 2) = q 0 ^ 2 * 1 := by
      calc _ = q 0 ^ 2 * (cyl (q 1, q 2) 0 * cyl (q 1, q 2) 0 +
            cyl (q 1, q 2) 1 * cyl (q 1, q 2) 1 +
            cyl (q 1, q 2) 2 * cyl (q 1, q 2) 2) := by ring
        _ = q 0 ^ 2 * 1 := by rw [hs]
    rw [hfac, mul_one]; nlinarith [hq.1.1, hq.1.2]
  have hcov : unitBallX \ (sphMap '' sphDom) ⊆ {w : X | w 1 = 0} := by
    intro w ⟨hw, hnot⟩
    by_contra hy
    apply hnot
    let r := Real.sqrt (dot w w)
    have hdot_pos : 0 < dot w w := by
      have h1 : w 1 ^ 2 ≤ dot w w := by
        unfold dot; rw [Fin.sum_univ_three]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 2)]
      nlinarith [sq_pos_of_ne_zero hy]
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hdot_pos
    have hr_lt : r < 1 := Real.sqrt_lt' one_pos |>.mpr (by change dot w w < 1 at hw; linarith)
    let t := w 2 / r
    have hxy_pos : 0 < w 0 ^ 2 + w 1 ^ 2 := by nlinarith [sq_pos_of_ne_zero hy]
    have ht_sq : t ^ 2 < 1 := by
      have hr2 : r ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
        rw [Real.sq_sqrt hdot_pos.le]; unfold dot; rw [Fin.sum_univ_three]; ring
      rw [div_pow, div_lt_one (sq_pos_of_pos hr_pos)]; linarith
    have ht_mem : t ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (by nlinarith [sq_abs t])
    let ρ := Real.sqrt (w 0 ^ 2 + w 1 ^ 2)
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hxy_pos
    have hρ_eq : r * Real.sqrt (1 - t ^ 2) = ρ := by
      have hr2 : r ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
        rw [Real.sq_sqrt hdot_pos.le]; unfold dot; rw [Fin.sum_univ_three]; ring
      have : r ^ 2 * (1 - t ^ 2) = w 0 ^ 2 + w 1 ^ 2 := by
        rw [show t = w 2 / r from rfl]; field_simp [hr_pos.ne']; linarith
      rw [← Real.sqrt_sq hr_pos.le, ← Real.sqrt_mul (sq_nonneg r), this]
    let z : ℂ := ⟨w 0, w 1⟩
    have hz_norm : ‖z‖ = ρ := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [z, ρ, sq]
    let θ := Complex.arg z
    have hθ_ne_pi : θ ≠ Real.pi := by
      intro hpi; have := Complex.arg_eq_pi_iff.mp hpi; exact hy this.2
    have hθ_mem : θ ∈ Ioo (-Real.pi) Real.pi :=
      ⟨Complex.neg_pi_lt_arg z, lt_of_le_of_ne (Complex.arg_le_pi z) hθ_ne_pi⟩
    have hcos : ρ * Real.cos θ = w 0 := by
      rw [← hz_norm, Complex.norm_mul_cos_arg]
    have hsin : ρ * Real.sin θ = w 1 := by
      rw [← hz_norm, Complex.norm_mul_sin_arg]
    refine ⟨![r, t, θ], ⟨⟨hr_pos, hr_lt⟩, ht_mem, hθ_mem⟩, ?_⟩
    ext i; fin_cases i
    · simp [sphMap, ← mul_assoc, hρ_eq, hcos]
    · simp [sphMap, ← mul_assoc, hρ_eq, hsin]
    · change r * t = w 2; dsimp only [t]; exact mul_div_cancel₀ _ hr_pos.ne'
  have hzero : volume ({w : X | w 1 = 0}) = 0 := by
    have hsub' : ({w : X | w 1 = 0}) =
        Set.pi Set.univ (fun i : Fin 3 => if i = 1 then ({0} : Set ℝ) else Set.univ) := by
      ext w; simp [Set.mem_pi]
    rw [hsub', volume_pi, Measure.pi_pi]
    simp [Fin.prod_univ_three]
  exact (ae_eq_set.mpr ⟨measure_mono_null hcov hzero,
    by rw [sdiff_eq_empty.mpr hsub, measure_empty]⟩).symm

lemma lintegral_s2Prob_eq_ball {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂s2Prob = (ENNReal.ofReal (4 * Real.pi / 3))⁻¹ *
      ∫⁻ w in unitBallX, f ((Real.sqrt (dot w w))⁻¹ • w) := by
  have hmap : ∫⁻ w in unitBallX, f ((Real.sqrt (dot w w))⁻¹ • w) =
      ∫⁻ q in sphDom, ENNReal.ofReal (q 0 ^ 2) * f (cyl (q 1, q 2)) := by
    rw [← setLIntegral_congr sphMap_image_ae]
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_sphDom
      (fun q hq => (hasFDerivAt_sphMap hq).hasFDerivWithinAt) sphMap_injOn]
    refine setLIntegral_congr_fun measurableSet_sphDom fun q hq => ?_
    have hdet : |(Matrix.toLin' (sphMat q)).toContinuousLinearMap.det| = q 0 ^ 2 := by
      have : (Matrix.toLin' (sphMat q)).toContinuousLinearMap.det = (sphMat q).det := by
        exact LinearMap.det_toLin' (sphMat q)
      rw [this, sphMat_det (abs_lt.mpr ⟨hq.2.1.1, hq.2.1.2⟩), abs_neg, abs_of_nonneg (sq_nonneg _)]
    rw [hdet]
    congr 2
    rw [sphMap_eq_smul_cyl]
    have hs := cyl_sphere (p := (q 1, q 2)) (abs_le.mpr ⟨hq.2.1.1.le, hq.2.1.2.le⟩)
    have hdot : dot (q 0 • cyl (q 1, q 2)) (q 0 • cyl (q 1, q 2)) = q 0 ^ 2 := by
      unfold sphere at hs; simp only [dot, Pi.smul_apply, smul_eq_mul] at hs ⊢
      rw [Fin.sum_univ_three] at hs ⊢
      calc _ = q 0 ^ 2 * (cyl (q 1, q 2) 0 * cyl (q 1, q 2) 0 +
            cyl (q 1, q 2) 1 * cyl (q 1, q 2) 1 +
            cyl (q 1, q 2) 2 * cyl (q 1, q 2) 2) := by ring
        _ = q 0 ^ 2 := by rw [hs, mul_one]
    rw [hdot, Real.sqrt_sq hq.1.1.le, smul_smul, inv_mul_cancel₀ hq.1.1.ne', one_smul]
  rw [hmap]
  -- Split Fin 3 → ℝ into ℝ × (ℝ × ℝ) preserving volume
  let e1 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let e2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  let e3 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hpe3 : MeasurePreserving e3 volume volume := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  let mp : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
            (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e3)))) volume volume :=
    e1.trans ((MeasurePreserving.id volume).prod (e2.trans ((MeasurePreserving.id volume).prod hpe3)))
  have hprod : ∫⁻ q in sphDom, ENNReal.ofReal (q 0 ^ 2) * f (cyl (q 1, q 2)) =
      (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2)) *
        ∫⁻ p in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, f (cyl p) := by
    let φ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
          (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e3)))
    have hinv : ∀ u : ℝ × ℝ × ℝ, φ.symm u 0 = u.1 ∧ φ.symm u 1 = u.2.1 ∧ φ.symm u 2 = u.2.2 := by
      intro ⟨r, t, θ⟩
      refine ⟨rfl, ?_, ?_⟩
      · exact congrFun (rfl : (Fin.cons r (Fin.cons t (fun _ : Fin 1 => θ)) : Fin 3 → ℝ) = _) 1
      · exact congrFun (rfl : (Fin.cons r (Fin.cons t (fun _ : Fin 1 => θ)) : Fin 3 → ℝ) = _) 2
    have hpre : φ.symm ⁻¹' sphDom = Ioo (0 : ℝ) 1 ×ˢ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
      ext u; simp [sphDom, (hinv u).1, (hinv u).2.1, (hinv u).2.2]
    rw [← mp.symm.setLIntegral_comp_preimage_emb φ.symm.measurableEmbedding]
    rw [hpre]
    have hcongr : ∀ u : ℝ × ℝ × ℝ,
        ENNReal.ofReal ((φ.symm u 0) ^ 2) * f (cyl (φ.symm u 1, φ.symm u 2)) =
          ENNReal.ofReal (u.1 ^ 2) * f (cyl u.2) := by
      intro u; rw [(hinv u).1, (hinv u).2.1, (hinv u).2.2]
    have hstep : ∫⁻ u in Ioo (0 : ℝ) 1 ×ˢ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi),
          ENNReal.ofReal ((φ.symm u 0) ^ 2) * f (cyl (φ.symm u 1, φ.symm u 2)) =
        ∫⁻ u in Ioo (0 : ℝ) 1 ×ˢ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi),
          ENNReal.ofReal (u.1 ^ 2) * f (cyl u.2) :=
      setLIntegral_congr_fun (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
        fun u _ => hcongr u
    rw [hstep]
    rw [← lintegral_indicator (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))]
    rw [Measure.volume_eq_prod, lintegral_prod]
    · have hind : ∀ r : ℝ,
          ∫⁻ p : ℝ × ℝ, (Ioo (0 : ℝ) 1 ×ˢ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi)).indicator
            (fun u => ENNReal.ofReal (u.1 ^ 2) * f (cyl u.2)) (r, p) =
          (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal (r ^ 2)) r *
            ∫⁻ p in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, f (cyl p) := by
        intro r
        by_cases hr : r ∈ Ioo (0 : ℝ) 1
        · simp only [indicator_of_mem hr]
          rw [← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
          have hmeas_ind : Measurable (fun p : ℝ × ℝ =>
              (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi).indicator (fun p => f (cyl p)) p) :=
            (hf.comp cyl_measurable).indicator (measurableSet_Ioo.prod measurableSet_Ioo)
          rw [← lintegral_const_mul (ENNReal.ofReal (r ^ 2)) hmeas_ind]
          congr 1; ext p
          by_cases hp : p ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi <;> simp [hr, hp]
        · simp [hr]
      simp_rw [hind]
      have hm_r : Measurable (fun r : ℝ => (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal (r ^ 2)) r) :=
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).indicator measurableSet_Ioo
      rw [lintegral_mul_const _ hm_r, lintegral_indicator measurableSet_Ioo]
    · exact ((ENNReal.measurable_ofReal.comp (measurable_fst.pow_const 2)).mul
        (hf.comp (cyl_measurable.comp measurable_snd))).indicator
        (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)) |>.aemeasurable
  have hr_int : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) = ENNReal.ofReal (1 / 3 : ℝ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (((continuous_pow 2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
      (ae_of_all _ fun _ => sq_nonneg _)]
    congr 1
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [integral_pow]; norm_num
  rw [hprod, hr_int, ← mul_assoc]
  have hcancel : (ENNReal.ofReal (4 * Real.pi / 3))⁻¹ * ENNReal.ofReal (1 / 3 : ℝ) =
      (ENNReal.ofReal (4 * Real.pi))⁻¹ := by
    rw [show (4 * Real.pi / 3 : ℝ) = (1 / 3) * (4 * Real.pi) by ring,
      ENNReal.ofReal_mul (by norm_num), ENNReal.mul_inv (Or.inl (by positivity))
        (Or.inl ENNReal.ofReal_ne_top)]
    rw [mul_comm (ENNReal.ofReal (1 / 3))⁻¹, mul_assoc,
      ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, mul_one]
  rw [hcancel]
  unfold s2Prob
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hf cyl_measurable]

lemma s2Prob_map_orth (U : E3 ≃ₗᵢ[ℝ] E3) :
    Measure.map (fun y => ofE3 (U (toE3 y))) s2Prob = s2Prob := by
  let g : X → X := fun y => ofE3 (U (toE3 y))
  let eLp : X ≃ᵐ E3 := MeasurableEquiv.toLp 2 X
  have hg_meas : Measurable g :=
    eLp.symm.measurable.comp (U.continuous.measurable.comp eLp.measurable)
  ext A hA
  rw [Measure.map_apply hg_meas hA]
  have h1 := lintegral_s2Prob_eq_ball (f := A.indicator 1) (measurable_const.indicator hA)
  have h2 := lintegral_s2Prob_eq_ball (f := (g ⁻¹' A).indicator 1)
    (measurable_const.indicator (hg_meas hA))
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one (hg_meas hA), h1, h2]
  congr 1
  have hmp : MeasurePreserving g volume volume := by
    have h1 := PiLp.volume_preserving_toLp (Fin 3)
    have h2 : MeasurePreserving U volume volume := U.measurePreserving
    have h3 := PiLp.volume_preserving_ofLp (Fin 3)
    exact h3.comp (h2.comp h1)
  have hpre : g ⁻¹' unitBallX = unitBallX := by
    ext w
    change dot (g w) (g w) < 1 ↔ dot w w < 1
    rw [← norm_sq_toE3 (g w), ← norm_sq_toE3 w]
    change ‖U (toE3 w)‖ ^ 2 < 1 ↔ ‖toE3 w‖ ^ 2 < 1
    rw [U.norm_map]
  have hdot : ∀ w : X, dot (g w) (g w) = dot w w := by
    intro w
    rw [← norm_sq_toE3 (g w), ← norm_sq_toE3 w]
    change ‖U (toE3 w)‖ ^ 2 = ‖toE3 w‖ ^ 2
    rw [U.norm_map]
  have hcomm : ∀ w : X, (Real.sqrt (dot (g w) (g w)))⁻¹ • g w = g ((Real.sqrt (dot w w))⁻¹ • w) := by
    intro w; rw [hdot w]
    apply (WithLp.equiv 2 X).symm.injective
    change (Real.sqrt (dot w w))⁻¹ • U (toE3 w) = U ((Real.sqrt (dot w w))⁻¹ • toE3 w)
    rw [map_smul]
  have hres := hmp.setLIntegral_comp_preimage_emb
    (eLp.symm.measurableEmbedding.comp
      (U.toHomeomorph.measurableEmbedding.comp eLp.measurableEmbedding))
    (fun w => A.indicator 1 ((Real.sqrt (dot w w))⁻¹ • w)) unitBallX
  rw [hpre] at hres
  rw [← hres]
  refine setLIntegral_congr_fun
    (measurableSet_lt (by unfold dot; fun_prop) measurable_const) fun w _ => ?_
  simp only [hcomm w]
  by_cases hw : g ((Real.sqrt (dot w w))⁻¹ • w) ∈ A <;> simp [hw]

lemma integral_s2Prob_dot {x : X} (hx : sphere x) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∃ C, ∀ t ∈ Icc (-1 : ℝ) 1, |f t| ≤ C) :
    ∫ y, f (dot x y) ∂s2Prob = (1 / 2 : ℝ) * ∫ t in Ioo (-1 : ℝ) 1, f t := by
  obtain ⟨U, hU⟩ := exists_orth_map hx
  let g : X → X := fun y => ofE3 (U (toE3 y))
  let eLp : X ≃ᵐ E3 := MeasurableEquiv.toLp 2 X
  have hg_meas : Measurable g :=
    eLp.symm.measurable.comp (U.continuous.measurable.comp eLp.measurable)
  have hmap := s2Prob_map_orth U
  have hrot : ∫ y, f (dot x y) ∂s2Prob = ∫ y, f (dot e3 y) ∂s2Prob := by
    conv_lhs => rw [← hmap]
    rw [integral_map (f := fun y => f (dot x y)) hg_meas.aemeasurable
      (hf.comp (by unfold dot; fun_prop : Measurable fun y => dot x y)).aestronglyMeasurable]
    congr 1; ext y; congr 1
    rw [← inner_toE3 x (g y), ← hU, ← inner_toE3 e3 y]
    exact U.inner_map_map e3E (toE3 y)
  rw [hrot, integral_s2Prob (f := fun y => f (dot e3 y))
    (hf.comp (by unfold dot; fun_prop : Measurable fun y => dot e3 y)).aestronglyMeasurable]
  have hdot : ∀ p : ℝ × ℝ, dot e3 (cyl p) = p.1 := by
    intro p; unfold dot e3 cyl; simp [Fin.sum_univ_three]
  simp_rw [hdot, smul_eq_mul]
  obtain ⟨C, hC⟩ := hb
  have hint : IntegrableOn (fun p : ℝ × ℝ => f p.1) (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
    refine (integrableOn_const (by rw [vol_cyl_dom]; exact ENNReal.ofReal_ne_top)).mono'
      (hf.comp measurable_fst).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    exact hC p.1 ⟨hp.1.1.le, hp.1.2.le⟩
  have hint' : Integrable (fun p : ℝ × ℝ => f p.1)
      ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.integral_prod _ hint']
  simp_rw [setIntegral_const, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi), smul_eq_mul]
  rw [integral_const_mul]
  field_simp [Real.pi_ne_zero]; ring

private lemma intervalIntegral_exp_linear {a : ℝ} (ha : 0 < a) :
    ∫ t in (-1 : ℝ)..1, Real.exp (-a * (1 - t)) = (1 - Real.exp (-2 * a)) / a := by
  have hcont : Continuous (fun t : ℝ => Real.exp (-a * (1 - t))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hderiv : ∀ t ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t => Real.exp (-a * (1 - t)) / a) (Real.exp (-a * (1 - t))) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => -a * (1 - t)) a t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul (-a)).congr_deriv (by ring)
    exact (h1.exp.div_const a).congr_deriv (mul_div_cancel_right₀ _ ha.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  rw [show -a * (1 - 1) = 0 by ring, Real.exp_zero, show -a * (1 - -1) = -2 * a by ring]
  ring

lemma s2Prob_exp_integral {x : X} (hx : sphere x) {n : ℕ} {v : ℝ} (hv : 0 < v) (hn : 0 < n) :
    ∫ y, Real.exp (-v * (H n * chord x y) ^ 2) ∂s2Prob =
      (1 - Real.exp (-4 * H n ^ 2 * v)) / (4 * H n ^ 2 * v) := by
  have hH : 0 < H n := H_pos hn
  have ha : 0 < 2 * H n ^ 2 * v := by positivity
  have heq : ∀ᵐ y ∂s2Prob,
      Real.exp (-v * (H n * chord x y) ^ 2) =
        Real.exp (-(2 * H n ^ 2 * v) * (1 - dot x y)) := by
    filter_upwards [s2Prob_ae_sphere] with y hy
    congr 1; rw [mul_pow, chord_sq_sphere hx hy]; ring
  rw [integral_congr_ae heq]
  have hcont : Continuous (fun t : ℝ => Real.exp (-(2 * H n ^ 2 * v) * (1 - t))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  rw [integral_s2Prob_dot hx (f := fun t => Real.exp (-(2 * H n ^ 2 * v) * (1 - t))) hcont.measurable
    ⟨1, fun t ht => by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith [ht.2]⟩]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [intervalIntegral_exp_linear ha,
    show -2 * (2 * H n ^ 2 * v) = -4 * H n ^ 2 * v by ring]
  field_simp [ha.ne']; ring

/-! ### 3. Positive definiteness of Gaussian kernel on S^2 (LB2) -/

private lemma continuous_sum_aux {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hc : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hc]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_aux {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hc : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hc]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma prod_le_one_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    nlinarith

private lemma continuous_dot_pow (z : X) (k : ℕ) : Continuous (fun y : X => (dot z y) ^ k) :=
  (continuous_sum_aux Finset.univ (fun (i : Fin 3) (y : X) => z i * y i) fun i _ =>
    continuous_const.mul (continuous_apply i)).pow k

private lemma abs_dot_le_one {a c : X} (ha : sphere a) (hc : sphere c) : |dot a c| ≤ 1 := by
  rw [← inner_toE3 a c]
  have := abs_real_inner_le_norm (toE3 a) (toE3 c)
  have ha1 : ‖toE3 a‖ = 1 := by
    have := norm_sq_toE3 a; rw [ha] at this; nlinarith [norm_nonneg (toE3 a)]
  have hc1 : ‖toE3 c‖ = 1 := by
    have := norm_sq_toE3 c; rw [hc] at this; nlinarith [norm_nonneg (toE3 c)]
  simpa [ha1, hc1] using this

private lemma integral_dot_pow_eq_e3 {z : X} (hz : sphere z) (k : ℕ) :
    ∫ y, (dot z y) ^ k ∂s2Prob = ∫ y, (dot e3 y) ^ k ∂s2Prob := by
  obtain ⟨U, hU⟩ := exists_orth_map hz
  let eLp : X ≃ᵐ E3 := MeasurableEquiv.toLp 2 X
  let g : X → X := fun y => ofE3 (U (toE3 y))
  have hg_meas : Measurable g :=
    eLp.symm.measurable.comp (U.continuous.measurable.comp eLp.measurable)
  conv_lhs => rw [← s2Prob_map_orth U]
  rw [integral_map (φ := g) (f := fun y => (dot z y) ^ k)
    hg_meas.aemeasurable (continuous_dot_pow z k).aestronglyMeasurable]
  congr 1; ext y; congr 1
  rw [← inner_toE3 z (g y), ← hU, ← inner_toE3 e3 y]
  exact U.inner_map_map e3E (toE3 y)

private lemma abs_integral_dot_pow_le_one {z : X} (hz : sphere z) (k : ℕ) :
    |∫ y, (dot z y) ^ k ∂s2Prob| ≤ 1 := by
  have := isProbabilityMeasure_s2Prob
  calc |∫ y, (dot z y) ^ k ∂s2Prob|
      ≤ ∫ y, |(dot z y) ^ k| ∂s2Prob := abs_integral_le_integral_abs
    _ ≤ ∫ _, (1 : ℝ) ∂s2Prob := integral_mono_ae
        (Integrable.of_bound (continuous_dot_pow z k).abs.aestronglyMeasurable 1 (by
          filter_upwards [s2Prob_ae_sphere] with y hy
          rw [Real.norm_eq_abs, abs_abs, abs_pow]
          exact pow_le_one₀ (abs_nonneg _) (abs_dot_le_one hz hy)))
        (integrable_const _) (by
          filter_upwards [s2Prob_ae_sphere] with y hy
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_dot_le_one hz hy))
    _ = 1 := by simp [Measure.real]

private lemma exp_neg_t_add_mul (t u : ℝ) :
    Real.exp (-t + t * u) = Real.exp (-t) * ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * u ^ k := by
  rw [Real.exp_add]; congr 1
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine tsum_congr fun k => ?_
  rw [mul_pow]; ring

private lemma summable_exp_term {t c : ℝ} (ht : 0 ≤ t) (hc : |c| ≤ 1) :
    Summable (fun k : ℕ => t ^ k / (k.factorial : ℝ) * c ^ k) := by
  refine (Real.summable_pow_div_factorial t).of_norm_bounded fun k => ?_
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hc) (by positivity)

private lemma dot_pow_mom_nn {n : ℕ} (x : Fin n → X) (k : ℕ) :
    0 ≤ (∑ i, ∑ j, (dot (x i) (x j)) ^ k)
      - 2 * (n : ℝ) * (∑ i, ∫ y, (dot (x i) y) ^ k ∂s2Prob)
      + (n : ℝ) ^ 2 * (∫ z, ∫ y, (dot z y) ^ k ∂s2Prob ∂s2Prob) := by
  have hexpand : ∀ a c : X, (dot a c) ^ k = ∑ idx : Fin k → Fin 3, (∏ m, a (idx m)) * (∏ m, c (idx m)) := by
    intro a c; unfold dot; rw [Fintype.sum_pow]; congr 1; ext idx; exact Finset.prod_mul_distrib
  let mom : (Fin k → Fin 3) → ℝ := fun idx =>
    (∑ i, ∏ m, x i (idx m)) - (n : ℝ) * ∫ y, (∏ m, y (idx m)) ∂s2Prob
  have := isProbabilityMeasure_s2Prob
  have hint_mon : ∀ idx : Fin k → Fin 3, Integrable (fun y => ∏ m, y (idx m)) s2Prob := by
    intro idx
    have hc : Continuous (fun y : X => ∏ m, y (idx m)) :=
      continuous_prod_aux Finset.univ (fun (m : Fin k) (y : X) => y (idx m)) fun m _ => continuous_apply (idx m)
    refine Integrable.of_bound hc.aestronglyMeasurable 1 ?_
    filter_upwards [s2Prob_ae_sphere] with y hy
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact prod_le_one_aux Finset.univ (fun m => |y (idx m)|) (fun m _ => abs_nonneg _) fun m _ => by
      have h1 : y (idx m) ^ 2 ≤ dot y y := by
        unfold dot
        exact (Finset.single_le_sum (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ _)).trans_eq'
          (by ring)
      have h2 : |y (idx m)| ^ 2 ≤ 1 := by rw [sq_abs]; unfold sphere at hy; linarith
      nlinarith [abs_nonneg (y (idx m))]
  have h1 : ∑ i, ∑ j, (dot (x i) (x j)) ^ k =
      ∑ idx : Fin k → Fin 3, (∑ i, ∏ m, x i (idx m)) ^ 2 := by
    simp_rw [hexpand]; rw [Finset.sum_comm]
    calc ∑ j, ∑ i, ∑ idx : Fin k → Fin 3, (∏ m, x i (idx m)) * (∏ m, x j (idx m))
        = ∑ j, ∑ idx : Fin k → Fin 3, (∑ i, ∏ m, x i (idx m)) * (∏ m, x j (idx m)) := by
          congr 1; ext j; rw [Finset.sum_comm]; congr 1; ext idx; rw [← Finset.sum_mul]
      _ = ∑ idx : Fin k → Fin 3, (∑ i, ∏ m, x i (idx m)) * (∑ j, ∏ m, x j (idx m)) := by
          rw [Finset.sum_comm]; congr 1; ext idx; rw [← Finset.mul_sum]
      _ = ∑ idx : Fin k → Fin 3, (∑ i, ∏ m, x i (idx m)) ^ 2 := by
          congr 1; ext idx; ring
  have h2 : ∑ i, ∫ y, (dot (x i) y) ^ k ∂s2Prob =
      ∑ idx : Fin k → Fin 3, (∑ i, ∏ m, x i (idx m)) * (∫ y, (∏ m, y (idx m)) ∂s2Prob) := by
    have hi : ∀ i, ∫ y, (dot (x i) y) ^ k ∂s2Prob =
        ∑ idx : Fin k → Fin 3, (∏ m, x i (idx m)) * ∫ y, (∏ m, y (idx m)) ∂s2Prob := by
      intro i; simp_rw [hexpand]
      rw [integral_finsetSum _ fun idx _ => (hint_mon idx).const_mul _]
      congr 1; ext idx; exact integral_const_mul _ _
    simp_rw [hi]; rw [Finset.sum_comm]; congr 1; ext idx; rw [← Finset.sum_mul]
  have h3 : ∫ z, ∫ y, (dot z y) ^ k ∂s2Prob ∂s2Prob =
      ∑ idx : Fin k → Fin 3, (∫ y, (∏ m, y (idx m)) ∂s2Prob) ^ 2 := by
    have hz : ∀ z, ∫ y, (dot z y) ^ k ∂s2Prob =
        ∑ idx : Fin k → Fin 3, (∏ m, z (idx m)) * ∫ y, (∏ m, y (idx m)) ∂s2Prob := by
      intro z; simp_rw [hexpand]
      rw [integral_finsetSum _ fun idx _ => (hint_mon idx).const_mul _]
      congr 1; ext idx; exact integral_const_mul _ _
    simp_rw [hz]
    rw [integral_finsetSum _ fun idx _ => (hint_mon idx).mul_const _]
    congr 1; ext idx; rw [integral_mul_const, sq]
  rw [h1, h2, h3]
  have hsum_eq :
      (∑ idx : Fin k → Fin 3, (∑ i, ∏ m, x i (idx m)) ^ 2)
      - 2 * (n : ℝ) * (∑ idx : Fin k → Fin 3, (∑ i, ∏ m, x i (idx m)) * (∫ y, (∏ m, y (idx m)) ∂s2Prob))
      + (n : ℝ) ^ 2 * (∑ idx : Fin k → Fin 3, (∫ y, (∏ m, y (idx m)) ∂s2Prob) ^ 2) =
      ∑ idx : Fin k → Fin 3, (mom idx) ^ 2 := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1; ext idx; dsimp only [mom]; ring
  rw [hsum_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma gauss_pd {n : ℕ} {x : Fin n → X} (hsph : ∀ i, sphere (x i)) {v : ℝ} (hv : 0 < v) :
    Mcont n v ≤ Gsum x v := by
  by_cases hn : n = 0
  · subst hn; simp [Mcont, Gsum]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  set t : ℝ := 2 * H n ^ 2 * v with ht_def
  have ht : 0 < t := by have := H_pos hn_pos; positivity
  set α : ℝ := (n : ℝ) with hα_def
  have := isProbabilityMeasure_s2Prob
  have hconst_int : ∀ i, ∫ y, Real.exp (-v * (H n * chord (x i) y) ^ 2) ∂s2Prob =
      (1 - Real.exp (-4 * H n ^ 2 * v)) / (4 * H n ^ 2 * v) := fun i =>
    s2Prob_exp_integral (hsph i) hv hn_pos
  have hMeq : Mcont n v = α ^ 2 * ((1 - Real.exp (-4 * H n ^ 2 * v)) / (4 * H n ^ 2 * v)) := by
    unfold Mcont
    have h4 := four_pi_H_sq n
    have hden : (n : ℝ) * Real.pi / (b * v) = (n : ℝ) ^ 2 / (4 * H n ^ 2 * v) := by
      have hne1 : b * v ≠ 0 := mul_ne_zero b_pos.ne' hv.ne'
      have hne2 : 4 * H n ^ 2 * v ≠ 0 := by have := H_pos hn_pos; positivity
      rw [div_eq_div_iff hne1 hne2]
      calc (n : ℝ) * Real.pi * (4 * H n ^ 2 * v)
          = (n : ℝ) * v * (4 * Real.pi * H n ^ 2) := by ring
        _ = (n : ℝ) * v * (b * (n : ℝ)) := by rw [h4]
        _ = (n : ℝ) ^ 2 * (b * v) := by ring
    rw [hden, hα_def]; ring
  have hswap : ∀ {z : X}, sphere z →
      ∫ y, Real.exp (-v * (H n * chord z y) ^ 2) ∂s2Prob =
        Real.exp (-t) * ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * ∫ y, (dot z y) ^ k ∂s2Prob := by
    intro z hz
    have hpw : ∀ᵐ y ∂s2Prob,
        Real.exp (-v * (H n * chord z y) ^ 2) =
          Real.exp (-t) * ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * (dot z y) ^ k := by
      filter_upwards [s2Prob_ae_sphere] with y hy
      rw [show -v * (H n * chord z y) ^ 2 = -t + t * dot z y by
        rw [mul_pow, chord_sq_sphere hz hy, ht_def]; ring]
      exact exp_neg_t_add_mul t (dot z y)
    rw [integral_congr_ae hpw, integral_const_mul]; congr 1
    rw [integral_tsum (fun k => ((continuous_dot_pow z k).const_mul _).aestronglyMeasurable)]
    · congr 1; ext k; exact integral_const_mul _ _
    · refine ne_top_of_le_ne_top (by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (Real.summable_pow_div_factorial t)]
        exact ENNReal.ofReal_ne_top) (tsum_le_tsum fun k => ?_)
      calc ∫⁻ y, ‖t ^ k / (k.factorial : ℝ) * (dot z y) ^ k‖₊ ∂s2Prob
          ≤ ∫⁻ _, ENNReal.ofReal (t ^ k / (k.factorial : ℝ)) ∂s2Prob := by
            refine lintegral_mono_ae ?_
            filter_upwards [s2Prob_ae_sphere] with y hy
            have hle : ‖t ^ k / (k.factorial : ℝ) * (dot z y) ^ k‖ ≤ t ^ k / (k.factorial : ℝ) := by
              rw [norm_mul, norm_pow, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
              simpa using mul_le_mul_of_nonneg_left
                (pow_le_one₀ (abs_nonneg _) (abs_dot_le_one hz hy)) (by positivity)
            rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
            exact_mod_cast hle
        _ = ENNReal.ofReal (t ^ k / (k.factorial : ℝ)) := by simp
  have hG : Gsum x v = Real.exp (-t) * ∑' k : ℕ, t ^ k / (k.factorial : ℝ) *
      (∑ i, ∑ j, (dot (x i) (x j)) ^ k) := by
    unfold Gsum
    have hpt : ∀ i j, Real.exp (-v * (H n * chord (x i) (x j)) ^ 2) =
        Real.exp (-t) * ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * (dot (x i) (x j)) ^ k := by
      intro i j
      rw [show -v * (H n * chord (x i) (x j)) ^ 2 = -t + t * dot (x i) (x j) by
        rw [mul_pow, chord_sq_sphere (hsph i) (hsph j), ht_def]; ring]
      exact exp_neg_t_add_mul t (dot (x i) (x j))
    simp_rw [hpt, ← Finset.mul_sum]; congr 1
    have hss : ∀ i j, Summable (fun k : ℕ => t ^ k / (k.factorial : ℝ) * (dot (x i) (x j)) ^ k) :=
      fun i j => summable_exp_term ht.le (abs_dot_le_one (hsph i) (hsph j))
    have hstep1 : (∑ i : Fin n, ∑ j : Fin n, ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * (dot (x i) (x j)) ^ k) =
        ∑ i : Fin n, ∑' k : ℕ, ∑ j : Fin n, t ^ k / (k.factorial : ℝ) * (dot (x i) (x j)) ^ k :=
      Finset.sum_congr rfl fun i _ => (Summable.tsum_finsetSum (s := Finset.univ) fun j _ => hss i j).symm
    have hstep2 : (∑ i : Fin n, ∑' k : ℕ, ∑ j : Fin n, t ^ k / (k.factorial : ℝ) * (dot (x i) (x j)) ^ k) =
        ∑' k : ℕ, ∑ i : Fin n, ∑ j : Fin n, t ^ k / (k.factorial : ℝ) * (dot (x i) (x j)) ^ k :=
      (Summable.tsum_finsetSum (s := Finset.univ) fun i _ => summable_sum fun j _ => hss i j).symm
    rw [hstep1, hstep2]
    refine tsum_congr fun k => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum Finset.univ _ _).symm
  have hmid : ∑ i, ∫ y, Real.exp (-v * (H n * chord (x i) y) ^ 2) ∂s2Prob =
      Real.exp (-t) * ∑' k : ℕ, t ^ k / (k.factorial : ℝ) *
        (∑ i, ∫ y, (dot (x i) y) ^ k ∂s2Prob) := by
    simp_rw [hswap (hsph _), ← Finset.mul_sum]; congr 1
    have hsi : ∀ i, Summable (fun k : ℕ => t ^ k / (k.factorial : ℝ) * ∫ y, (dot (x i) y) ^ k ∂s2Prob) := by
      intro i
      refine (Real.summable_pow_div_factorial t).of_norm_bounded fun k => ?_
      rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_left (abs_integral_dot_pow_le_one (hsph i) k) (by positivity)
    rw [← Summable.tsum_finsetSum fun i _ => hsi i]
    congr 1; ext k; rw [Finset.mul_sum]
  have hmid_val : ∑ i, ∫ y, Real.exp (-v * (H n * chord (x i) y) ^ 2) ∂s2Prob =
      α * ((1 - Real.exp (-4 * H n ^ 2 * v)) / (4 * H n ^ 2 * v)) := by
    simp_rw [hconst_int]; simp [hα_def]
  have hdouble_eq : ∀ k : ℕ, ∫ z, ∫ y, (dot z y) ^ k ∂s2Prob ∂s2Prob = ∫ y, (dot e3 y) ^ k ∂s2Prob := by
    intro k
    rw [integral_congr_ae (by filter_upwards [s2Prob_ae_sphere] with z hz; exact integral_dot_pow_eq_e3 hz k),
      integral_const]
    simp [Measure.real]
  have hdouble : α ^ 2 * ((1 - Real.exp (-4 * H n ^ 2 * v)) / (4 * H n ^ 2 * v)) =
      Real.exp (-t) * ∑' k : ℕ, t ^ k / (k.factorial : ℝ) *
        (α ^ 2 * ∫ z, ∫ y, (dot z y) ^ k ∂s2Prob ∂s2Prob) := by
    have h1 : ∫ z, ∫ y, Real.exp (-v * (H n * chord z y) ^ 2) ∂s2Prob ∂s2Prob =
        (1 - Real.exp (-4 * H n ^ 2 * v)) / (4 * H n ^ 2 * v) := by
      rw [integral_congr_ae (by filter_upwards [s2Prob_ae_sphere] with z hz; exact s2Prob_exp_integral hz hv hn_pos)]
      simp [Measure.real]
    have heq_s : ∀ᵐ z ∂s2Prob,
        ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * ∫ y, (dot z y) ^ k ∂s2Prob =
          ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * ∫ y, (dot e3 y) ^ k ∂s2Prob := by
      filter_upwards [s2Prob_ae_sphere] with z hz
      exact tsum_congr fun k => by rw [integral_dot_pow_eq_e3 hz k]
    rw [← h1, integral_congr_ae (by filter_upwards [s2Prob_ae_sphere] with z hz; exact hswap hz),
      integral_const_mul, integral_congr_ae heq_s, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [← mul_assoc, mul_comm (α ^ 2), mul_assoc, ← tsum_mul_left]
    congr 1; exact tsum_congr fun k => by rw [hdouble_eq k]; ring
  have h1s : Summable (fun k : ℕ => t ^ k / (k.factorial : ℝ) * (∑ i, ∑ j, (dot (x i) (x j)) ^ k)) := by
    have hss := fun i j => summable_exp_term ht.le (abs_dot_le_one (hsph i) (hsph j))
    exact (summable_sum (s := Finset.univ) fun i _ =>
      summable_sum (s := Finset.univ) fun j _ => hss i j).congr fun k => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum Finset.univ _ _).symm
  have h2s : Summable (fun k : ℕ => t ^ k / (k.factorial : ℝ) * (2 * α * ∑ i, ∫ y, (dot (x i) y) ^ k ∂s2Prob)) := by
    have hsi : ∀ i, Summable (fun k : ℕ => t ^ k / (k.factorial : ℝ) * ∫ y, (dot (x i) y) ^ k ∂s2Prob) := fun i =>
      (Real.summable_pow_div_factorial t).of_norm_bounded fun k => by
        rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
        simpa using mul_le_mul_of_nonneg_left (abs_integral_dot_pow_le_one (hsph i) k) (by positivity)
    exact ((summable_sum fun i _ => hsi i).mul_left (2 * α)).congr fun k => by
      rw [← Finset.mul_sum]; ring
  have h3s : Summable (fun k : ℕ => t ^ k / (k.factorial : ℝ) * (α ^ 2 * ∫ z, ∫ y, (dot z y) ^ k ∂s2Prob ∂s2Prob)) := by
    refine ((Real.summable_pow_div_factorial t).mul_left (α ^ 2)).of_norm_bounded fun k => ?_
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg α),
      Real.norm_eq_abs, hdouble_eq k]
    calc t ^ k / (k.factorial : ℝ) * (α ^ 2 * |∫ y, (dot e3 y) ^ k ∂s2Prob|)
        ≤ t ^ k / (k.factorial : ℝ) * (α ^ 2 * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_integral_dot_pow_le_one sphere_e3 k) (sq_nonneg _)) (by positivity)
      _ = α ^ 2 * (t ^ k / (k.factorial : ℝ)) := by ring
  have htsum_eq : Gsum x v - Mcont n v =
      Real.exp (-t) * ∑' k : ℕ, t ^ k / (k.factorial : ℝ) *
        ((∑ i, ∑ j, (dot (x i) (x j)) ^ k)
          - 2 * α * (∑ i, ∫ y, (dot (x i) y) ^ k ∂s2Prob)
          + α ^ 2 * (∫ z, ∫ y, (dot z y) ^ k ∂s2Prob ∂s2Prob)) := by
    have hG_sub : Gsum x v - Mcont n v =
        Gsum x v - 2 * α * (∑ i, ∫ y, Real.exp (-v * (H n * chord (x i) y) ^ 2) ∂s2Prob)
          + α ^ 2 * ((1 - Real.exp (-4 * H n ^ 2 * v)) / (4 * H n ^ 2 * v)) := by
      rw [hmid_val, hMeq]; ring
    rw [hG_sub, hG, hmid, hdouble]
    have hrw1 : 2 * α * (Real.exp (-t) * ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * ∑ i, ∫ y, (dot (x i) y) ^ k ∂s2Prob) =
        Real.exp (-t) * ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * (2 * α * ∑ i, ∫ y, (dot (x i) y) ^ k ∂s2Prob) := by
      rw [← mul_assoc, mul_comm (2 * α), mul_assoc, ← tsum_mul_left]
      congr 1; exact tsum_congr fun k => by ring
    rw [hrw1, ← mul_sub, ← mul_add, ← h1s.tsum_sub h2s, ← (h1s.sub h2s).tsum_add h3s]
    congr 1; exact tsum_congr fun k => by ring
  have hge : 0 ≤ Gsum x v - Mcont n v := by
    rw [htsum_eq]
    exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun k => mul_nonneg (by positivity) (dot_pow_mom_nn x k))
  linarith

/-! ### 4. Low-parameter integral bound and integrability of `difVal` -/

lemma difVal_integrableOn {n : ℕ} {x : Fin n → X} (hg : good n x) (hn : 0 < n)
    {s : ℝ} (hs1 : -2 < s) (hs2 : s ≤ 2) :
    IntegrableOn (fun v => difVal x v * v ^ (s / 2 - 1)) (Set.Ioi 0) := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioo 0 1 ∪ Set.Ici 1 := by
    ext v; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]; constructor
    · intro h; by_cases h1 : v < 1 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr (le_of_not_gt h1)]
    · rintro (⟨h, _⟩ | h) <;> linarith
  rw [hsplit]
  have hcont : ContinuousOn (fun v => difVal x v * v ^ (s / 2 - 1)) (Set.Ioi 0) := by
    unfold difVal Gsum Mcont
    have hTh : ContinuousOn Theta (Set.Ioi 0) := by
      intro v hv
      have hpos : 0 < v := hv
      have hco : ContinuousOn Theta (Set.Ioi (v / 2)) := by
        refine continuousOn_tsum (u := fun p : ℤ × ℤ => Real.exp (-(v / 2) * ‖latL p‖ ^ 2))
          (fun p => (by fun_prop : Continuous _).continuousOn)
          (summable_latL (half_pos hpos)) fun p w hw => ?_
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖latL p‖, show v / 2 < w from hw])
      exact (hco.continuousAt (Ioi_mem_nhds (half_lt_self hpos))).continuousWithinAt
    refine ContinuousOn.mul ?_ (ContinuousOn.rpow continuousOn_id continuousOn_const
      (fun v hv => Or.inl (ne_of_gt hv)))
    have hGcont : ContinuousOn (fun v : ℝ => ∑ i, ∑ j, Real.exp (-v * (H n * chord (x i) (x j)) ^ 2)) (Set.Ioi 0) :=
      (continuous_sum_aux Finset.univ (fun i v => ∑ j, Real.exp (-v * (H n * chord (x i) (x j)) ^ 2)) fun i _ =>
        continuous_sum_aux Finset.univ (fun j v => Real.exp (-v * (H n * chord (x i) (x j)) ^ 2)) fun j _ =>
          Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn
    have hEcont : ContinuousOn (fun v : ℝ => 1 - Real.exp (-4 * H n ^ 2 * v)) (Set.Ioi 0) :=
      (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    refine ContinuousOn.sub (ContinuousOn.sub hGcont ?_) ?_
    · exact (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        (fun v hv => mul_ne_zero b_pos.ne' (ne_of_gt hv))).mul hEcont
    · exact continuousOn_const.mul (hTh.sub (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        (fun v hv => mul_ne_zero b_pos.ne' (ne_of_gt hv))))
  refine IntegrableOn.union ?_ ?_
  · -- On (0, 1): |G - M| ≤ C v, |Theta - π/(bv)| ≤ C' v^{-1} exp(-6/v) ≤ C'' v
    obtain ⟨Cθ, hCθ, hθbd⟩ := theta_sub_bound
    let A := 4 * H n ^ 2
    have hA : 0 < A := by have := H_pos hn; positivity
    let C1 : ℝ := (n : ℝ) ^ 2 * A + (n : ℝ) * Cθ * 1
    have hbd_GM : ∀ v ∈ Ioo (0 : ℝ) 1, |Gsum x v - Mcont n v| ≤ (n : ℝ) ^ 2 * A * v := by
      intro v hv
      have hnn : 0 ≤ Gsum x v - Mcont n v := sub_nonneg.mpr (gauss_pd hg.1 hv.1)
      rw [abs_of_nonneg hnn]
      have hG_le : Gsum x v ≤ (n : ℝ) ^ 2 := by
        calc Gsum x v ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (H n * chord (x i) (x j)), hv.1])
          _ = (n : ℝ) ^ 2 := by simp [sq]
      have hM_ge : (n : ℝ) ^ 2 * (1 - A * v) ≤ Mcont n v := by
        unfold Mcont
        have h4 := four_pi_H_sq n
        have hrew : (n : ℝ) * Real.pi / (b * v) = (n : ℝ) ^ 2 / (A * v) := by
          have hne1 : b * v ≠ 0 := mul_ne_zero b_pos.ne' hv.1.ne'
          have hne2 : A * v ≠ 0 := mul_ne_zero hA.ne' hv.1.ne'
          rw [div_eq_div_iff hne1 hne2]
          calc (n : ℝ) * Real.pi * (A * v)
              = (n : ℝ) * v * (4 * Real.pi * H n ^ 2) := by dsimp only [A]; ring
            _ = (n : ℝ) * v * (b * (n : ℝ)) := by rw [h4]
            _ = (n : ℝ) ^ 2 * (b * v) := by ring
        rw [hrew]
        have hexp : Real.exp (-(A * v)) ≤ 1 - A * v + (A * v) ^ 2 := by
          have ht : 0 ≤ A * v := mul_nonneg hA.le hv.1.le
          by_cases h1 : A * v ≤ 1
          · have hd : ∀ u : ℝ, 0 ≤ u → 0 ≤ 1 - u + u ^ 2 - Real.exp (-u) := by
              intro u hu
              have hdw_all : ∀ w : ℝ, HasDerivAt (fun w : ℝ => Real.exp (-w) - (1 - w + w ^ 2))
                  (-Real.exp (-w) + 1 - 2 * w) w := fun w =>
                ((hasDerivAt_id w).neg.exp.sub
                  (((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_id w)).add ((hasDerivAt_id w).pow 2))).congr_deriv
                  (by simp only [Pi.neg_apply, id_eq]; ring)
              have hm : AntitoneOn (fun w => Real.exp (-w) - (1 - w + w ^ 2)) (Set.Ici 0) := by
                refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
                  (fun w _ => (hdw_all w).continuousAt.continuousWithinAt)
                  (fun w _ => (hdw_all w).differentiableAt.differentiableWithinAt) ?_
                intro w hw
                rw [interior_Ici] at hw
                rw [(hdw_all w).deriv]
                have hlb : 1 - w ≤ Real.exp (-w) := by linarith [Real.add_one_le_exp (-w)]
                linarith [show 0 < w from hw]
              have := hm (Set.mem_Ici.mpr le_rfl) hu hu
              simp at this; linarith
            linarith [hd (A * v) ht]
          · have hpos : Real.exp (-(A * v)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            nlinarith
        have h1 : 1 - Real.exp (-4 * H n ^ 2 * v) ≥ A * v - (A * v) ^ 2 := by
          rw [show -4 * H n ^ 2 * v = -(A * v) by dsimp only [A]; ring]; linarith
        calc (n : ℝ) ^ 2 * (1 - A * v)
            = (n : ℝ) ^ 2 / (A * v) * (A * v - (A * v) ^ 2) := by field_simp [hA.ne', hv.1.ne']
          _ ≤ (n : ℝ) ^ 2 / (A * v) * (1 - Real.exp (-4 * H n ^ 2 * v)) :=
              mul_le_mul_of_nonneg_left h1 (div_nonneg (sq_nonneg _) (mul_nonneg hA.le hv.1.le))
      linarith
    have hbd_th : ∀ v ∈ Ioo (0 : ℝ) 1, Theta v - Real.pi / (b * v) ≤ Cθ * v := by
      intro v hv
      have h1 := hθbd v hv.1 hv.2.le
      have hexp : Real.exp (-6 / v) ≤ v ^ 2 := by
        have hpos : 0 < 6 / v := div_pos (by norm_num) hv.1
        have hge : 1 + (6 / v) + (6 / v) ^ 2 / 2 ≤ Real.exp (6 / v) := by
          have := Real.sum_le_exp_of_nonneg hpos.le 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have : (6 / v) ^ 2 / 2 ≤ Real.exp (6 / v) := by linarith
        rw [show -6 / v = -(6 / v) by ring, Real.exp_neg]
        calc (Real.exp (6 / v))⁻¹ ≤ ((6 / v) ^ 2 / 2)⁻¹ :=
              inv_anti₀ (by positivity) this
          _ = v ^ 2 / 18 := by field_simp [hv.1.ne']; ring
          _ ≤ v ^ 2 := by nlinarith [sq_nonneg v]
      calc Theta v - Real.pi / (b * v) ≤ Cθ * v⁻¹ * Real.exp (-6 / v) := h1
        _ ≤ Cθ * v⁻¹ * v ^ 2 := mul_le_mul_of_nonneg_left hexp (mul_nonneg hCθ.le (inv_nonneg.mpr hv.1.le))
        _ = Cθ * v := by field_simp [hv.1.ne']
    have hdom : IntegrableOn (fun v : ℝ => C1 * v ^ (s / 2)) (Ioo 0 1) := by
      have : IntegrableOn (fun v : ℝ => v ^ (s / 2)) (Ioo 0 1) :=
        ((intervalIntegral.intervalIntegrable_rpow' (r := s / 2) (a := (0 : ℝ)) (b := 1)
          (by linarith)).1).congr_set_ae Ioo_ae_eq_Ioc
      exact this.const_mul C1
    refine hdom.mono' (hcont.mono Ioo_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_pos_of_pos hv.1 _).le]
    have hd : |difVal x v| ≤ C1 * v := by
      unfold difVal
      have h1 := hbd_GM v hv
      have h2 := hbd_th v hv
      have h2nn := theta_sub_nonneg hv.1
      have htri := abs_sub (Gsum x v - Mcont n v) ((n : ℝ) * (Theta v - Real.pi / (b * v)))
      rw [abs_mul, abs_of_nonneg h2nn, abs_of_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n)] at htri
      dsimp only [C1]; nlinarith
    calc |difVal x v| * v ^ (s / 2 - 1)
        ≤ C1 * v * v ^ (s / 2 - 1) := mul_le_mul_of_nonneg_right hd (Real.rpow_pos_of_pos hv.1 _).le
      _ = C1 * v ^ (s / 2) := by
          rw [mul_assoc]; congr 1
          calc v * v ^ (s / 2 - 1) = v ^ (1 : ℝ) * v ^ (s / 2 - 1) := by rw [Real.rpow_one]
            _ = v ^ (1 + (s / 2 - 1)) := (Real.rpow_add hv.1 _ _).symm
            _ = v ^ (s / 2) := by congr 1; ring
  · -- On [1, ∞): diagonal n cancels! Remaining terms decay exponentially in v!
    let S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
    let qmin : ℝ := if hS : S.Nonempty then min 1 (S.inf' hS fun p => (H n * chord (x p.1) (x p.2)) ^ 2) else 1
    have hqmin_pos : 0 < qmin := by
      dsimp only [qmin]; split_ifs with hS
      · refine lt_min one_pos ?_
        rw [Finset.lt_inf'_iff]
        intro p hp
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        have hch : 0 < chord (x p.1) (x p.2) := by
          by_contra h0
          have hsq : ∑ l, (x p.1 l - x p.2 l) ^ 2 = 0 := by
            have := Real.sqrt_eq_zero (Finset.sum_nonneg fun l _ => sq_nonneg (x p.1 l - x p.2 l)) |>.mp
              (le_antisymm (le_of_not_gt h0) (chord_nonneg _ _))
            exact this
          have heq : x p.1 = x p.2 := by
            ext l
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x p.1 j - x p.2 j))).mp hsq
              l (Finset.mem_univ l)
            nlinarith
          exact hne (hg.2 heq)
        exact sq_pos_of_pos (mul_pos (H_pos hn) hch)
      · exact one_pos
    let c0 : ℝ := min qmin (4 * H n ^ 2)
    have hc0 : 0 < c0 := lt_min hqmin_pos (by have := H_pos hn; positivity)
    let CthInf := ∑' p : ℤ × ℤ, Real.exp (-(1 / 2 : ℝ) * ‖latL p‖ ^ 2)
    have hCthInf : Summable (fun p : ℤ × ℤ => Real.exp (-(1 / 2 : ℝ) * ‖latL p‖ ^ 2)) :=
      summable_latL (by norm_num)
    let C2 : ℝ := (n : ℝ) ^ 2 + (n : ℝ) * CthInf + (n : ℝ) * Real.pi / b
    have hbd_tail : ∀ v : ℝ, 1 ≤ v → |difVal x v| ≤ C2 * Real.exp (-(c0 / 2) * v) := by
      intro v hv
      have hrew : difVal x v =
          (∑ i, ∑ j, if i = j then (0 : ℝ) else Real.exp (-v * (H n * chord (x i) (x j)) ^ 2))
          - (n : ℝ) * (∑' p : ℤ × ℤ, if p = (0, 0) then (0 : ℝ) else Real.exp (-v * ‖latL p‖ ^ 2))
          + (n : ℝ) * Real.pi / (b * v) * Real.exp (-4 * H n ^ 2 * v) := by
        unfold difVal Gsum Mcont
        have hG : (∑ i, ∑ j, Real.exp (-v * (H n * chord (x i) (x j)) ^ 2)) =
            (n : ℝ) + ∑ i, ∑ j, if i = j then 0 else Real.exp (-v * (H n * chord (x i) (x j)) ^ 2) := by
          have hdiag : ∀ i : Fin n, ∑ j : Fin n, Real.exp (-v * (H n * chord (x i) (x j)) ^ 2) =
              1 + ∑ j : Fin n, if i = j then 0 else Real.exp (-v * (H n * chord (x i) (x j)) ^ 2) := by
            intro i
            have : ∀ j : Fin n, Real.exp (-v * (H n * chord (x i) (x j)) ^ 2) =
                (if i = j then (1 : ℝ) else 0) +
                  (if i = j then 0 else Real.exp (-v * (H n * chord (x i) (x j)) ^ 2)) := by
              intro j; by_cases h : i = j
              · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, add_zero]
                have h0 : chord (x i) (x i) = 0 := by unfold chord; simp
                rw [h0, mul_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero]
              · rw [ite_eq_right h, ite_eq_right h, zero_add]
            rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]
            have h1 : (∑ j : Fin n, if i = j then (1 : ℝ) else 0) = 1 := by
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_eq_left]
            rw [h1]
          simp_rw [hdiag]
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hT : Theta v = 1 + ∑' p : ℤ × ℤ, if p = (0, 0) then 0 else Real.exp (-v * ‖latL p‖ ^ 2) := by
          unfold Theta
          have hs := (summable_latL (by linarith : 0 < v)).tsum_eq_add_tsum_ite (0, 0)
          have h0 : Real.exp (-v * ‖latL (0, 0)‖ ^ 2) = 1 := by simp [latL]
          rwa [h0] at hs
        rw [hG, hT]; ring
      rw [hrew]
      have h1 : |∑ i, ∑ j, if i = j then (0 : ℝ) else Real.exp (-v * (H n * chord (x i) (x j)) ^ 2)| ≤
          (n : ℝ) ^ 2 * Real.exp (-(c0 / 2) * v) := by
        calc _ ≤ ∑ i, ∑ j, (if i = j then (0 : ℝ) else Real.exp (-v * (H n * chord (x i) (x j)) ^ 2)) := by
              rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)]
          _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, Real.exp (-(c0 / 2) * v) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                split_ifs with h
                · positivity
                · apply Real.exp_le_exp.mpr
                  have hmem : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                  have hge : c0 ≤ (H n * chord (x i) (x j)) ^ 2 := by
                    calc c0 ≤ qmin := min_le_left _ _
                      _ ≤ (H n * chord (x i) (x j)) ^ 2 := by
                          dsimp only [qmin]; rw [dite_eq_left ⟨(i, j), hmem⟩]
                          exact (min_le_right _ _).trans (Finset.inf'_le _ hmem)
                  nlinarith
          _ = (n : ℝ) ^ 2 * Real.exp (-(c0 / 2) * v) := by simp [sq]; ring
      have h2 : |∑' p : ℤ × ℤ, if p = (0, 0) then (0 : ℝ) else Real.exp (-v * ‖latL p‖ ^ 2)| ≤
          CthInf * Real.exp (-(c0 / 2) * v) := by
        rw [abs_of_nonneg (tsum_nonneg fun _ => by split_ifs <;> positivity)]
        calc _ ≤ ∑' p : ℤ × ℤ, Real.exp (-(c0 / 2) * v) * Real.exp (-(1 / 2 : ℝ) * ‖latL p‖ ^ 2) := by
              refine Summable.tsum_le_tsum (fun p => ?_)
                ((summable_latL (by linarith : 0 < v)).of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
                  (fun _ => by split_ifs <;> [positivity; exact le_rfl]))
                (hCthInf.mul_left _)
              split_ifs with hp
              · positivity
              · rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
                have hge1 : 1 ≤ ‖latL p‖ ^ 2 := by rw [latL_norm_sq]; exact int_quad_pos_ge_one hp
                have hc1 : c0 ≤ 1 := (min_le_left _ _).trans (by dsimp only [qmin]; split_ifs <;> [exact min_le_left _ _; exact le_rfl])
                nlinarith
          _ = CthInf * Real.exp (-(c0 / 2) * v) := by rw [tsum_mul_left, mul_comm]
      have h3 : |(n : ℝ) * Real.pi / (b * v) * Real.exp (-4 * H n ^ 2 * v)| ≤
          (n : ℝ) * Real.pi / b * Real.exp (-(c0 / 2) * v) := by
        rw [abs_of_nonneg (by positivity)]
        have hexp : Real.exp (-4 * H n ^ 2 * v) ≤ Real.exp (-(c0 / 2) * v) :=
          Real.exp_le_exp.mpr (by nlinarith [min_le_right qmin (4 * H n ^ 2)])
        have hdiv : (n : ℝ) * Real.pi / (b * v) ≤ (n : ℝ) * Real.pi / b :=
          div_le_div_of_nonneg_left (by positivity) b_pos (by nlinarith [b_pos])
        exact mul_le_mul hdiv hexp (Real.exp_pos _).le (by positivity)
      have ha1 := abs_add_le
        ((∑ i, ∑ j, if i = j then (0 : ℝ) else Real.exp (-v * (H n * chord (x i) (x j)) ^ 2))
          - (n : ℝ) * ∑' p : ℤ × ℤ, if p = (0, 0) then (0 : ℝ) else Real.exp (-v * ‖latL p‖ ^ 2))
        ((n : ℝ) * Real.pi / (b * v) * Real.exp (-4 * H n ^ 2 * v))
      have ha2 := abs_sub
        (∑ i, ∑ j, if i = j then (0 : ℝ) else Real.exp (-v * (H n * chord (x i) (x j)) ^ 2))
        ((n : ℝ) * ∑' p : ℤ × ℤ, if p = (0, 0) then (0 : ℝ) else Real.exp (-v * ‖latL p‖ ^ 2))
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n)] at ha2
      dsimp only [C2]; nlinarith
    have hdom : IntegrableOn (fun v : ℝ => C2 * Real.exp (-(c0 / 2) * v)) (Set.Ici 1) := by
      have := integrableOn_exp_mul_Ioi (a := -(c0 / 2)) (by linarith) (1 : ℝ)
      exact (this.congr_set_ae Ioi_ae_eq_Ici.symm).const_mul C2
    refine hdom.mono' (hcont.mono (fun v hv => Set.mem_Ioi.mpr (lt_of_lt_of_le one_pos (Set.mem_Ici.mp hv)))
      |>.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hv) _).le]
    have hpow : v ^ (s / 2 - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hv (by linarith)
    calc |difVal x v| * v ^ (s / 2 - 1)
        ≤ |difVal x v| * 1 := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ = |difVal x v| := mul_one _
      _ ≤ C2 * Real.exp (-(c0 / 2) * v) := hbd_tail v hv

lemma low_integral_bound : ∃ C : ℝ, 0 < C ∧
    ∀ {s : ℝ}, -2 < s → s ≤ 2 → ∀ {n : ℕ} {x : Fin n → X}, good n x → 0 < n →
      Real.exp 1 ≤ H n →
      -C ≤ ∫ v in Set.Ioo (0 : ℝ) (1 / Real.log (H n)), difVal x v * v ^ (s / 2 - 1) := by
  obtain ⟨Cθ, hCθ, hθbd⟩ := theta_sub_bound
  let C := 6 * (4 * Real.pi / b) * Cθ
  refine ⟨C, by positivity, fun {s} hs1 hs2 {n} {x} hg hn hH => ?_⟩
  have hlog : 1 ≤ Real.log (H n) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hH
  have hu_pos : 0 < 1 / Real.log (H n) := by positivity
  have hu_le : 1 / Real.log (H n) ≤ 1 := div_le_one_of_le₀ hlog (by linarith)
  have hint_d : IntegrableOn (fun v => difVal x v * v ^ (s / 2 - 1)) (Ioo 0 (1 / Real.log (H n))) :=
    (difVal_integrableOn hg hn hs1 hs2).mono_set fun v hv => hv.1
  -- Clean simple bound: on (0, u), v^{s/2-2} exp(-6/v) ≤ (1/v)^3 exp(-6/v) ≤ 6 exp(-5/v) ≤ 6 exp(-5 log H) = 6 H^{-5}!
  have hpt : ∀ v ∈ Ioo (0 : ℝ) (1 / Real.log (H n)),
      -(6 * (n : ℝ) * Cθ * (H n) ^ (-5 : ℝ)) ≤ difVal x v * v ^ (s / 2 - 1) := by
    intro v hv
    have hGM : 0 ≤ Gsum x v - Mcont n v := sub_nonneg.mpr (gauss_pd hg.1 hv.1)
    have hth : Theta v - Real.pi / (b * v) ≤ Cθ * v⁻¹ * Real.exp (-6 / v) :=
      hθbd v hv.1 (hv.2.le.trans hu_le)
    have hd : -((n : ℝ) * Cθ * v⁻¹ * Real.exp (-6 / v)) ≤ difVal x v := by
      unfold difVal; nlinarith
    have hp : 0 ≤ v ^ (s / 2 - 1) := (Real.rpow_pos_of_pos hv.1 _).le
    have hmul : -((n : ℝ) * Cθ * v⁻¹ * Real.exp (-6 / v) * v ^ (s / 2 - 1)) ≤
        difVal x v * v ^ (s / 2 - 1) := by
      have := mul_le_mul_of_nonneg_right hd hp; linarith
    have hv3 : v⁻¹ * v ^ (s / 2 - 1) ≤ (1 / v) ^ 3 := by
      have hv1 : v ≤ 1 := hv.2.le.trans hu_le
      calc v⁻¹ * v ^ (s / 2 - 1) = v ^ (s / 2 - 2) := by
            rw [← Real.rpow_neg_one v, ← Real.rpow_add hv.1]; congr 1; ring
        _ ≤ v ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hv.1 hv1 (by linarith)
        _ = (1 / v) ^ 3 := by
            rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hv.1.le,
              Real.rpow_natCast, one_div, inv_pow]
    have h3exp : (1 / v) ^ 3 * Real.exp (-6 / v) ≤ 6 * Real.exp (-5 / v) := by
      have hterm : (1 / v) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp (1 / v) :=
        Real.pow_div_factorial_le_exp (1 / v) (div_nonneg zero_le_one hv.1.le) 3
      have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hf3] at hterm
      have h6 : (1 / v) ^ 3 ≤ 6 * Real.exp (1 / v) := by linarith
      calc (1 / v) ^ 3 * Real.exp (-6 / v) ≤ 6 * Real.exp (1 / v) * Real.exp (-6 / v) :=
            mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
        _ = 6 * Real.exp (-5 / v) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have he5 : Real.exp (-5 / v) ≤ (H n) ^ (-5 : ℝ) := by
      have hHpos : 0 < H n := lt_of_lt_of_le (Real.exp_pos 1) hH
      have hlogv : Real.log (H n) ≤ 1 / v := by
        rw [le_div_iff₀ hv.1]
        have := (lt_div_iff₀ (by linarith : 0 < Real.log (H n))).mp hv.2
        linarith
      rw [Real.rpow_def_of_pos hHpos]
      apply Real.exp_le_exp.mpr
      have : -5 / v = -5 * (1 / v) := by ring
      linarith
    have hfin : (n : ℝ) * Cθ * v⁻¹ * Real.exp (-6 / v) * v ^ (s / 2 - 1) ≤
        6 * (n : ℝ) * Cθ * (H n) ^ (-5 : ℝ) := by
      calc (n : ℝ) * Cθ * v⁻¹ * Real.exp (-6 / v) * v ^ (s / 2 - 1)
          = (n : ℝ) * Cθ * ((v⁻¹ * v ^ (s / 2 - 1)) * Real.exp (-6 / v)) := by ring
        _ ≤ (n : ℝ) * Cθ * ((1 / v) ^ 3 * Real.exp (-6 / v)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv3 (Real.exp_pos _).le) (by positivity)
        _ ≤ (n : ℝ) * Cθ * (6 * Real.exp (-5 / v)) :=
            mul_le_mul_of_nonneg_left h3exp (by positivity)
        _ ≤ (n : ℝ) * Cθ * (6 * (H n) ^ (-5 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he5 (by norm_num)) (by positivity)
        _ = 6 * (n : ℝ) * Cθ * (H n) ^ (-5 : ℝ) := by ring
    linarith
  have hint_c : IntegrableOn (fun _ : ℝ => -(6 * (n : ℝ) * Cθ * (H n) ^ (-5 : ℝ)))
      (Ioo 0 (1 / Real.log (H n))) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hle := setIntegral_mono_on hint_c hint_d measurableSet_Ioo hpt
  rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hu_pos.le, smul_eq_mul] at hle
  have hHpos : 0 < H n := lt_of_lt_of_le (Real.exp_pos 1) hH
  have hH1 : 1 ≤ H n := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hneg_bd : 1 / Real.log (H n) * (6 * (n : ℝ) * Cθ * (H n) ^ (-5 : ℝ)) ≤ C := by
    have hn_eq : (n : ℝ) = (4 * Real.pi / b) * H n ^ 2 := by
      rw [div_mul_eq_mul_div, eq_div_iff b_pos.ne']
      calc (n : ℝ) * b = b * (n : ℝ) := mul_comm _ _
        _ = 4 * Real.pi * H n ^ 2 := (four_pi_H_sq n).symm
    have hpow : H n ^ 2 * (H n) ^ (-5 : ℝ) = (H n) ^ (-3 : ℝ) := by
      rw [← Real.rpow_natCast (H n) 2, ← Real.rpow_add hHpos]; congr 1; norm_num
    have hH3 : (H n) ^ (-3 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hH1 (by norm_num)
    calc 1 / Real.log (H n) * (6 * (n : ℝ) * Cθ * (H n) ^ (-5 : ℝ))
        ≤ 1 * (6 * (n : ℝ) * Cθ * (H n) ^ (-5 : ℝ)) :=
          mul_le_mul_of_nonneg_right hu_le (by positivity)
      _ = 6 * (4 * Real.pi / b) * Cθ * (H n ^ 2 * (H n) ^ (-5 : ℝ)) := by rw [hn_eq]; ring
      _ = C * (H n) ^ (-3 : ℝ) := by rw [hpow]
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hH3 (by positivity)
      _ = C := mul_one C
  linarith

end GeoSmoothMellin

