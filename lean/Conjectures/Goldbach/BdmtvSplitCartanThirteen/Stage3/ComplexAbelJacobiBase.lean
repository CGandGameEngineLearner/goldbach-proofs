import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckeCorresp
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexExp

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 3 (Complex Abel-Jacobi `T₂` Moving Cubic Family Foundation)

Constructs the single-cubic moving family `H_t` along `γ₂(t)` around `P₄ = (1, 1, 1)` used in
`Stage3/ComplexAbelJacobi.lean` to prove `T2Endo (complexExp_canon v) = complexExp_canon (T2diffMatInt * v)`:
1. Explicit integer base cubic `H0_T2`, first-order tangent `v1_T2`, resultant polynomial `D0_T2`,
   exact Bézout squarefree and discriminant-coprimality certificates, the 6 fixed roots `R_pt_T2`,
   and the 3 initial `T₂(P₄)` points `(1, yp0_T2 l, z0_T2 l)`.
2. Holomorphic `T₂`-branches `z_br, yp_br : Fin 3 → ℂ → ℂ` along `γ₂(t)` with exact derivatives at `0`,
   global Vieta relations, and curve incidence.
3. Moving `9 × 9` linear system `M_T2(t)`, purely algebraic invertibility `M0_T2_det_ne_zero` via
   `homSpace_one_P0P1P4_eq_bot`, moving cubic family `H_T2`, and exact tangent `H_T2'(0) = v1_T2`.
4. Implicit chart zeros `s : ℂ → (Fin 3 → ℂ)` near `(P₀, P₁, P₄)` with `s'(0) = ![0, -1, 1]`,
   packaged as `T2CubicFamily C`.
-/

open Polynomial Set Filter Topology MeasureTheory
open scoped Classical Interval

namespace BdmtvSplitCartan13.Stage3

/-! ## Section 1: Explicit Base Cubic `H0_T2`, Bézout Certificates, and the 10 Finite Base Zeros -/

/-- Explicit integer cubic vanishing on `P₀, P₁, P₄, T₂(P₄) = {P₅, Q₁, Q₂}` and 6 fixed points `R_m`. -/
def H0_T2 : Fin 10 → ℂ := ![4, 1, -2, 0, 0, -2, 0, -2, 1, 0]

/-- Exact first-order tangent `H_t'(0)` of the moving cubic family along `γ₂(t)`. -/
noncomputable def v1_T2 : Fin 10 → ℂ := ![0, -9 / 2, -4, -2, 0, -1, -1, -1, 3 / 2, 0]

/-- Exact `x`-coordinate map on `Q_f ∩ {H0_T2 = 0}` for the 6 roots of `P6_T2`. -/
noncomputable def xR_fn (y : ℂ) : ℂ :=
  (2 * y ^ 5 - 7 * y ^ 4 + 13 * y ^ 3 - 23 * y ^ 2 + 2 * y + 2) / 10

/-- Degree-6 factor of `D0_T2` cutting out the 6 fixed points `R_0..R_5`. -/
def P6_T2_val (y : ℂ) : ℂ :=
  2 * y ^ 6 - 5 * y ^ 5 + 6 * y ^ 4 - 20 * y ^ 3 - 16 * y ^ 2 - 16 * y - 8

/-- Degree-10 resultant polynomial `D0_T2(Y) = cubicDetPoly H0_T2`. -/
def D0_T2_val (y : ℂ) : ℂ :=
  -2 * y ^ 10 + 17 * y ^ 9 - 48 * y ^ 8 + 74 * y ^ 7 - 96 * y ^ 6 - 31 * y ^ 5 +
    170 * y ^ 4 + 4 * y ^ 3 + 32 * y ^ 2 - 64 * y - 56

/-- Formal derivative of `D0_T2_val`. -/
def D0_T2_deriv_val (y : ℂ) : ℂ :=
  -20 * y ^ 9 + 153 * y ^ 8 - 384 * y ^ 7 + 518 * y ^ 6 - 576 * y ^ 5 - 155 * y ^ 4 +
    680 * y ^ 3 + 12 * y ^ 2 + 64 * y - 64

/-- Formal derivative of `P6_T2_val`. -/
def P6_T2_deriv_val (y : ℂ) : ℂ :=
  12 * y ^ 5 - 25 * y ^ 4 + 24 * y ^ 3 - 60 * y ^ 2 - 32 * y - 16

noncomputable def P6_T2_poly : ℂ[X] :=
  C 2 * X ^ 6 - C 5 * X ^ 5 + C 6 * X ^ 4 - C 20 * X ^ 3 - C 16 * X ^ 2 - C 16 * X - C 8

lemma P6_T2_poly_eval (y : ℂ) : P6_T2_poly.eval y = P6_T2_val y := by
  simp [P6_T2_poly, P6_T2_val]

lemma P6_T2_poly_deriv_eval (y : ℂ) : P6_T2_poly.derivative.eval y = P6_T2_deriv_val y := by
  simp [P6_T2_poly, P6_T2_deriv_val]
  ring

lemma P6_T2_poly_natDegree : P6_T2_poly.natDegree = 6 := by
  unfold P6_T2_poly
  compute_degree!

lemma P6_T2_poly_ne_zero : P6_T2_poly ≠ 0 := fun h => by
  have h6 := P6_T2_poly_natDegree
  rw [h, Polynomial.natDegree_zero] at h6
  norm_num at h6

lemma D0_T2_eq_factor (y : ℂ) :
    D0_T2_val y = -(y - 1) * (y + 1) * (y ^ 2 - 6 * y + 7) * P6_T2_val y := by
  unfold D0_T2_val P6_T2_val; ring

lemma D0_T2_deriv_eq_product_rule (y : ℂ) :
    D0_T2_deriv_val y =
      (-(4 * y ^ 3 - 18 * y ^ 2 + 12 * y + 6)) * P6_T2_val y +
      (-(y - 1) * (y + 1) * (y ^ 2 - 6 * y + 7)) * P6_T2_deriv_val y := by
  unfold D0_T2_deriv_val P6_T2_val P6_T2_deriv_val; ring

/-- Exact Bézout certificate proving `D0_T2` is squarefree. -/
lemma D0_T2_squarefree_bezout (y : ℂ) :
    (91816776716745882580 * y ^ 8 - 703077369065927682677 * y ^ 7 +
      1852376729852078946907 * y ^ 6 - 2992044265024612638567 * y ^ 5 +
      4018376537305460808459 * y ^ 4 - 1123921702875554612978 * y ^ 3 -
      967208997238724795262 * y ^ 2 + 825169441914504890592 * y -
      1455719414479634213534) * D0_T2_val y +
    (-9181677671674588258 * y ^ 9 + 78112162927516168287 * y ^ 8 -
      229367443119785761209 * y ^ 7 + 408612486715871232457 * y ^ 6 -
      615608456387570514521 * y ^ 5 + 121314227645375441216 * y ^ 4 +
      424559871404211862986 * y ^ 3 - 172151633075719253596 * y ^ 2 +
      566010671280464424702 * y - 167685481523978009564) * D0_T2_deriv_val y =
      92252158028394108570000 := by
  unfold D0_T2_val D0_T2_deriv_val; ring

/-- Exact Bézout certificate proving `gcd(D0_T2, qfDiscY) = 1`. -/
lemma D0_T2_qfDiscY_bezout (y : ℂ) :
    (-16294664208069489021441876 * y ^ 9 + 48717225967027604098224293 * y ^ 8 -
      178978421096982004084543396 * y ^ 7 + 663299246944404648672562486 * y ^ 6 -
      1259642881773226513721609728 * y ^ 5 + 2733042277894319652412288755 * y ^ 4 -
      3331202413499890998638516552 * y ^ 3 + 1398556296170672819841485206 * y ^ 2 -
      709417969580771266764623464 * y + 183446544104271236348225657) * D0_T2_val y +
    (-32589328416138978042883752 * y ^ 9 + 244086429806680609389425470 * y ^ 8 -
      535697248568100620710035413 * y ^ 7 + 658819561146812678561774256 * y ^ 6 -
      850035503782592420720998770 * y ^ 5 - 1473811728098361221251490076 * y ^ 4 +
      1421670291658326615634680899 * y ^ 3 + 1326027510712684326718527558 * y ^ 2 +
      1548515291278869746530219980 * y + 807701216612225663557286576) * qfDiscY y =
      15573432461752031998332533640 := by
  unfold D0_T2_val qfDiscY; ring

lemma D0_T2_deriv_ne_zero {y : ℂ} (hy : D0_T2_val y = 0) : D0_T2_deriv_val y ≠ 0 := by
  intro hd
  have hb := D0_T2_squarefree_bezout y
  rw [hy, hd, mul_zero, mul_zero, add_zero] at hb
  norm_num at hb

lemma qfDiscY_ne_zero_of_D0_T2_root {y : ℂ} (hy : D0_T2_val y = 0) : qfDiscY y ≠ 0 := by
  intro hd
  have hb := D0_T2_qfDiscY_bezout y
  rw [hy, hd, mul_zero, mul_zero, add_zero] at hb
  norm_num at hb

lemma P6_T2_root_props {y : ℂ} (hy : P6_T2_val y = 0) :
    D0_T2_val y = 0 ∧ P6_T2_deriv_val y ≠ 0 ∧
    y ≠ 1 ∧ y ≠ -1 ∧ y ^ 2 - 6 * y + 7 ≠ 0 ∧ qfDiscY y ≠ 0 := by
  have hD : D0_T2_val y = 0 := by rw [D0_T2_eq_factor, hy, mul_zero]
  have hDd : D0_T2_deriv_val y ≠ 0 := D0_T2_deriv_ne_zero hD
  have hpr := D0_T2_deriv_eq_product_rule y
  rw [hy, mul_zero, zero_add] at hpr
  have hprod : -(y - 1) * (y + 1) * (y ^ 2 - 6 * y + 7) * P6_T2_deriv_val y ≠ 0 := hpr ▸ hDd
  refine ⟨hD, fun h0 => hprod (by rw [h0, mul_zero]),
    fun h1 => hprod (by rw [h1]; ring),
    fun hm1 => hprod (by rw [hm1]; ring),
    fun hq => hprod (by rw [hq]; ring),
    qfDiscY_ne_zero_of_D0_T2_root hD⟩

lemma xR_fn_qfPoly_div (y : ℂ) :
    1000 * qfPoly (xR_fn y) y 1 =
      P6_T2_val y * (4 * y ^ 9 - 32 * y ^ 8 + 133 * y ^ 7 - 407 * y ^ 6 + 876 * y ^ 5 -
        1379 * y ^ 4 + 1652 * y ^ 3 - 1107 * y ^ 2 + 599 * y - 136) := by
  unfold xR_fn qfPoly P6_T2_val; ring

lemma xR_fn_H0_div (y : ℂ) :
    100 * evalV3 H0_T2 (xR_fn y) y 1 =
      P6_T2_val y * (2 * y ^ 5 - 13 * y ^ 4 + 40 * y ^ 3 - 79 * y ^ 2 + 92 * y - 49) := by
  simp [xR_fn, evalV3, H0_T2, P6_T2_val]; ring

lemma xR_fn_v1_div (y : ℂ) :
    200 * evalV3 v1_T2 (xR_fn y) y 1 =
      P6_T2_val y * (6 * y ^ 5 - 31 * y ^ 4 + 84 * y ^ 3 - 149 * y ^ 2 + 116 * y + 1) := by
  simp [xR_fn, evalV3, v1_T2, P6_T2_val]; ring

lemma cubicDetPoly_H0_T2_eval_zero : (cubicDetPoly H0_T2).eval 0 = -56 := by
  obtain ⟨r₀, r₁, r₂, hfac, ha2, ha1, ha0⟩ := qfAtY_exists_roots 0
  rw [cubicDetPoly_eval_roots H0_T2 0 r₀ r₁ r₂ hfac ha2 ha1 ha0]
  have hev : ∀ x : ℂ, evalV3 H0_T2 x 0 1 = 4 - 2 * x ^ 2 := fun x => by
    simp [evalV3, H0_T2]; ring
  simp only [hev]
  have hs1 : r₀ + r₁ + r₂ = 3 := by linear_combination -ha2
  have hs2 : r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = 1 := by linear_combination ha1
  have hs3 : r₀ * r₁ * r₂ = -1 := by linear_combination -ha0
  linear_combination
    (-32 * (r₀ + r₁ + r₂ + 3) - 32 * (r₀ * r₁ * r₂)) * hs1 +
    (16 * (r₀ * r₁ + r₀ * r₂ + r₁ * r₂ + 5)) * hs2 +
    (-8 * (r₀ * r₁ * r₂ - 1) - 96) * hs3

lemma norm_lt_50_of_P6_T2_root {y : ℂ} (hy : P6_T2_val y = 0) : ‖y‖ < 50 := by
  by_contra hge
  push Not at hge
  have h1 : 1 ≤ ‖y‖ := by linarith
  have hpow : ∀ k : ℕ, k ≤ 5 → ‖y‖ ^ k ≤ ‖y‖ ^ 5 := fun k hk => pow_le_pow_right₀ h1 hk
  have heq : 2 * y ^ 6 = 5 * y ^ 5 - 6 * y ^ 4 + 20 * y ^ 3 + 16 * y ^ 2 + 16 * y + 8 := by
    unfold P6_T2_val at hy; linear_combination hy
  have hn : 2 * ‖y‖ ^ 6 = ‖5 * y ^ 5 - 6 * y ^ 4 + 20 * y ^ 3 + 16 * y ^ 2 + 16 * y + 8‖ := by
    have := congrArg norm heq
    simpa [norm_mul, norm_pow] using this
  have hle : ‖5 * y ^ 5 - 6 * y ^ 4 + 20 * y ^ 3 + 16 * y ^ 2 + 16 * y + 8‖ ≤
      5 * ‖y‖ ^ 5 + 6 * ‖y‖ ^ 4 + 20 * ‖y‖ ^ 3 + 16 * ‖y‖ ^ 2 + 16 * ‖y‖ + 8 := by
    have t1 := norm_add_le (5 * y ^ 5 - 6 * y ^ 4 + 20 * y ^ 3 + 16 * y ^ 2 + 16 * y) 8
    have t2 := norm_add_le (5 * y ^ 5 - 6 * y ^ 4 + 20 * y ^ 3 + 16 * y ^ 2) (16 * y)
    have t3 := norm_add_le (5 * y ^ 5 - 6 * y ^ 4 + 20 * y ^ 3) (16 * y ^ 2)
    have t4 := norm_add_le (5 * y ^ 5 - 6 * y ^ 4) (20 * y ^ 3)
    have t5 := norm_sub_le (5 * y ^ 5) (6 * y ^ 4)
    simp only [norm_mul, norm_pow, Complex.norm_ofNat] at t1 t2 t3 t4 t5
    linarith
  have h4 := hpow 4 (by omega); have h3 := hpow 3 (by omega)
  have h2 := hpow 2 (by omega); have h1' := hpow 1 (by omega); have h0 := hpow 0 (by omega)
  simp only [pow_one, pow_zero] at h1' h0
  have h5pos : 0 < ‖y‖ ^ 5 := by positivity
  have h6 : 2 * ‖y‖ ^ 6 ≥ 100 * ‖y‖ ^ 5 := by rw [pow_succ]; nlinarith
  linarith

/-- Square root of `2` embedded into `ℂ`. -/
noncomputable def sqrt2C : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

lemma sqrt2C_sq : sqrt2C ^ 2 = 2 := by
  unfold sqrt2C
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma sqrt2C_ne_zero : sqrt2C ≠ 0 := fun h => by
  have := sqrt2C_sq; rw [h] at this; norm_num at this

/-- Initial `z'`-coordinates of the 3 points of `T₂(P₄)`: `1, 3 + 2√2, 3 - 2√2`. -/
noncomputable def z0_T2 : Fin 3 → ℂ := ![1, 3 + 2 * sqrt2C, 3 - 2 * sqrt2C]

/-- Initial `y'`-coordinates of the 3 points of `T₂(P₄)`: `-1, 5 + 3√2, 5 - 3√2`. -/
noncomputable def yp0_T2 : Fin 3 → ℂ := ![-1, (3 * (3 + 2 * sqrt2C) + 1) / 2, (3 * (3 - 2 * sqrt2C) + 1) / 2]

/-- Initial affine `y`-coordinates `yp0 / z0` of the 3 points of `T₂(P₄)`. -/
noncomputable def yQ0_T2 (l : Fin 3) : ℂ := yp0_T2 l / z0_T2 l

lemma z0_T2_quad (l : Fin 3) :
    (l = 0 → z0_T2 l = 1) ∧ (l ≠ 0 → z0_T2 l ^ 2 - 6 * z0_T2 l + 1 = 0) := by
  match l with
  | 0 => exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
  | 1 => exact ⟨fun h => absurd h (by decide), fun _ => by simp [z0_T2]; linear_combination 4 * sqrt2C_sq⟩
  | 2 => exact ⟨fun h => absurd h (by decide), fun _ => by simp [z0_T2]; linear_combination 4 * sqrt2C_sq⟩

lemma z0_T2_ne_zero (l : Fin 3) : z0_T2 l ≠ 0 := by
  match l with
  | 0 => simp [z0_T2]
  | 1 =>
    intro h
    have hq := (z0_T2_quad 1).2 (by decide)
    rw [h] at hq; norm_num at hq
  | 2 =>
    intro h
    have hq := (z0_T2_quad 2).2 (by decide)
    rw [h] at hq; norm_num at hq

lemma z0_T2_injective : Function.Injective z0_T2 := by
  intro i j hij
  match i, j with
  | 0, 0 => rfl
  | 1, 1 => rfl
  | 2, 2 => rfl
  | 0, 1 =>
    exfalso; simp [z0_T2] at hij
    have hs : sqrt2C = -1 := by linear_combination -hij / 2
    have h2 := sqrt2C_sq; rw [hs] at h2; norm_num at h2
  | 0, 2 =>
    exfalso; simp [z0_T2] at hij
    have hs : sqrt2C = 1 := by linear_combination hij / 2
    have h2 := sqrt2C_sq; rw [hs] at h2; norm_num at h2
  | 1, 0 =>
    exfalso; simp [z0_T2] at hij
    have hs : sqrt2C = -1 := by linear_combination hij / 2
    have h2 := sqrt2C_sq; rw [hs] at h2; norm_num at h2
  | 1, 2 =>
    exfalso; simp [z0_T2] at hij
    exact sqrt2C_ne_zero (by linear_combination hij / 4)
  | 2, 0 =>
    exfalso; simp [z0_T2] at hij
    have hs : sqrt2C = 1 := by linear_combination -hij / 2
    have h2 := sqrt2C_sq; rw [hs] at h2; norm_num at h2
  | 2, 1 =>
    exfalso; simp [z0_T2] at hij
    exact sqrt2C_ne_zero (by linear_combination -hij / 4)

lemma z0_T2_vieta :
    z0_T2 0 + z0_T2 1 + z0_T2 2 = 7 ∧
    z0_T2 0 * z0_T2 1 + z0_T2 0 * z0_T2 2 + z0_T2 1 * z0_T2 2 = 7 ∧
    z0_T2 0 * z0_T2 1 * z0_T2 2 = 1 := by
  simp only [z0_T2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨by ring, by linear_combination -4 * sqrt2C_sq, by linear_combination -4 * sqrt2C_sq⟩

lemma yp0_T2_rel (l : Fin 3) :
    4 * yp0_T2 l = 3 * z0_T2 l ^ 2 - 12 * z0_T2 l + 5 := by
  match l with
  | 0 => simp [yp0_T2, z0_T2]; norm_num
  | 1 => simp [yp0_T2, z0_T2]; linear_combination -12 * sqrt2C_sq
  | 2 => simp [yp0_T2, z0_T2]; linear_combination -12 * sqrt2C_sq

lemma z0_yp0_T2_on_Qf (l : Fin 3) : qfPoly 1 (yp0_T2 l) (z0_T2 l) = 0 := by
  match l with
  | 0 => simp [yp0_T2, z0_T2, qfPoly]; ring
  | 1 =>
    simp [yp0_T2, z0_T2, qfPoly]
    linear_combination (-20 * sqrt2C ^ 2 - 61 * sqrt2C - 47) * sqrt2C_sq
  | 2 =>
    simp [yp0_T2, z0_T2, qfPoly]
    linear_combination (-20 * sqrt2C ^ 2 + 61 * sqrt2C - 47) * sqrt2C_sq

lemma z0_yp0_T2_H0 (l : Fin 3) : evalV3 H0_T2 1 (yp0_T2 l) (z0_T2 l) = 0 := by
  match l with
  | 0 => simp [evalV3, H0_T2, yp0_T2, z0_T2]; norm_num
  | 1 =>
    simp [evalV3, H0_T2, yp0_T2, z0_T2]
    linear_combination (8 * sqrt2C + 14) * sqrt2C_sq
  | 2 =>
    simp [evalV3, H0_T2, yp0_T2, z0_T2]
    linear_combination (-8 * sqrt2C + 14) * sqrt2C_sq

lemma z0_yp0_T2_qfDy_ne (l : Fin 3) : qfDy 1 (yp0_T2 l) (z0_T2 l) ≠ 0 := by
  match l with
  | 0 => simp [qfDy, yp0_T2, z0_T2]
  | 1 =>
    have hv : qfDy 1 (yp0_T2 1) (z0_T2 1) = 170 + 120 * sqrt2C := by
      simp [qfDy, yp0_T2, z0_T2]
      linear_combination 39 * sqrt2C_sq
    rw [hv]; intro h0
    have hmul : (170 + 120 * sqrt2C) * (170 - 120 * sqrt2C) = 100 := by
      linear_combination -14400 * sqrt2C_sq
    rw [h0, zero_mul] at hmul; norm_num at hmul
  | 2 =>
    have hv : qfDy 1 (yp0_T2 2) (z0_T2 2) = 170 - 120 * sqrt2C := by
      simp [qfDy, yp0_T2, z0_T2]
      linear_combination 39 * sqrt2C_sq
    rw [hv]; intro h0
    have hmul : (170 - 120 * sqrt2C) * (170 + 120 * sqrt2C) = 100 := by
      linear_combination -14400 * sqrt2C_sq
    rw [h0, zero_mul] at hmul; norm_num at hmul

lemma yQ0_T2_eq (l : Fin 3) :
    (l = 0 → yQ0_T2 l = -1) ∧
    (l = 1 → yQ0_T2 l = 3 - sqrt2C) ∧
    (l = 2 → yQ0_T2 l = 3 + sqrt2C) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; simp [yQ0_T2, yp0_T2, z0_T2]
  · rintro rfl
    unfold yQ0_T2; rw [div_eq_iff (z0_T2_ne_zero 1)]
    simp [yp0_T2, z0_T2]; linear_combination 2 * sqrt2C_sq
  · rintro rfl
    unfold yQ0_T2; rw [div_eq_iff (z0_T2_ne_zero 2)]
    simp [yp0_T2, z0_T2]; linear_combination 2 * sqrt2C_sq

lemma yQ0_T2_D0_root (l : Fin 3) : D0_T2_val (yQ0_T2 l) = 0 := by
  rw [D0_T2_eq_factor]
  match l with
  | 0 => rw [(yQ0_T2_eq 0).1 rfl]; ring
  | 1 =>
    rw [(yQ0_T2_eq 1).2.1 rfl]
    have hq : (3 - sqrt2C) ^ 2 - 6 * (3 - sqrt2C) + 7 = 0 := by linear_combination sqrt2C_sq
    rw [hq]; ring
  | 2 =>
    rw [(yQ0_T2_eq 2).2.2 rfl]
    have hq : (3 + sqrt2C) ^ 2 - 6 * (3 + sqrt2C) + 7 = 0 := by linear_combination sqrt2C_sq
    rw [hq]; ring

lemma yQ0_T2_norm_lt_50 (l : Fin 3) : ‖yQ0_T2 l‖ < 50 := by
  have hsq2 : ‖sqrt2C‖ ≤ 2 := by
    unfold sqrt2C
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  match l with
  | 0 => rw [(yQ0_T2_eq 0).1 rfl, norm_neg, norm_one]; norm_num
  | 1 =>
    rw [(yQ0_T2_eq 1).2.1 rfl]
    have := norm_sub_le (3 : ℂ) sqrt2C
    simp only [Complex.norm_ofNat] at this; linarith
  | 2 =>
    rw [(yQ0_T2_eq 2).2.2 rfl]
    have := norm_add_le (3 : ℂ) sqrt2C
    simp only [Complex.norm_ofNat] at this; linarith

/-- Cardinality of the distinct roots of `P6_T2_poly` equals `6`. -/
lemma P6_T2_roots_toFinset_card : P6_T2_poly.roots.toFinset.card = 6 := by
  have hcard : P6_T2_poly.roots.card = 6 := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits P6_T2_poly), P6_T2_poly_natDegree]
  have hnodup : P6_T2_poly.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro y
    by_cases hy : y ∈ P6_T2_poly.roots
    · have hroot : P6_T2_poly.eval y = 0 := (Polynomial.mem_roots P6_T2_poly_ne_zero).mp hy
      have hd_ne : P6_T2_poly.derivative.eval y ≠ 0 := by
        rw [P6_T2_poly_deriv_eval]
        exact (P6_T2_root_props (P6_T2_poly_eval y ▸ hroot)).2.1
      have hmult : P6_T2_poly.rootMultiplicity y ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hdvd2 : (X - C y) ^ 2 ∣ P6_T2_poly :=
          (pow_dvd_pow (X - C y) (by omega : 2 ≤ P6_T2_poly.rootMultiplicity y)).trans
            (Polynomial.pow_rootMultiplicity_dvd P6_T2_poly y)
        rcases hdvd2 with ⟨r, hr⟩
        have hderiv := congrArg (fun p => p.derivative.eval y) hr
        simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
          zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 2 - 1 ≠ 0), mul_zero] at hderiv
        exact hd_ne hderiv
      simpa [Polynomial.count_roots] using hmult
    · rw [Multiset.count_eq_zero.mpr hy]; omega
  rw [Multiset.toFinset_card_of_nodup hnodup, hcard]

/-- The 6 pairwise distinct roots `yR_T2 0 .. yR_T2 5` of `P6_T2`. -/
noncomputable def yR_T2 : Fin 6 → ℂ :=
  fun m => (P6_T2_poly.roots.toFinset.equivFinOfCardEq P6_T2_roots_toFinset_card).symm m

lemma yR_T2_injective : Function.Injective yR_T2 := by
  intro i j hij
  exact (P6_T2_poly.roots.toFinset.equivFinOfCardEq P6_T2_roots_toFinset_card).symm.injective
    (Subtype.ext hij)

lemma yR_T2_root (m : Fin 6) : P6_T2_val (yR_T2 m) = 0 := by
  have hmem : yR_T2 m ∈ P6_T2_poly.roots.toFinset :=
    ((P6_T2_poly.roots.toFinset.equivFinOfCardEq P6_T2_roots_toFinset_card).symm m).2
  rw [← P6_T2_poly_eval]
  exact (Polynomial.mem_roots P6_T2_poly_ne_zero).mp (Multiset.mem_toFinset.mp hmem)

/-- The 6 fixed affine zeros `R_0..R_5` of `H0_T2` on `Q_f(ℂ)`. -/
noncomputable def R_pt_T2 (m : Fin 6) : ℂ × ℂ := (xR_fn (yR_T2 m), yR_T2 m)

lemma R_pt_T2_on_Qf (m : Fin 6) : qfPoly (R_pt_T2 m).1 (R_pt_T2 m).2 1 = 0 := by
  have h := xR_fn_qfPoly_div (yR_T2 m)
  rw [yR_T2_root m, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

lemma R_pt_T2_H0 (m : Fin 6) : evalV3 H0_T2 (R_pt_T2 m).1 (R_pt_T2 m).2 1 = 0 := by
  have h := xR_fn_H0_div (yR_T2 m)
  rw [yR_T2_root m, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

lemma R_pt_T2_v1 (m : Fin 6) : evalV3 v1_T2 (R_pt_T2 m).1 (R_pt_T2 m).2 1 = 0 := by
  have h := xR_fn_v1_div (yR_T2 m)
  rw [yR_T2_root m, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- All 10 finite `y`-coordinates of `H0_T2 ∩ Q_f`: `yR_T2 0..5`, `yQ0_T2 0..2`, and `1`. -/
noncomputable def yBase10_T2 : Fin 10 → ℂ
  | 0 => yR_T2 0
  | 1 => yR_T2 1
  | 2 => yR_T2 2
  | 3 => yR_T2 3
  | 4 => yR_T2 4
  | 5 => yR_T2 5
  | 6 => yQ0_T2 0
  | 7 => yQ0_T2 1
  | 8 => yQ0_T2 2
  | 9 => 1

lemma yBase10_T2_D0_root (j : Fin 10) : D0_T2_val (yBase10_T2 j) = 0 := by
  fin_cases j
  · exact (P6_T2_root_props (yR_T2_root 0)).1
  · exact (P6_T2_root_props (yR_T2_root 1)).1
  · exact (P6_T2_root_props (yR_T2_root 2)).1
  · exact (P6_T2_root_props (yR_T2_root 3)).1
  · exact (P6_T2_root_props (yR_T2_root 4)).1
  · exact (P6_T2_root_props (yR_T2_root 5)).1
  · exact yQ0_T2_D0_root 0
  · exact yQ0_T2_D0_root 1
  · exact yQ0_T2_D0_root 2
  · simp [yBase10_T2, D0_T2_eq_factor]

lemma yBase10_T2_qfDiscY_ne (j : Fin 10) : qfDiscY (yBase10_T2 j) ≠ 0 :=
  qfDiscY_ne_zero_of_D0_T2_root (yBase10_T2_D0_root j)

lemma yBase10_T2_norm_lt_50 (j : Fin 10) : ‖yBase10_T2 j‖ < 50 := by
  fin_cases j
  · exact norm_lt_50_of_P6_T2_root (yR_T2_root 0)
  · exact norm_lt_50_of_P6_T2_root (yR_T2_root 1)
  · exact norm_lt_50_of_P6_T2_root (yR_T2_root 2)
  · exact norm_lt_50_of_P6_T2_root (yR_T2_root 3)
  · exact norm_lt_50_of_P6_T2_root (yR_T2_root 4)
  · exact norm_lt_50_of_P6_T2_root (yR_T2_root 5)
  · exact yQ0_T2_norm_lt_50 0
  · exact yQ0_T2_norm_lt_50 1
  · exact yQ0_T2_norm_lt_50 2
  · simp [yBase10_T2]

lemma yBase10_T2_injective : Function.Injective yBase10_T2 := by
  have hR_ne_Q : ∀ (m : Fin 6) (l : Fin 3), yR_T2 m ≠ yQ0_T2 l := by
    intro m l heq
    have hp := P6_T2_root_props (yR_T2_root m)
    match l with
    | 0 => exact hp.2.2.2.1 (heq.trans ((yQ0_T2_eq 0).1 rfl))
    | 1 =>
      apply hp.2.2.2.2.1
      rw [heq, (yQ0_T2_eq 1).2.1 rfl]; linear_combination sqrt2C_sq
    | 2 =>
      apply hp.2.2.2.2.1
      rw [heq, (yQ0_T2_eq 2).2.2 rfl]; linear_combination sqrt2C_sq
  have hR_ne_1 : ∀ m : Fin 6, yR_T2 m ≠ 1 := fun m => (P6_T2_root_props (yR_T2_root m)).2.2.1
  have hQ_ne_1 : ∀ l : Fin 3, yQ0_T2 l ≠ 1 := by
    intro l h
    match l with
    | 0 => rw [(yQ0_T2_eq 0).1 rfl] at h; norm_num at h
    | 1 =>
      rw [(yQ0_T2_eq 1).2.1 rfl] at h
      have hs : sqrt2C = 2 := by linear_combination -h
      have h2 := sqrt2C_sq; rw [hs] at h2; norm_num at h2
    | 2 =>
      rw [(yQ0_T2_eq 2).2.2 rfl] at h
      have hs : sqrt2C = -2 := by linear_combination h
      have h2 := sqrt2C_sq; rw [hs] at h2; norm_num at h2
  have hQ_inj : Function.Injective yQ0_T2 := by
    intro i j hij
    match i, j with
    | 0, 0 => rfl
    | 1, 1 => rfl
    | 2, 2 => rfl
    | 0, 1 =>
      exfalso; rw [(yQ0_T2_eq 0).1 rfl, (yQ0_T2_eq 1).2.1 rfl] at hij
      have hs : sqrt2C = 4 := by linear_combination hij
      have h2 := sqrt2C_sq; rw [hs] at h2; norm_num at h2
    | 0, 2 =>
      exfalso; rw [(yQ0_T2_eq 0).1 rfl, (yQ0_T2_eq 2).2.2 rfl] at hij
      have hs : sqrt2C = -4 := by linear_combination -hij
      have h2 := sqrt2C_sq; rw [hs] at h2; norm_num at h2
    | 1, 0 =>
      exfalso; rw [(yQ0_T2_eq 1).2.1 rfl, (yQ0_T2_eq 0).1 rfl] at hij
      have hs : sqrt2C = 4 := by linear_combination -hij
      have h2 := sqrt2C_sq; rw [hs] at h2; norm_num at h2
    | 1, 2 =>
      exfalso; rw [(yQ0_T2_eq 1).2.1 rfl, (yQ0_T2_eq 2).2.2 rfl] at hij
      exact sqrt2C_ne_zero (by linear_combination -hij / 2)
    | 2, 0 =>
      exfalso; rw [(yQ0_T2_eq 2).2.2 rfl, (yQ0_T2_eq 0).1 rfl] at hij
      have hs : sqrt2C = -4 := by linear_combination hij
      have h2 := sqrt2C_sq; rw [hs] at h2; norm_num at h2
    | 2, 1 =>
      exfalso; rw [(yQ0_T2_eq 2).2.2 rfl, (yQ0_T2_eq 1).2.1 rfl] at hij
      exact sqrt2C_ne_zero (by linear_combination hij / 2)
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals dsimp [yBase10_T2] at hij
  all_goals
    first
    | exact absurd (yR_T2_injective hij) (by decide)
    | exact absurd (hQ_inj hij) (by decide)
    | exact absurd hij (hR_ne_Q _ _)
    | exact absurd hij.symm (hR_ne_Q _ _)
    | exact absurd hij (hR_ne_1 _)
    | exact absurd hij.symm (hR_ne_1 _)
    | exact absurd hij (hQ_ne_1 _)
    | exact absurd hij.symm (hQ_ne_1 _)

/-! ## Section 2: Holomorphic `T₂`-Branches `z_br, yp_br` Along `γ₂(t)` -/

/-- Elementary Vieta helper: 3 pairwise distinct roots of `d z³ - e₁ z² + e₂ z - e₃ = 0`. -/
lemma vieta_of_three_roots {d e1 e2 e3 : ℂ} {z : Fin 3 → ℂ}
    (hinj : Function.Injective z)
    (hr : ∀ k : Fin 3, d * z k ^ 3 - e1 * z k ^ 2 + e2 * z k - e3 = 0) :
    d * (z 0 + z 1 + z 2) = e1 ∧
    d * (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) = e2 ∧
    d * (z 0 * z 1 * z 2) = e3 := by
  have h01 : z 0 - z 1 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hinj h; norm_num at this)
  have h02 : z 0 - z 2 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hinj h; norm_num at this)
  have h12 : z 1 - z 2 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hinj h; norm_num at this)
  have h0 := hr 0; have h1 := hr 1; have h2 := hr 2
  have hdiff01 : d * (z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2) - e1 * (z 0 + z 1) + e2 = 0 := by
    apply mul_left_cancel₀ h01; rw [mul_zero]; linear_combination h0 - h1
  have hdiff02 : d * (z 0 ^ 2 + z 0 * z 2 + z 2 ^ 2) - e1 * (z 0 + z 2) + e2 = 0 := by
    apply mul_left_cancel₀ h02; rw [mul_zero]; linear_combination h0 - h2
  have he1 : d * (z 0 + z 1 + z 2) = e1 := by
    have hsub : (z 1 - z 2) * (d * (z 0 + z 1 + z 2) - e1) = 0 := by
      linear_combination hdiff01 - hdiff02
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h12)
  have he2 : d * (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) = e2 := by
    linear_combination -hdiff01 + (z 0 + z 1) * he1
  have he3 : d * (z 0 * z 1 * z 2) = e3 := by
    linear_combination h0 - (z 0 ^ 2) * he1 + z 0 * he2
  exact ⟨he1, he2, he3⟩

/-- Homogeneity of `t2Den..t2P3` in `(x, y, z)`. -/
lemma t2_polys_homog (c x y z : ℂ) :
    Stage2.t2Den (c * x) (c * y) (c * z) = c ^ 3 * Stage2.t2Den x y z ∧
    Stage2.t2E1z (c * x) (c * y) (c * z) = c ^ 3 * Stage2.t2E1z x y z ∧
    Stage2.t2E2z (c * x) (c * y) (c * z) = c ^ 3 * Stage2.t2E2z x y z ∧
    Stage2.t2E3z (c * x) (c * y) (c * z) = c ^ 3 * Stage2.t2E3z x y z ∧
    Stage2.t2P0 (c * x) (c * y) (c * z) = c ^ 3 * Stage2.t2P0 x y z ∧
    Stage2.t2P1 (c * x) (c * y) (c * z) = c ^ 3 * Stage2.t2P1 x y z ∧
    Stage2.t2P2 (c * x) (c * y) (c * z) = c ^ 3 * Stage2.t2P2 x y z ∧
    Stage2.t2P3 (c * x) (c * y) (c * z) = c ^ 3 * Stage2.t2P3 x y z := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (unfold Stage2.t2Den; ring)
    | (unfold Stage2.t2E1z; ring)
    | (unfold Stage2.t2E2z; ring)
    | (unfold Stage2.t2E3z; ring)
    | (unfold Stage2.t2P0; ring)
    | (unfold Stage2.t2P1; ring)
    | (unfold Stage2.t2P2; ring)
    | (unfold Stage2.t2P3; ring)

/-- Cubic coefficient representations of `t2Den..t2P3` as `evalV3` for fast smoothness and derivatives. -/
private def c_t2Den : Fin 10 → ℂ := ![-118, 156, -76, 16, 214, -148, 28, -128, 34, 27]
private def c_t2E1z : Fin 10 → ℂ := ![-298, 480, -284, 48, 419, -398, 150, -136, 54, 0]
private def c_t2E2z : Fin 10 → ℂ := ![-178, 294, -224, 64, 226, -174, 90, -63, 0, 0]
private def c_t2E3z : Fin 10 → ℂ := ![-37, 62, -42, 24, 26, -28, 4, -4, 0, 0]
private def c_t2P0 : Fin 10 → ℂ := ![-640, 212, -734, 162, 2897, -1937, 1775, -1775, 0, 0]
private def c_t2P1 : Fin 10 → ℂ := ![2905, -3463, 1868, -162, -7677, 7984, -4424, 4290, -1225, 0]
private def c_t2P2 : Fin 10 → ℂ := ![-1402, 1020, -410, 162, 4425, -2871, 1459, -3766, 134, 1225]
private def c_t2P3 : Fin 10 → ℂ := ![-181, 1120, -238, -162, -790, -942, 13, 1212, 0, 0]

private lemma t2_eq_evalV3 (x y z : ℂ) :
    Stage2.t2Den x y z = evalV3 c_t2Den x y z ∧
    Stage2.t2E1z x y z = evalV3 c_t2E1z x y z ∧
    Stage2.t2E2z x y z = evalV3 c_t2E2z x y z ∧
    Stage2.t2E3z x y z = evalV3 c_t2E3z x y z ∧
    Stage2.t2P0 x y z = evalV3 c_t2P0 x y z ∧
    Stage2.t2P1 x y z = evalV3 c_t2P1 x y z ∧
    Stage2.t2P2 x y z = evalV3 c_t2P2 x y z ∧
    Stage2.t2P3 x y z = evalV3 c_t2P3 x y z := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (simp [Stage2.t2Den, Stage2.t2E1z, Stage2.t2E2z, Stage2.t2E3z,
    Stage2.t2P0, Stage2.t2P1, Stage2.t2P2, Stage2.t2P3,
    evalV3, c_t2Den, c_t2E1z, c_t2E2z, c_t2E3z, c_t2P0, c_t2P1, c_t2P2, c_t2P3]; ring)

private lemma hasDerivAt_evalV3_gamma2 (C : CanonicalCharts) (c : Fin 10 → ℂ) :
    HasDerivAt (fun t => evalV3 c 1 (1 + t) (C.w₂ t))
      (evalV3Dy c 1 1 1 + 2 * evalV3Dz c 1 1 1) 0 := by
  have hw2' : HasDerivAt C.w₂ 2 0 :=
    ((C.hw2_sm.differentiableOn (by simp)).differentiableAt
      (Metric.ball_mem_nhds 0 C.hr₀)).hasDerivAt.congr_deriv C.hw2_d0
  have hy' : HasDerivAt (fun t : ℂ => 1 + t) 1 0 := (hasDerivAt_id 0).const_add 1
  have hc0 : HasDerivAt (fun _ : ℂ => (1 : ℂ)) 0 0 := hasDerivAt_const 0 (1 : ℂ)
  unfold evalV3 evalV3Dy evalV3Dz
  have hd := ((((((((((hw2'.pow 3).const_mul (c 0)).add
    (((hy'.const_mul (c 1)).mul (hw2'.pow 2)))).add
    (((hy'.pow 2).const_mul (c 2)).mul hw2')).add
    ((hy'.pow 3).const_mul (c 3))).add
    ((hc0.const_mul (c 4)).mul (hw2'.pow 2))).add
    (((hc0.const_mul (c 5)).mul hy').mul hw2')).add
    ((hc0.const_mul (c 6)).mul (hy'.pow 2))).add
    (((hc0.pow 2).const_mul (c 7)).mul hw2')).add
    (((hc0.pow 2).const_mul (c 8)).mul hy')).add
    ((hc0.pow 3).const_mul (c 9))
  refine hd.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, C.hw2_0, add_zero]
  ring

private lemma t2_gamma2_deriv0 (C : CanonicalCharts) :
    HasDerivAt (fun t => Stage2.t2Den 1 (1 + t) (C.w₂ t)) 62 0 ∧
    HasDerivAt (fun t => Stage2.t2E1z 1 (1 + t) (C.w₂ t)) 184 0 ∧
    HasDerivAt (fun t => Stage2.t2E2z 1 (1 + t) (C.w₂ t)) 134 0 ∧
    HasDerivAt (fun t => Stage2.t2E3z 1 (1 + t) (C.w₂ t)) 12 0 ∧
    HasDerivAt (fun t => Stage2.t2P0 1 (1 + t) (C.w₂ t)) 547 0 ∧
    HasDerivAt (fun t => Stage2.t2P1 1 (1 + t) (C.w₂ t)) (-1148) 0 ∧
    HasDerivAt (fun t => Stage2.t2P2 1 (1 + t) (C.w₂ t)) 141 0 ∧
    HasDerivAt (fun t => Stage2.t2P3 1 (1 + t) (C.w₂ t)) (-460) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [funext fun t => (t2_eq_evalV3 1 (1 + t) (C.w₂ t)).1] using
      (hasDerivAt_evalV3_gamma2 C c_t2Den).congr_deriv (by simp [evalV3Dy, evalV3Dz, c_t2Den]; norm_num)
  · simpa only [funext fun t => (t2_eq_evalV3 1 (1 + t) (C.w₂ t)).2.1] using
      (hasDerivAt_evalV3_gamma2 C c_t2E1z).congr_deriv (by simp [evalV3Dy, evalV3Dz, c_t2E1z]; norm_num)
  · simpa only [funext fun t => (t2_eq_evalV3 1 (1 + t) (C.w₂ t)).2.2.1] using
      (hasDerivAt_evalV3_gamma2 C c_t2E2z).congr_deriv (by simp [evalV3Dy, evalV3Dz, c_t2E2z]; norm_num)
  · simpa only [funext fun t => (t2_eq_evalV3 1 (1 + t) (C.w₂ t)).2.2.2.1] using
      (hasDerivAt_evalV3_gamma2 C c_t2E3z).congr_deriv (by simp [evalV3Dy, evalV3Dz, c_t2E3z]; norm_num)
  · simpa only [funext fun t => (t2_eq_evalV3 1 (1 + t) (C.w₂ t)).2.2.2.2.1] using
      (hasDerivAt_evalV3_gamma2 C c_t2P0).congr_deriv (by simp [evalV3Dy, evalV3Dz, c_t2P0]; norm_num)
  · simpa only [funext fun t => (t2_eq_evalV3 1 (1 + t) (C.w₂ t)).2.2.2.2.2.1] using
      (hasDerivAt_evalV3_gamma2 C c_t2P1).congr_deriv (by simp [evalV3Dy, evalV3Dz, c_t2P1]; norm_num)
  · simpa only [funext fun t => (t2_eq_evalV3 1 (1 + t) (C.w₂ t)).2.2.2.2.2.2.1] using
      (hasDerivAt_evalV3_gamma2 C c_t2P2).congr_deriv (by simp [evalV3Dy, evalV3Dz, c_t2P2]; norm_num)
  · simpa only [funext fun t => (t2_eq_evalV3 1 (1 + t) (C.w₂ t)).2.2.2.2.2.2.2] using
      (hasDerivAt_evalV3_gamma2 C c_t2P3).congr_deriv (by simp [evalV3Dy, evalV3Dz, c_t2P3]; norm_num)

private lemma t2_gamma2_smooth (C : CanonicalCharts) :
    ContDiffOn ℂ (⊤ : ℕ∞) (fun t => Stage2.t2Den 1 (1 + t) (C.w₂ t)) (Metric.ball 0 C.r₀) ∧
    ContDiffOn ℂ (⊤ : ℕ∞) (fun t => Stage2.t2E1z 1 (1 + t) (C.w₂ t)) (Metric.ball 0 C.r₀) ∧
    ContDiffOn ℂ (⊤ : ℕ∞) (fun t => Stage2.t2E2z 1 (1 + t) (C.w₂ t)) (Metric.ball 0 C.r₀) ∧
    ContDiffOn ℂ (⊤ : ℕ∞) (fun t => Stage2.t2E3z 1 (1 + t) (C.w₂ t)) (Metric.ball 0 C.r₀) ∧
    ContDiffOn ℂ (⊤ : ℕ∞) (fun t => Stage2.t2P0 1 (1 + t) (C.w₂ t)) (Metric.ball 0 C.r₀) ∧
    ContDiffOn ℂ (⊤ : ℕ∞) (fun t => Stage2.t2P1 1 (1 + t) (C.w₂ t)) (Metric.ball 0 C.r₀) ∧
    ContDiffOn ℂ (⊤ : ℕ∞) (fun t => Stage2.t2P2 1 (1 + t) (C.w₂ t)) (Metric.ball 0 C.r₀) ∧
    ContDiffOn ℂ (⊤ : ℕ∞) (fun t => Stage2.t2P3 1 (1 + t) (C.w₂ t)) (Metric.ball 0 C.r₀) := by
  have hy : ContDiffOn ℂ (⊤ : ℕ∞) (fun t : ℂ => 1 + t) (Metric.ball (0 : ℂ) C.r₀) :=
    contDiffOn_const.add contDiffOn_id
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [funext fun t => (t2_eq_evalV3 1 (1 + t) (C.w₂ t)).1] using
      contDiffOn_evalV3_comp c_t2Den contDiffOn_const hy C.hw2_sm
  · simpa only [funext fun t => (t2_eq_evalV3 1 (1 + t) (C.w₂ t)).2.1] using
      contDiffOn_evalV3_comp c_t2E1z contDiffOn_const hy C.hw2_sm
  · simpa only [funext fun t => (t2_eq_evalV3 1 (1 + t) (C.w₂ t)).2.2.1] using
      contDiffOn_evalV3_comp c_t2E2z contDiffOn_const hy C.hw2_sm
  · simpa only [funext fun t => (t2_eq_evalV3 1 (1 + t) (C.w₂ t)).2.2.2.1] using
      contDiffOn_evalV3_comp c_t2E3z contDiffOn_const hy C.hw2_sm
  · simpa only [funext fun t => (t2_eq_evalV3 1 (1 + t) (C.w₂ t)).2.2.2.2.1] using
      contDiffOn_evalV3_comp c_t2P0 contDiffOn_const hy C.hw2_sm
  · simpa only [funext fun t => (t2_eq_evalV3 1 (1 + t) (C.w₂ t)).2.2.2.2.2.1] using
      contDiffOn_evalV3_comp c_t2P1 contDiffOn_const hy C.hw2_sm
  · simpa only [funext fun t => (t2_eq_evalV3 1 (1 + t) (C.w₂ t)).2.2.2.2.2.2.1] using
      contDiffOn_evalV3_comp c_t2P2 contDiffOn_const hy C.hw2_sm
  · simpa only [funext fun t => (t2_eq_evalV3 1 (1 + t) (C.w₂ t)).2.2.2.2.2.2.2] using
      contDiffOn_evalV3_comp c_t2P3 contDiffOn_const hy C.hw2_sm

/-- Exact derivatives `z_l'(0)` and `y'_l'(0)` of the 3 `T₂`-branches at `t = 0`. -/
noncomputable def dz0_T2 (l : Fin 3) : ℂ :=
  -(2 * (z0_T2 l - 1) * (31 * z0_T2 l ^ 2 - 61 * z0_T2 l + 6)) /
    (5 * (3 * z0_T2 l ^ 2 - 14 * z0_T2 l + 7))

noncomputable def dyp0_T2 (l : Fin 3) : ℂ :=
  -(-460 * yp0_T2 l + 141 * z0_T2 l ^ 2 - 1148 * z0_T2 l + 547 -
    48 * (z0_T2 l - 2) * dz0_T2 l) / 32

lemma t2CubicDz_at_P4_ne (l : Fin 3) :
    5 * (3 * z0_T2 l ^ 2 - 14 * z0_T2 l + 7) ≠ 0 := by
  match l with
  | 0 => simp [z0_T2]; norm_num
  | 1 =>
    have hv : 5 * (3 * z0_T2 1 ^ 2 - 14 * z0_T2 1 + 7) = 80 + 40 * sqrt2C := by
      simp [z0_T2]; linear_combination 60 * sqrt2C_sq
    rw [hv]; intro h0
    have hmul : (80 + 40 * sqrt2C) * (80 - 40 * sqrt2C) = 3200 := by
      linear_combination -1600 * sqrt2C_sq
    rw [h0, zero_mul] at hmul; norm_num at hmul
  | 2 =>
    have hv : 5 * (3 * z0_T2 2 ^ 2 - 14 * z0_T2 2 + 7) = 80 - 40 * sqrt2C := by
      simp [z0_T2]; linear_combination 60 * sqrt2C_sq
    rw [hv]; intro h0
    have hmul : (80 - 40 * sqrt2C) * (80 + 40 * sqrt2C) = 3200 := by
      linear_combination -1600 * sqrt2C_sq
    rw [h0, zero_mul] at hmul; norm_num at hmul

/-- Exact tangent check: `v1_T2` satisfies the linearized vanishing condition at all 3 `T₂(P₄)` points! -/
lemma v1_T2_tangent_at_Q0 (l : Fin 3) :
    evalV3 v1_T2 1 (yp0_T2 l) (z0_T2 l) +
    evalV3Dy H0_T2 1 (yp0_T2 l) (z0_T2 l) * dyp0_T2 l +
    evalV3Dz H0_T2 1 (yp0_T2 l) (z0_T2 l) * dz0_T2 l = 0 := by
  match l with
  | 0 =>
    have hdz : dz0_T2 0 = 0 := by simp [dz0_T2, z0_T2]
    have hdyp : dyp0_T2 0 = 0 := by simp [dyp0_T2, hdz, yp0_T2, z0_T2]; norm_num
    rw [hdz, hdyp]; simp [evalV3, v1_T2, yp0_T2, z0_T2]; norm_num
  | 1 =>
    have hdz : dz0_T2 1 = -25 - 35 / 2 * sqrt2C := by
      unfold dz0_T2; rw [div_eq_iff (t2CubicDz_at_P4_ne 1)]
      simp [z0_T2]; linear_combination (554 * sqrt2C + 704) * sqrt2C_sq
    have hdyp : dyp0_T2 1 = -55 - 157 / 4 * sqrt2C := by
      unfold dyp0_T2; rw [hdz, div_eq_iff (by norm_num : (32 : ℂ) ≠ 0)]
      simp [yp0_T2, z0_T2]; linear_combination -2244 * sqrt2C_sq
    rw [hdz, hdyp]
    simp [evalV3, evalV3Dy, evalV3Dz, v1_T2, H0_T2, yp0_T2, z0_T2]
    linear_combination (-130 * sqrt2C - 196) * sqrt2C_sq
  | 2 =>
    have hdz : dz0_T2 2 = -25 + 35 / 2 * sqrt2C := by
      unfold dz0_T2; rw [div_eq_iff (t2CubicDz_at_P4_ne 2)]
      simp [z0_T2]; linear_combination (-554 * sqrt2C + 704) * sqrt2C_sq
    have hdyp : dyp0_T2 2 = -55 + 157 / 4 * sqrt2C := by
      unfold dyp0_T2; rw [hdz, div_eq_iff (by norm_num : (32 : ℂ) ≠ 0)]
      simp [yp0_T2, z0_T2]; linear_combination -2244 * sqrt2C_sq
    rw [hdz, hdyp]
    simp [evalV3, evalV3Dy, evalV3Dz, v1_T2, H0_T2, yp0_T2, z0_T2]
    linear_combination (130 * sqrt2C - 196) * sqrt2C_sq

/-- Packaged holomorphic `T₂`-branch data along `γ₂(t)` around `P₄`. -/
structure T2BranchData (C : CanonicalCharts) where
  r_br : ℝ
  hr_br : 0 < r_br
  hr_br_le : r_br ≤ C.r₀
  z_br : Fin 3 → ℂ → ℂ
  yp_br : Fin 3 → ℂ → ℂ
  hz_0 : ∀ l, z_br l 0 = z0_T2 l
  hyp_0 : ∀ l, yp_br l 0 = yp0_T2 l
  hz_d0 : ∀ l, HasDerivAt (z_br l) (dz0_T2 l) 0
  hyp_d0 : ∀ l, HasDerivAt (yp_br l) (dyp0_T2 l) 0
  hz_strict0 : ∀ l, HasStrictDerivAt (z_br l) (dz0_T2 l) 0
  hyp_strict0 : ∀ l, HasStrictDerivAt (yp_br l) (dyp0_T2 l) 0
  hz_diff : ∀ l, ∀ t ∈ Metric.ball 0 r_br, DifferentiableAt ℂ (z_br l) t
  hyp_diff : ∀ l, ∀ t ∈ Metric.ball 0 r_br, DifferentiableAt ℂ (yp_br l) t
  hden_ne : ∀ t ∈ Metric.ball 0 r_br, Stage2.t2Den 1 (1 + t) (C.w₂ t) ≠ 0
  hp3_ne : ∀ t ∈ Metric.ball 0 r_br, Stage2.t2P3 1 (1 + t) (C.w₂ t) ≠ 0
  hcub : ∀ l, ∀ t ∈ Metric.ball 0 r_br, Stage2.t2Cubic 1 (1 + t) (C.w₂ t) (z_br l t) = 0
  hyrel : ∀ l, ∀ t ∈ Metric.ball 0 r_br, Stage2.t2YRel 1 (1 + t) (C.w₂ t) (yp_br l t) (z_br l t) = 0
  hdz_ne : ∀ l, ∀ t ∈ Metric.ball 0 r_br, Stage2.t2CubicDz 1 (1 + t) (C.w₂ t) (z_br l t) ≠ 0
  hz_ne : ∀ l, ∀ t ∈ Metric.ball 0 r_br, z_br l t ≠ 0
  hz_inj : ∀ t ∈ Metric.ball 0 r_br, Function.Injective (fun l => z_br l t)
  hQf_hom : ∀ l, ∀ t ∈ Metric.ball 0 r_br, qfPoly 1 (yp_br l t) (z_br l t) = 0
  hqfDy_ne : ∀ l, ∀ t ∈ Metric.ball 0 r_br, qfDy 1 (yp_br l t) (z_br l t) ≠ 0
  hvieta_hom : ∀ t ∈ Metric.ball 0 r_br,
    Stage2.t2Den 1 (1 + t) (C.w₂ t) * (z_br 0 t + z_br 1 t + z_br 2 t) = Stage2.t2E1z 1 (1 + t) (C.w₂ t) ∧
    Stage2.t2Den 1 (1 + t) (C.w₂ t) * (z_br 0 t * z_br 1 t + z_br 0 t * z_br 2 t + z_br 1 t * z_br 2 t) =
      Stage2.t2E2z 1 (1 + t) (C.w₂ t) ∧
    Stage2.t2Den 1 (1 + t) (C.w₂ t) * (z_br 0 t * z_br 1 t * z_br 2 t) = Stage2.t2E3z 1 (1 + t) (C.w₂ t)

/-- Affine point `Q_l(t) = (1 / z_l(t), y'_l(t) / z_l(t))` of the `l`-th `T₂`-branch along `γ₂(t)`. -/
noncomputable def T2BranchData.Q_aff {C : CanonicalCharts} (B : T2BranchData C) (l : Fin 3) (t : ℂ) : ℂ × ℂ :=
  ((B.z_br l t)⁻¹, B.yp_br l t / B.z_br l t)

lemma T2BranchData.Q_aff_on_Qf {C : CanonicalCharts} (B : T2BranchData C) (l : Fin 3)
    {t : ℂ} (ht : t ∈ Metric.ball 0 B.r_br) :
    qfPoly (B.Q_aff l t).1 (B.Q_aff l t).2 1 = 0 := by
  have hz := B.hz_ne l t ht
  have hQ := B.hQf_hom l t ht
  have hhom : qfPoly ((B.z_br l t)⁻¹ * 1) ((B.z_br l t)⁻¹ * B.yp_br l t) ((B.z_br l t)⁻¹ * B.z_br l t) =
      (B.z_br l t)⁻¹ ^ 4 * qfPoly 1 (B.yp_br l t) (B.z_br l t) := by unfold qfPoly; ring
  rw [hQ, mul_zero, mul_one, ← div_eq_inv_mul, inv_mul_cancel₀ hz] at hhom
  exact hhom

lemma T2BranchData.aff_vieta {C : CanonicalCharts} (B : T2BranchData C)
    {t : ℂ} (ht : t ∈ Metric.ball 0 B.r_br) :
    let x := (C.aff 2 t).1
    let y := (C.aff 2 t).2
    Stage2.t2Den x y 1 ≠ 0 ∧ Stage2.t2P3 x y 1 ≠ 0 ∧
    Stage2.t2Den x y 1 * (B.z_br 0 t + B.z_br 1 t + B.z_br 2 t) = Stage2.t2E1z x y 1 ∧
    Stage2.t2Den x y 1 * (B.z_br 0 t * B.z_br 1 t + B.z_br 0 t * B.z_br 2 t + B.z_br 1 t * B.z_br 2 t) =
      Stage2.t2E2z x y 1 ∧
    Stage2.t2Den x y 1 * (B.z_br 0 t * B.z_br 1 t * B.z_br 2 t) = Stage2.t2E3z x y 1 ∧
    (∀ l, Stage2.t2YRel x y 1 (B.yp_br l t) (B.z_br l t) = 0) := by
  intro x y
  have ht0 : t ∈ Metric.ball 0 C.r₀ := Metric.ball_subset_ball B.hr_br_le ht
  have hw := (C.hw2_nz t ht0).1
  have hx : x = (C.w₂ t)⁻¹ * 1 := by simp [x, CanonicalCharts.aff, div_eq_inv_mul]
  have hy : y = (C.w₂ t)⁻¹ * (1 + t) := by simp [y, CanonicalCharts.aff, div_eq_inv_mul, mul_comm]
  have hz1 : (C.w₂ t)⁻¹ * C.w₂ t = 1 := inv_mul_cancel₀ hw
  have hh := t2_polys_homog (C.w₂ t)⁻¹ 1 (1 + t) (C.w₂ t)
  rw [← hx, ← hy, hz1] at hh
  have hinv3 : (C.w₂ t)⁻¹ ^ 3 ≠ 0 := pow_ne_zero 3 (inv_ne_zero hw)
  have hv := B.hvieta_hom t ht
  refine ⟨?_, ?_, ?_, ?_, ?_, fun l => ?_⟩
  · rw [hh.1]; exact mul_ne_zero hinv3 (B.hden_ne t ht)
  · rw [hh.2.2.2.2.2.2.2]; exact mul_ne_zero hinv3 (B.hp3_ne t ht)
  · rw [hh.1, hh.2.1, mul_assoc, hv.1]
  · rw [hh.1, hh.2.2.1, mul_assoc, hv.2.1]
  · rw [hh.1, hh.2.2.2.1, mul_assoc, hv.2.2]
  · unfold Stage2.t2YRel
    rw [hh.2.2.2.2.1, hh.2.2.2.2.2.1, hh.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2]
    have hyl := B.hyrel l t ht
    unfold Stage2.t2YRel at hyl
    linear_combination (C.w₂ t)⁻¹ ^ 3 * hyl

set_option maxHeartbeats 1200000 in
/-- Existence of holomorphic `T₂`-branches along `γ₂(t)` around `P₄`. -/
theorem exists_t2BranchData (C : CanonicalCharts) : Nonempty (T2BranchData C) := by
  let G : ℂ × ℂ → ℂ := fun p => Stage2.t2Cubic 1 (1 + p.1) (C.w₂ p.1) p.2
  have hsm := t2_gamma2_smooth C
  have hG_sm : ContDiffOn ℂ (⊤ : ℕ∞) G (Metric.ball (0 : ℂ) C.r₀ ×ˢ Set.univ) := by
    have hf1 : ∀ f : ℂ → ℂ, ContDiffOn ℂ (⊤ : ℕ∞) f (Metric.ball 0 C.r₀) →
        ContDiffOn ℂ (⊤ : ℕ∞) (fun p : ℂ × ℂ => f p.1) (Metric.ball 0 C.r₀ ×ˢ Set.univ) :=
      fun f hf => hf.comp contDiffOn_fst (fun _ hp => hp.1)
    have hzd : ContDiffOn ℂ (⊤ : ℕ∞) (fun p : ℂ × ℂ => p.2) (Metric.ball 0 C.r₀ ×ˢ Set.univ) :=
      contDiffOn_snd
    unfold G Stage2.t2Cubic
    exact ((((hf1 _ hsm.1).mul (hzd.pow 3)).sub ((hf1 _ hsm.2.1).mul (hzd.pow 2))).add
      ((hf1 _ hsm.2.2.1).mul hzd)).sub (hf1 _ hsm.2.2.2.1)
  have hG_fd : ∀ p : ℂ × ℂ, p.1 ∈ Metric.ball 0 C.r₀ →
      HasFDerivAt G
        ((fderiv ℂ G p (1, 0) • ContinuousLinearMap.id ℂ ℂ).comp (ContinuousLinearMap.fst ℂ ℂ ℂ) +
         Stage2.t2CubicDz 1 (1 + p.1) (C.w₂ p.1) p.2 • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
    intro p hp
    have hcd : ContDiffAt ℂ (1 : ℕ∞) G p :=
      (hG_sm.of_le (by simp)).contDiffAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)
    have hfd := (hcd.differentiableAt one_ne_zero).hasFDerivAt
    have hdz : fderiv ℂ G p (0, 1) = Stage2.t2CubicDz 1 (1 + p.1) (C.w₂ p.1) p.2 := by
      have hline : HasDerivAt (fun w : ℂ => (p.1, w)) ((0 : ℂ), (1 : ℂ)) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      have hcomp : HasDerivAt (fun w : ℂ => G (p.1, w)) (fderiv ℂ G p (0, 1)) p.2 := by
        simpa [Function.comp_def] using hfd.comp_hasDerivAt p.2 hline
      have hpoly : HasDerivAt (fun w : ℂ => G (p.1, w))
          (Stage2.t2CubicDz 1 (1 + p.1) (C.w₂ p.1) p.2) p.2 := by
        dsimp only [G, Stage2.t2Cubic, Stage2.t2CubicDz]
        have h1 := (((((hasDerivAt_id p.2).pow 3).const_mul (Stage2.t2Den 1 (1 + p.1) (C.w₂ p.1))).sub
          (((hasDerivAt_id p.2).pow 2).const_mul (Stage2.t2E1z 1 (1 + p.1) (C.w₂ p.1)))).add
          ((hasDerivAt_id p.2).const_mul (Stage2.t2E2z 1 (1 + p.1) (C.w₂ p.1)))).sub_const
          (Stage2.t2E3z 1 (1 + p.1) (C.w₂ p.1))
        exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp)).congr_deriv
          (by simp only [id_eq]; ring)
      exact hcomp.unique hpoly
    refine hfd.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨dt, dz⟩
    have hsp : (dt, dz) = dt • ((1 : ℂ), (0 : ℂ)) + dz • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    conv_lhs => rw [hsp, map_add, map_smul, map_smul, hdz]
    simp [smul_eq_mul, mul_comm]
  have hd0 := t2_gamma2_deriv0 C
  have hG_dt0 : ∀ z' : ℂ, fderiv ℂ G (0, z') (1, 0) =
      2 * (z' - 1) * (31 * z' ^ 2 - 61 * z' + 6) := by
    intro z'
    have hcd : ContDiffAt ℂ (1 : ℕ∞) G (0, z') :=
      (hG_sm.of_le (by simp)).contDiffAt
        ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨Metric.mem_ball_self C.hr₀, trivial⟩)
    have hline0 : HasDerivAt (fun u : ℂ => (u, z')) ((1 : ℂ), (0 : ℂ)) (0 : ℂ) :=
      (hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) z')
    have hcomp : HasDerivAt (fun u : ℂ => G (u, z')) (fderiv ℂ G (0, z') (1, 0)) 0 := by
      simpa [Function.comp_def] using (hcd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hline0
    have hpoly : HasDerivAt (fun u : ℂ => G (u, z'))
        (62 * z' ^ 3 - 184 * z' ^ 2 + 134 * z' - 12) 0 := by
      unfold G Stage2.t2Cubic
      exact (((hd0.1.mul_const (z' ^ 3)).sub (hd0.2.1.mul_const (z' ^ 2))).add
        (hd0.2.2.1.mul_const z')).sub hd0.2.2.2.1
    exact (hcomp.unique hpoly).trans (by ring)
  have hG_dz0 : ∀ z' : ℂ, Stage2.t2CubicDz 1 (1 + 0) (C.w₂ 0) z' =
      5 * (3 * z' ^ 2 - 14 * z' + 7) := by
    intro z'
    rw [add_zero, C.hw2_0]
    simp [Stage2.t2CubicDz, Stage2.t2Den, Stage2.t2E1z, Stage2.t2E2z]; ring
  have hbranch : ∀ l : Fin 3,
      ∃ (rl : ℝ) (zl : ℂ → ℂ), 0 < rl ∧ rl ≤ C.r₀ ∧ zl 0 = z0_T2 l ∧
        HasStrictDerivAt zl (dz0_T2 l) 0 ∧
        ∀ t ∈ Metric.ball 0 rl,
          Stage2.t2Cubic 1 (1 + t) (C.w₂ t) (zl t) = 0 ∧
          Stage2.t2CubicDz 1 (1 + t) (C.w₂ t) (zl t) ≠ 0 ∧
          DifferentiableAt ℂ zl t := by
    intro l
    have hG0 : G (0, z0_T2 l) = 0 := by
      dsimp only [G]; rw [add_zero, C.hw2_0, (Stage2.t2_at_P4 0 (z0_T2 l)).1]
      match l with
      | 0 => simp [z0_T2]
      | 1 => rw [(z0_T2_quad 1).2 (by decide), mul_zero]
      | 2 => rw [(z0_T2_quad 2).2 (by decide), mul_zero]
    have hcd0 : ContDiffAt ℂ (1 : ℕ∞) G (0, z0_T2 l) :=
      (hG_sm.of_le (by simp)).contDiffAt
        ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨Metric.mem_ball_self C.hr₀, trivial⟩)
    have hfd0 := hG_fd (0, z0_T2 l) (Metric.mem_ball_self C.hr₀)
    have hstrict0 := hcd0.hasStrictFDerivAt hfd0 one_ne_zero
    have hcz0 : Stage2.t2CubicDz 1 (1 + 0) (C.w₂ 0) (z0_T2 l) ≠ 0 := by
      rw [hG_dz0]; exact t2CubicDz_at_P4_ne l
    obtain ⟨r1, _, zl, hr1, _, hzl0, hzl_eq, _, hzl_strict, hzl_fd⟩ :=
      holo_implicit_param G (0 : ℂ) (z0_T2 l)
        (fderiv ℂ G (0, z0_T2 l) (1, 0) • ContinuousLinearMap.id ℂ ℂ)
        (Stage2.t2CubicDz 1 (1 + 0) (C.w₂ 0) (z0_T2 l)) hstrict0 hG0 hcz0
    have hzl_sd : HasStrictDerivAt zl (dz0_T2 l) 0 := by
      have h1 := hzl_strict.hasStrictDerivAt
      refine h1.congr_deriv ?_
      change -(Stage2.t2CubicDz 1 (1 + 0) (C.w₂ 0) (z0_T2 l))⁻¹ * (fderiv ℂ G (0, z0_T2 l) (1, 0) * 1) = dz0_T2 l
      rw [hG_dt0, hG_dz0, mul_one, dz0_T2, neg_div, div_eq_inv_mul]; ring
    have hdz_cont : ContinuousAt (fun t => Stage2.t2CubicDz 1 (1 + t) (C.w₂ t) (zl t)) 0 := by
      have hc0 : ContinuousAt (fun t => Stage2.t2Den 1 (1 + t) (C.w₂ t)) 0 :=
        hsm.1.continuousOn.continuousAt (Metric.ball_mem_nhds 0 C.hr₀)
      have hc1 : ContinuousAt (fun t => Stage2.t2E1z 1 (1 + t) (C.w₂ t)) 0 :=
        hsm.2.1.continuousOn.continuousAt (Metric.ball_mem_nhds 0 C.hr₀)
      have hc2 : ContinuousAt (fun t => Stage2.t2E2z 1 (1 + t) (C.w₂ t)) 0 :=
        hsm.2.2.1.continuousOn.continuousAt (Metric.ball_mem_nhds 0 C.hr₀)
      have hcz := hzl_strict.continuousAt
      unfold Stage2.t2CubicDz
      exact (((continuousAt_const.mul hc0).mul (hcz.pow 2)).sub
        ((continuousAt_const.mul hc1).mul hcz)).add hc2
    obtain ⟨r2, hr2, hr2_sub⟩ := Metric.mem_nhds_iff.mp
      (hdz_cont.preimage_mem_nhds (isOpen_ne.mem_nhds (by simpa [hzl0] using hcz0)))
    let rl := min (min r1 r2) C.r₀
    refine ⟨rl, zl, lt_min (lt_min hr1 hr2) C.hr₀, min_le_right _ _, hzl0, hzl_sd, fun t ht => ?_⟩
    have ht1 : t ∈ Metric.ball 0 r1 :=
      Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) ht
    have ht2 : t ∈ Metric.ball 0 r2 :=
      Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)) ht
    have ht0 : t ∈ Metric.ball 0 C.r₀ := Metric.ball_subset_ball (min_le_right _ _) ht
    have hdz_t : Stage2.t2CubicDz 1 (1 + t) (C.w₂ t) (zl t) ≠ 0 := hr2_sub ht2
    exact ⟨(hzl_eq t ht1).1, hdz_t,
      (hzl_fd t ht1 _ _ hdz_t (hG_fd (t, zl t) ht0)).differentiableAt⟩
  choose rzl z_br hrzl hrzl_le hz0 hzs0 hz_prop using hbranch
  let yp_br : Fin 3 → ℂ → ℂ := fun l t =>
    -(Stage2.t2P0 1 (1 + t) (C.w₂ t) + Stage2.t2P1 1 (1 + t) (C.w₂ t) * z_br l t +
      Stage2.t2P2 1 (1 + t) (C.w₂ t) * z_br l t ^ 2) / Stage2.t2P3 1 (1 + t) (C.w₂ t)
  have hden0 : Stage2.t2Den 1 (1 + 0) (C.w₂ 0) = 5 := by
    rw [add_zero, C.hw2_0]; simp [Stage2.t2Den]; norm_num
  have hp30 : Stage2.t2P3 1 (1 + 0) (C.w₂ 0) = 32 := by
    rw [add_zero, C.hw2_0]; simp [Stage2.t2P3]; norm_num
  have hp00 : Stage2.t2P0 1 (1 + 0) (C.w₂ 0) = -40 := by
    rw [add_zero, C.hw2_0]; simp [Stage2.t2P0]; norm_num
  have hp10 : Stage2.t2P1 1 (1 + 0) (C.w₂ 0) = 96 := by
    rw [add_zero, C.hw2_0]; simp [Stage2.t2P1]; norm_num
  have hp20 : Stage2.t2P2 1 (1 + 0) (C.w₂ 0) = -24 := by
    rw [add_zero, C.hw2_0]; simp [Stage2.t2P2]; norm_num
  have hyp0 : ∀ l, yp_br l 0 = yp0_T2 l := fun l => by
    dsimp only [yp_br]
    rw [hz0 l, hp00, hp10, hp20, hp30]
    have hr := yp0_T2_rel l
    linear_combination -hr / 4
  have hyp_strict0 : ∀ l, HasStrictDerivAt (yp_br l) (dyp0_T2 l) 0 := by
    intro l
    have hp0_s : HasStrictDerivAt (fun t => Stage2.t2P0 1 (1 + t) (C.w₂ t)) 547 0 :=
      ((hsm.2.2.2.2.1.of_le (by simp)).contDiffAt (Metric.ball_mem_nhds 0 C.hr₀)).hasStrictDerivAt
        hd0.2.2.2.2.1 one_ne_zero
    have hp1_s : HasStrictDerivAt (fun t => Stage2.t2P1 1 (1 + t) (C.w₂ t)) (-1148) 0 :=
      ((hsm.2.2.2.2.2.1.of_le (by simp)).contDiffAt (Metric.ball_mem_nhds 0 C.hr₀)).hasStrictDerivAt
        hd0.2.2.2.2.2.1 one_ne_zero
    have hp2_s : HasStrictDerivAt (fun t => Stage2.t2P2 1 (1 + t) (C.w₂ t)) 141 0 :=
      ((hsm.2.2.2.2.2.2.1.of_le (by simp)).contDiffAt (Metric.ball_mem_nhds 0 C.hr₀)).hasStrictDerivAt
        hd0.2.2.2.2.2.2.1 one_ne_zero
    have hp3_s : HasStrictDerivAt (fun t => Stage2.t2P3 1 (1 + t) (C.w₂ t)) (-460) 0 :=
      ((hsm.2.2.2.2.2.2.2.of_le (by simp)).contDiffAt (Metric.ball_mem_nhds 0 C.hr₀)).hasStrictDerivAt
        hd0.2.2.2.2.2.2.2 one_ne_zero
    have hnum := ((hp0_s.add (hp1_s.mul (hzs0 l))).add (hp2_s.mul ((hzs0 l).pow 2))).neg
    have hdiv := hnum.div hp3_s (by rw [hp30]; norm_num)
    refine hdiv.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.neg_apply, hz0 l, hp00, hp10, hp20, hp30]
    have hr := yp0_T2_rel l
    unfold dyp0_T2
    linear_combination -(460 / 128) * hr
  -- Collect open neighborhood conditions at 0
  have hden_nhds : { t | Stage2.t2Den 1 (1 + t) (C.w₂ t) ≠ 0 } ∈ 𝓝 (0 : ℂ) :=
    (hsm.1.continuousOn.continuousAt (Metric.ball_mem_nhds 0 C.hr₀)).preimage_mem_nhds
      (isOpen_ne.mem_nhds (by rw [hden0]; norm_num))
  have hp3_nhds : { t | Stage2.t2P3 1 (1 + t) (C.w₂ t) ≠ 0 } ∈ 𝓝 (0 : ℂ) :=
    (hsm.2.2.2.2.2.2.2.continuousOn.continuousAt (Metric.ball_mem_nhds 0 C.hr₀)).preimage_mem_nhds
      (isOpen_ne.mem_nhds (by rw [hp30]; norm_num))
  have hz_ne_nhds : ∀ l : Fin 3, { t | z_br l t ≠ 0 } ∈ 𝓝 (0 : ℂ) := fun l =>
    (hzs0 l).hasDerivAt.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (by rw [hz0 l]; exact z0_T2_ne_zero l))
  have hz_pair_nhds : ∀ l₁ l₂ : Fin 3, l₁ ≠ l₂ → { t | z_br l₁ t ≠ z_br l₂ t } ∈ 𝓝 (0 : ℂ) := fun l₁ l₂ hne => by
    have hsub := ((hzs0 l₁).hasDerivAt.continuousAt.sub (hzs0 l₂).hasDerivAt.continuousAt).preimage_mem_nhds
      (isOpen_ne.mem_nhds (sub_ne_zero.mpr (by rw [hz0, hz0]; exact fun h => hne (z0_T2_injective h))))
    exact Filter.mem_of_superset hsub fun t ht => sub_ne_zero.mp ht
  have hqfDy_nhds : ∀ l : Fin 3, { t | qfDy 1 (yp_br l t) (z_br l t) ≠ 0 } ∈ 𝓝 (0 : ℂ) := fun l => by
    have hc : ContinuousAt (fun t => qfDy 1 (yp_br l t) (z_br l t)) 0 := by
      have hc1 := (hyp_strict0 l).hasDerivAt.continuousAt
      have hc2 := (hzs0 l).hasDerivAt.continuousAt
      unfold qfDy; fun_prop
    exact hc.preimage_mem_nhds (isOpen_ne.mem_nhds (by rw [hyp0 l, hz0 l]; exact z0_yp0_T2_qfDy_ne l))
  have hrl_lt : 0 < min (min (rzl 0) (rzl 1)) (min (rzl 2) C.r₀) :=
    lt_min (lt_min (hrzl 0) (hrzl 1)) (lt_min (hrzl 2) C.hr₀)
  have hall := Filter.inter_mem (Metric.ball_mem_nhds 0 hrl_lt)
    (Filter.inter_mem hden_nhds (Filter.inter_mem hp3_nhds
      (Filter.inter_mem (Filter.inter_mem (hz_ne_nhds 0) (Filter.inter_mem (hz_ne_nhds 1) (hz_ne_nhds 2)))
        (Filter.inter_mem (Filter.inter_mem (hz_pair_nhds 0 1 (by decide))
            (Filter.inter_mem (hz_pair_nhds 0 2 (by decide)) (hz_pair_nhds 1 2 (by decide))))
          (Filter.inter_mem (hqfDy_nhds 0) (Filter.inter_mem (hqfDy_nhds 1) (hqfDy_nhds 2)))))))
  obtain ⟨r_br, hr_br, hr_sub⟩ := Metric.mem_nhds_iff.mp hall
  -- Shrink r_br so r_br ≤ min (...) directly
  let r := min r_br (min (min (rzl 0) (rzl 1)) (min (rzl 2) C.r₀))
  have hr_pos : 0 < r := lt_min hr_br hrl_lt
  have hr_le_C : r ≤ C.r₀ :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have ht_rzl : ∀ l : Fin 3, ∀ t ∈ Metric.ball (0 : ℂ) r, t ∈ Metric.ball (0 : ℂ) (rzl l) := fun l t ht => by
    fin_cases l
    · exact Metric.ball_subset_ball (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))) ht
    · exact Metric.ball_subset_ball (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))) ht
    · exact Metric.ball_subset_ball (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))) ht
  have ht_prop : ∀ t ∈ Metric.ball (0 : ℂ) r,
      Stage2.t2Den 1 (1 + t) (C.w₂ t) ≠ 0 ∧ Stage2.t2P3 1 (1 + t) (C.w₂ t) ≠ 0 ∧
      (∀ l, z_br l t ≠ 0) ∧ Function.Injective (fun l => z_br l t) ∧
      (∀ l, qfDy 1 (yp_br l t) (z_br l t) ≠ 0) := fun t ht => by
    have hm := hr_sub (Metric.ball_subset_ball (min_le_left _ _) ht)
    refine ⟨hm.2.1, hm.2.2.1, fun l => ?_, ?_, fun l => ?_⟩
    · fin_cases l
      · exact hm.2.2.2.1.1
      · exact hm.2.2.2.1.2.1
      · exact hm.2.2.2.1.2.2
    · intro l₁ l₂ hEq
      fin_cases l₁ <;> fin_cases l₂ <;> try rfl
      · exact absurd hEq hm.2.2.2.2.1.1
      · exact absurd hEq hm.2.2.2.2.1.2.1
      · exact absurd hEq.symm hm.2.2.2.2.1.1
      · exact absurd hEq hm.2.2.2.2.1.2.2
      · exact absurd hEq.symm hm.2.2.2.2.1.2.1
      · exact absurd hEq.symm hm.2.2.2.2.1.2.2
    · fin_cases l
      · exact hm.2.2.2.2.2.1
      · exact hm.2.2.2.2.2.2.1
      · exact hm.2.2.2.2.2.2.2
  refine ⟨⟨r, hr_pos, hr_le_C, z_br, yp_br, hz0, hyp0, fun l => (hzs0 l).hasDerivAt,
    fun l => (hyp_strict0 l).hasDerivAt, hzs0, hyp_strict0,
    fun l t ht => (hz_prop l t (ht_rzl l t ht)).2.2,
    fun l t ht => ?_,
    fun t ht => (ht_prop t ht).1,
    fun t ht => (ht_prop t ht).2.1,
    fun l t ht => (hz_prop l t (ht_rzl l t ht)).1,
    fun l t ht => ?_,
    fun l t ht => (hz_prop l t (ht_rzl l t ht)).2.1,
    fun l t ht => (ht_prop t ht).2.2.1 l,
    fun t ht => (ht_prop t ht).2.2.2.1,
    fun l t ht => ?_,
    fun l t ht => (ht_prop t ht).2.2.2.2 l,
    fun t ht => vieta_of_three_roots (ht_prop t ht).2.2.2.1
      (fun l => (hz_prop l t (ht_rzl l t ht)).1)⟩⟩
  · -- hyp_diff
    have ht0 : t ∈ Metric.ball 0 C.r₀ := Metric.ball_subset_ball hr_le_C ht
    have hd0' := (hsm.2.2.2.2.1.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds ht0)
    have hd1' := (hsm.2.2.2.2.2.1.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds ht0)
    have hd2' := (hsm.2.2.2.2.2.2.1.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds ht0)
    have hd3' := (hsm.2.2.2.2.2.2.2.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds ht0)
    have hzd := (hz_prop l t (ht_rzl l t ht)).2.2
    exact (((hd0'.add (hd1'.mul hzd)).add (hd2'.mul (hzd.pow 2))).neg).div hd3' (ht_prop t ht).2.1
  · -- hyrel
    unfold Stage2.t2YRel
    dsimp only [yp_br]
    have hp3 := (ht_prop t ht).2.1
    field_simp [hp3]; ring
  · -- hQf_hom
    have ht0 : t ∈ Metric.ball 0 C.r₀ := Metric.ball_subset_ball hr_le_C ht
    have hQ := (C.hw2_on t ht0).1
    have hcub := (hz_prop l t (ht_rzl l t ht)).1
    have hyl : Stage2.t2YRel 1 (1 + t) (C.w₂ t) (yp_br l t) (z_br l t) = 0 := by
      unfold Stage2.t2YRel; dsimp only [yp_br]; have hp3 := (ht_prop t ht).2.1; field_simp [hp3]; ring
    exact Stage2.t2_incidence_proj hQ hcub hyl (ht_prop t ht).1 (ht_prop t ht).2.1

/-! ## Section 3: Linear system `M_T2`, Purely Algebraic Invertibility, Moving Cubic `H_T2`, and `H_T2'(0) = v1_T2` -/

/-- The `9 × 9` linear system matrix forcing a cubic `Fin.cons 4 v` to vanish on `R_0..R_5`
and three moving homogeneous points `(1, (Q_hom l).1, (Q_hom l).2)`. -/
noncomputable def M_T2_mat (Q_hom : Fin 3 → ℂ × ℂ) : Matrix (Fin 9) (Fin 9) ℂ :=
  fun r k =>
    match r with
    | 0 => mon3 k.succ (R_pt_T2 0).1 (R_pt_T2 0).2 1
    | 1 => mon3 k.succ (R_pt_T2 1).1 (R_pt_T2 1).2 1
    | 2 => mon3 k.succ (R_pt_T2 2).1 (R_pt_T2 2).2 1
    | 3 => mon3 k.succ (R_pt_T2 3).1 (R_pt_T2 3).2 1
    | 4 => mon3 k.succ (R_pt_T2 4).1 (R_pt_T2 4).2 1
    | 5 => mon3 k.succ (R_pt_T2 5).1 (R_pt_T2 5).2 1
    | 6 => mon3 k.succ 1 (Q_hom 0).1 (Q_hom 0).2
    | 7 => mon3 k.succ 1 (Q_hom 1).1 (Q_hom 1).2
    | 8 => mon3 k.succ 1 (Q_hom 2).1 (Q_hom 2).2

/-- Right-hand side `-4 • Z^3` for the `9 × 9` system `M_T2_mat`. -/
noncomputable def rhs_T2_vec (Q_hom : Fin 3 → ℂ × ℂ) : Fin 9 → ℂ :=
  fun r =>
    match r with
    | 0 => -4
    | 1 => -4
    | 2 => -4
    | 3 => -4
    | 4 => -4
    | 5 => -4
    | 6 => -4 * (Q_hom 0).2 ^ 3
    | 7 => -4 * (Q_hom 1).2 ^ 3
    | 8 => -4 * (Q_hom 2).2 ^ 3

lemma M_T2_mulVec_iff (Q_hom : Fin 3 → ℂ × ℂ) (c : Fin 10 → ℂ) :
    (M_T2_mat Q_hom).mulVec (fun k => c k.succ) =
      (fun r => -c 0 * (match r with
        | 0 | 1 | 2 | 3 | 4 | 5 => (1 : ℂ)
        | 6 => (Q_hom 0).2 ^ 3
        | 7 => (Q_hom 1).2 ^ 3
        | 8 => (Q_hom 2).2 ^ 3)) ↔
    (∀ m : Fin 6, evalV3 c (R_pt_T2 m).1 (R_pt_T2 m).2 1 = 0) ∧
    (∀ l : Fin 3, evalV3 c 1 (Q_hom l).1 (Q_hom l).2 = 0) := by
  have hev : ∀ x y z : ℂ, evalV3 c x y z = c 0 * z ^ 3 + ∑ k : Fin 9, mon3 k.succ x y z * c k.succ := by
    intro x y z
    rw [evalV3_eq_sum_mon3, Fin.sum_univ_succ]
    simp only [mon3, mul_comm]
  constructor
  · intro h
    refine ⟨fun m => ?_, fun l => ?_⟩
    · match m with
      | 0 => have hr := congrFun h 0; simp only [Matrix.mulVec, dotProduct, M_T2_mat] at hr; rw [hev, hr]; ring
      | 1 => have hr := congrFun h 1; simp only [Matrix.mulVec, dotProduct, M_T2_mat] at hr; rw [hev, hr]; ring
      | 2 => have hr := congrFun h 2; simp only [Matrix.mulVec, dotProduct, M_T2_mat] at hr; rw [hev, hr]; ring
      | 3 => have hr := congrFun h 3; simp only [Matrix.mulVec, dotProduct, M_T2_mat] at hr; rw [hev, hr]; ring
      | 4 => have hr := congrFun h 4; simp only [Matrix.mulVec, dotProduct, M_T2_mat] at hr; rw [hev, hr]; ring
      | 5 => have hr := congrFun h 5; simp only [Matrix.mulVec, dotProduct, M_T2_mat] at hr; rw [hev, hr]; ring
    · match l with
      | 0 => have hr := congrFun h 6; simp only [Matrix.mulVec, dotProduct, M_T2_mat] at hr; rw [hev, hr]; ring
      | 1 => have hr := congrFun h 7; simp only [Matrix.mulVec, dotProduct, M_T2_mat] at hr; rw [hev, hr]; ring
      | 2 => have hr := congrFun h 8; simp only [Matrix.mulVec, dotProduct, M_T2_mat] at hr; rw [hev, hr]; ring
  · rintro ⟨hR, hQ⟩
    ext r
    fin_cases r
    · have h0 := hR 0; rw [hev] at h0; simp only [Matrix.mulVec, dotProduct, M_T2_mat]; linear_combination h0
    · have h0 := hR 1; rw [hev] at h0; simp only [Matrix.mulVec, dotProduct, M_T2_mat]; linear_combination h0
    · have h0 := hR 2; rw [hev] at h0; simp only [Matrix.mulVec, dotProduct, M_T2_mat]; linear_combination h0
    · have h0 := hR 3; rw [hev] at h0; simp only [Matrix.mulVec, dotProduct, M_T2_mat]; linear_combination h0
    · have h0 := hR 4; rw [hev] at h0; simp only [Matrix.mulVec, dotProduct, M_T2_mat]; linear_combination h0
    · have h0 := hR 5; rw [hev] at h0; simp only [Matrix.mulVec, dotProduct, M_T2_mat]; linear_combination h0
    · have h0 := hQ 0; rw [hev] at h0; simp only [Matrix.mulVec, dotProduct, M_T2_mat]; linear_combination h0
    · have h0 := hQ 1; rw [hev] at h0; simp only [Matrix.mulVec, dotProduct, M_T2_mat]; linear_combination h0
    · have h0 := hQ 2; rw [hev] at h0; simp only [Matrix.mulVec, dotProduct, M_T2_mat]; linear_combination h0

set_option maxHeartbeats 600000 in
/-- Purely algebraic invertibility of `M0_T2` via `homSpace_one_P0P1P4_eq_bot`! -/
theorem M0_T2_det_ne_zero :
    (M_T2_mat (fun l => (yp0_T2 l, z0_T2 l))).det ≠ 0 := by
  let M0 := M_T2_mat (fun l => (yp0_T2 l, z0_T2 l))
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hEq
  suffices hker : ∀ v : Fin 9 → ℂ, M0.mulVec v = 0 → v = 0 by
    have hsub : M0.mulVec (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hEq, sub_self]
    exact sub_eq_zero.mp (hker (v₁ - v₂) hsub)
  intro v hv
  by_contra hv_ne
  let G : Fin 10 → ℂ := Fin.cons 0 v
  have hG_succ : (fun k : Fin 9 => G k.succ) = v := by ext k; simp [G]
  have hG_zero : G 0 = 0 := by simp [G]
  have hG_van : (∀ m : Fin 6, evalV3 G (R_pt_T2 m).1 (R_pt_T2 m).2 1 = 0) ∧
      (∀ l : Fin 3, evalV3 G 1 (yp0_T2 l) (z0_T2 l) = 0) := by
    rw [← M_T2_mulVec_iff (fun l => (yp0_T2 l, z0_T2 l)) G]
    rw [hG_succ, hG_zero, hv]
    ext r; fin_cases r <;> simp
  let Gv : Stage2.V 3 ℂ := toV3 G
  let H0v : Stage2.V 3 ℂ := toV3 H0_T2
  have hGv_ne : Gv ≠ 0 := by
    intro h0; apply hv_ne; ext k
    have hk := congrArg (fun u : Stage2.V 3 ℂ => u (mon3ToRed k.succ)) h0
    have hred : redToMon3 (mon3ToRed k.succ) = k.succ := mon3Equiv.left_inv k.succ
    have : G k.succ = 0 := by simpa [Gv, toV3, hred] using hk
    simpa [G] using this
  have hH0v_ne : H0v ≠ 0 := by
    intro h0
    have hk := congrArg (fun u : Stage2.V 3 ℂ => u (mon3ToRed 0)) h0
    have hred : redToMon3 (mon3ToRed 0) = 0 := mon3Equiv.left_inv 0
    have : H0_T2 0 = 0 := by simpa [H0v, toV3, hred] using hk
    simp [H0_T2] at this
  -- List the 12 pairwise distinct points of divHom 3 H0v
  let pts : Fin 12 → Stage2.QfPoint ℂ
    | 0 => Stage2.mkPt (R_pt_T2 0).1 (R_pt_T2 0).2 1 (Or.inr (Or.inr one_ne_zero)) (R_pt_T2_on_Qf 0)
    | 1 => Stage2.mkPt (R_pt_T2 1).1 (R_pt_T2 1).2 1 (Or.inr (Or.inr one_ne_zero)) (R_pt_T2_on_Qf 1)
    | 2 => Stage2.mkPt (R_pt_T2 2).1 (R_pt_T2 2).2 1 (Or.inr (Or.inr one_ne_zero)) (R_pt_T2_on_Qf 2)
    | 3 => Stage2.mkPt (R_pt_T2 3).1 (R_pt_T2 3).2 1 (Or.inr (Or.inr one_ne_zero)) (R_pt_T2_on_Qf 3)
    | 4 => Stage2.mkPt (R_pt_T2 4).1 (R_pt_T2 4).2 1 (Or.inr (Or.inr one_ne_zero)) (R_pt_T2_on_Qf 4)
    | 5 => Stage2.mkPt (R_pt_T2 5).1 (R_pt_T2 5).2 1 (Or.inr (Or.inr one_ne_zero)) (R_pt_T2_on_Qf 5)
    | 6 => Stage2.mkPt 1 (yp0_T2 0) (z0_T2 0) (Or.inl one_ne_zero) (z0_yp0_T2_on_Qf 0)
    | 7 => Stage2.mkPt 1 (yp0_T2 1) (z0_T2 1) (Or.inl one_ne_zero) (z0_yp0_T2_on_Qf 1)
    | 8 => Stage2.mkPt 1 (yp0_T2 2) (z0_T2 2) (Or.inl one_ne_zero) (z0_yp0_T2_on_Qf 2)
    | 9 => P4_pt_C
    | 10 => Stage2.P0_pt ℂ
    | 11 => Stage2.P1_pt ℂ
  have hpts_inj : Function.Injective pts := by
    have hy10 : ∀ (j : Fin 10) (x y z : ℂ) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (hQ : qfPoly x y z = 0),
        pts ⟨j.1, by omega⟩ = Stage2.mkPt x y z hne hQ → z ≠ 0 ∧ y / z = yBase10_T2 j := by
      intro j x y z hne hQ hEq
      have haff : ∀ (x0 y0 : ℂ) (h0 : qfPoly x0 y0 1 = 0),
          Stage2.mkPt x0 y0 1 (Or.inr (Or.inr one_ne_zero)) h0 = Stage2.mkPt x y z hne hQ →
          z ≠ 0 ∧ y / z = y0 := fun x0 y0 h0 he => by
        rcases Stage2.mkPt_eq_iff.mp he with ⟨c, hc, _, hy, hz⟩
        have hz0 : z ≠ 0 := fun h => by rw [h, mul_zero] at hz; exact one_ne_zero hz
        refine ⟨hz0, ?_⟩
        rw [div_eq_iff hz0]
        have : c * (y - y0 * z) = 0 := by linear_combination -hy + y0 * hz
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc)
      have hhomQ : ∀ (l : Fin 3),
          Stage2.mkPt 1 (yp0_T2 l) (z0_T2 l) (Or.inl one_ne_zero) (z0_yp0_T2_on_Qf l) = Stage2.mkPt x y z hne hQ →
          z ≠ 0 ∧ y / z = yQ0_T2 l := fun l he => by
        rcases Stage2.mkPt_eq_iff.mp he with ⟨c, hc, _, hy, hz⟩
        have hz0 : z ≠ 0 := fun h => z0_T2_ne_zero l (by rw [h, mul_zero] at hz; exact hz)
        refine ⟨hz0, ?_⟩
        dsimp only [yQ0_T2]; rw [div_eq_div_iff hz0 (z0_T2_ne_zero l)]
        have : c * (y * z0_T2 l - yp0_T2 l * z) = 0 := by linear_combination -z0_T2 l * hy + yp0_T2 l * hz
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc)
      match j with
      | 0 => exact haff _ _ _ hEq
      | 1 => exact haff _ _ _ hEq
      | 2 => exact haff _ _ _ hEq
      | 3 => exact haff _ _ _ hEq
      | 4 => exact haff _ _ _ hEq
      | 5 => exact haff _ _ _ hEq
      | 6 => exact hhomQ 0 hEq
      | 7 => exact hhomQ 1 hEq
      | 8 => exact hhomQ 2 hEq
      | 9 =>
        rcases Stage2.mkPt_eq_iff.mp hEq with ⟨c, hc, _, hy, hz⟩
        have hz0 : z ≠ 0 := fun h => by rw [h, mul_zero] at hz; exact one_ne_zero hz
        refine ⟨hz0, ?_⟩
        dsimp only [yBase10_T2]; rw [div_eq_iff hz0, one_mul]
        have : c * (y - z) = 0 := by linear_combination -hy + hz
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc)
    intro a b hab
    by_cases ha : a.1 < 10
    · by_cases hb : b.1 < 10
      · let ja : Fin 10 := ⟨a.1, ha⟩
        let jb : Fin 10 := ⟨b.1, hb⟩
        have hEq : pts ⟨ja.1, by omega⟩ = pts ⟨jb.1, by omega⟩ := hab
        have hrep : ∃ x y z hne hQ, pts ⟨jb.1, by omega⟩ = Stage2.mkPt x y z hne hQ := by
          refine Quotient.inductionOn (pts ⟨jb.1, by omega⟩) fun t => ⟨t.x, t.y, t.z, t.hne, t.hQ, rfl⟩
        rcases hrep with ⟨x, y, z, hne, hQ, hjb_eq⟩
        have h1 := (hy10 ja x y z hne hQ (hEq.trans hjb_eq)).2
        have h2 := (hy10 jb x y z hne hQ hjb_eq).2
        have hj : ja = jb := yBase10_T2_injective (h1.symm.trans h2)
        exact Fin.ext (show a.1 = b.1 from congrArg (fun x : Fin 10 => x.1) hj)
      · exfalso
        have hb' : b = 10 ∨ b = 11 := by omega
        rcases hb' with rfl | rfl
        · exact (hy10 ⟨a.1, ha⟩ 1 0 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring) hab).1 rfl
        · exact (hy10 ⟨a.1, ha⟩ 0 1 0 (Or.inr (Or.inl one_ne_zero)) (by unfold qfPoly; ring) hab).1 rfl
    · by_cases hb : b.1 < 10
      · exfalso
        have ha' : a = 10 ∨ a = 11 := by omega
        rcases ha' with rfl | rfl
        · exact (hy10 ⟨b.1, hb⟩ 1 0 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring) hab.symm).1 rfl
        · exact (hy10 ⟨b.1, hb⟩ 0 1 0 (Or.inr (Or.inl one_ne_zero)) (by unfold qfPoly; ring) hab.symm).1 rfl
      · have ha' : a = 10 ∨ a = 11 := by omega
        have hb' : b = 10 ∨ b = 11 := by omega
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · rfl
        · exfalso
          rcases Stage2.mkPt_eq_iff.mp hab with ⟨c, _, hx, _, _⟩
          simp at hx
        · exfalso
          rcases Stage2.mkPt_eq_iff.mp hab.symm with ⟨c, _, hx, _, _⟩
          simp at hx
        · rfl
  have hpl_inj : Function.Injective (fun k : Fin 12 => Stage2.ptPlace (pts k)) :=
    (Stage2.ptPlace_injective ℂ).comp hpts_inj
  have hH0_pos : ∀ k : Fin 12, 0 < Stage2.divHom 3 H0v hH0v_ne (Stage2.ptPlace (pts k)) := by
    intro k
    match k with
    | 0 => exact (Stage2.divHom_ptPlace_pos_iff 3 H0v hH0v_ne _ _ _ _ _).mpr (by rw [evalV_toV3]; exact R_pt_T2_H0 0)
    | 1 => exact (Stage2.divHom_ptPlace_pos_iff 3 H0v hH0v_ne _ _ _ _ _).mpr (by rw [evalV_toV3]; exact R_pt_T2_H0 1)
    | 2 => exact (Stage2.divHom_ptPlace_pos_iff 3 H0v hH0v_ne _ _ _ _ _).mpr (by rw [evalV_toV3]; exact R_pt_T2_H0 2)
    | 3 => exact (Stage2.divHom_ptPlace_pos_iff 3 H0v hH0v_ne _ _ _ _ _).mpr (by rw [evalV_toV3]; exact R_pt_T2_H0 3)
    | 4 => exact (Stage2.divHom_ptPlace_pos_iff 3 H0v hH0v_ne _ _ _ _ _).mpr (by rw [evalV_toV3]; exact R_pt_T2_H0 4)
    | 5 => exact (Stage2.divHom_ptPlace_pos_iff 3 H0v hH0v_ne _ _ _ _ _).mpr (by rw [evalV_toV3]; exact R_pt_T2_H0 5)
    | 6 => exact (Stage2.divHom_ptPlace_pos_iff 3 H0v hH0v_ne _ _ _ _ _).mpr (by rw [evalV_toV3]; exact z0_yp0_T2_H0 0)
    | 7 => exact (Stage2.divHom_ptPlace_pos_iff 3 H0v hH0v_ne _ _ _ _ _).mpr (by rw [evalV_toV3]; exact z0_yp0_T2_H0 1)
    | 8 => exact (Stage2.divHom_ptPlace_pos_iff 3 H0v hH0v_ne _ _ _ _ _).mpr (by rw [evalV_toV3]; exact z0_yp0_T2_H0 2)
    | 9 => exact (Stage2.divHom_ptPlace_pos_iff 3 H0v hH0v_ne _ _ _ _ _).mpr (by rw [evalV_toV3]; simp [evalV3, H0_T2]; norm_num)
    | 10 => exact (Stage2.divHom_ptPlace_pos_iff 3 H0v hH0v_ne _ _ _ _ _).mpr (by rw [evalV_toV3]; simp [evalV3, H0_T2])
    | 11 => exact (Stage2.divHom_ptPlace_pos_iff 3 H0v hH0v_ne _ _ _ _ _).mpr (by rw [evalV_toV3]; simp [evalV3, H0_T2])
  have hG_pos : ∀ k : Fin 9, 0 < Stage2.divHom 3 Gv hGv_ne (Stage2.ptPlace (pts ⟨k.1, by omega⟩)) := by
    intro k
    match k with
    | 0 => exact (Stage2.divHom_ptPlace_pos_iff 3 Gv hGv_ne _ _ _ _ _).mpr (by rw [evalV_toV3]; exact hG_van.1 0)
    | 1 => exact (Stage2.divHom_ptPlace_pos_iff 3 Gv hGv_ne _ _ _ _ _).mpr (by rw [evalV_toV3]; exact hG_van.1 1)
    | 2 => exact (Stage2.divHom_ptPlace_pos_iff 3 Gv hGv_ne _ _ _ _ _).mpr (by rw [evalV_toV3]; exact hG_van.1 2)
    | 3 => exact (Stage2.divHom_ptPlace_pos_iff 3 Gv hGv_ne _ _ _ _ _).mpr (by rw [evalV_toV3]; exact hG_van.1 3)
    | 4 => exact (Stage2.divHom_ptPlace_pos_iff 3 Gv hGv_ne _ _ _ _ _).mpr (by rw [evalV_toV3]; exact hG_van.1 4)
    | 5 => exact (Stage2.divHom_ptPlace_pos_iff 3 Gv hGv_ne _ _ _ _ _).mpr (by rw [evalV_toV3]; exact hG_van.1 5)
    | 6 => exact (Stage2.divHom_ptPlace_pos_iff 3 Gv hGv_ne _ _ _ _ _).mpr (by rw [evalV_toV3]; exact hG_van.2 0)
    | 7 => exact (Stage2.divHom_ptPlace_pos_iff 3 Gv hGv_ne _ _ _ _ _).mpr (by rw [evalV_toV3]; exact hG_van.2 1)
    | 8 => exact (Stage2.divHom_ptPlace_pos_iff 3 Gv hGv_ne _ _ _ _ _).mpr (by rw [evalV_toV3]; exact hG_van.2 2)
  let D12 : Stage2.Div ℂ := ∑ k : Fin 12, Finsupp.single (Stage2.ptPlace (pts k)) 1
  have hD12_le : D12 ≤ Stage2.divHom 3 H0v hH0v_ne := by
    intro w
    by_cases hw : ∃ k : Fin 12, Stage2.ptPlace (pts k) = w
    · rcases hw with ⟨k, rfl⟩
      have hDw : D12 (Stage2.ptPlace (pts k)) = 1 := by
        change (Finsupp.applyAddHom _) (∑ j : Fin 12, Finsupp.single (Stage2.ptPlace (pts j)) (1 : ℤ)) = 1
        rw [map_sum, Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          exact Finsupp.single_eq_of_ne (fun hEq => hjk (hpl_inj hEq.symm))
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hDw]; have := hH0_pos k; omega
    · push Not at hw
      have hDw : D12 w = 0 := by
        change (Finsupp.applyAddHom _) (∑ j : Fin 12, Finsupp.single (Stage2.ptPlace (pts j)) (1 : ℤ)) = 0
        rw [map_sum]
        exact Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (hw j).symm
      rw [hDw]; exact Stage2.divHom_nonneg 3 H0v hH0v_ne w
  have hD12_eq : D12 = Stage2.divHom 3 H0v hH0v_ne :=
    Stage2.eq_of_le_of_degDiv_eq hD12_le (by
      rw [Stage2.degDiv_divHom]; dsimp [D12]
      rw [map_sum]; simp [Stage2.degDiv_single, Stage2.placeDeg_ptPlace])
  let D9 : Stage2.Div ℂ := ∑ k : Fin 9, Finsupp.single (Stage2.ptPlace (pts ⟨k.1, by omega⟩)) 1
  have hD9_le : D9 ≤ Stage2.divHom 3 Gv hGv_ne := by
    intro w
    by_cases hw : ∃ k : Fin 9, Stage2.ptPlace (pts ⟨k.1, by omega⟩) = w
    · rcases hw with ⟨k, rfl⟩
      have hDw : D9 (Stage2.ptPlace (pts ⟨k.1, by omega⟩)) = 1 := by
        change (Finsupp.applyAddHom _) (∑ j : Fin 9, Finsupp.single (Stage2.ptPlace (pts ⟨j.1, by omega⟩)) (1 : ℤ)) = 1
        rw [map_sum, Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          exact Finsupp.single_eq_of_ne (fun hEq => hjk (Fin.ext (show j.1 = k.1 from congrArg (fun x : Fin 12 => x.1) (hpl_inj hEq.symm))))
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hDw]; have := hG_pos k; omega
    · push Not at hw
      have hDw : D9 w = 0 := by
        change (Finsupp.applyAddHom _) (∑ j : Fin 9, Finsupp.single (Stage2.ptPlace (pts ⟨j.1, by omega⟩)) (1 : ℤ)) = 0
        rw [map_sum]
        exact Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (hw j).symm
      rw [hDw]; exact Stage2.divHom_nonneg 3 Gv hGv_ne w
  let E1 : Stage2.Div ℂ :=
    Finsupp.single (Stage2.ptPlace (Stage2.P0_pt ℂ)) 1 +
    Finsupp.single (Stage2.ptPlace (Stage2.P1_pt ℂ)) 1 +
    Finsupp.single (Stage2.ptPlace P4_pt_C) 1
  have hD12_split : D12 = D9 + E1 := by
    have h9 : pts 9 = P4_pt_C := rfl
    have h10 : pts 10 = Stage2.P0_pt ℂ := rfl
    have h11 : pts 11 = Stage2.P1_pt ℂ := rfl
    have h12 : ∀ f : Fin 12 → Stage2.Div ℂ,
        ∑ k : Fin 12, f k = (∑ k : Fin 9, f ⟨k.1, by omega⟩) + (f 9 + f 10 + f 11) := fun f => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, add_zero]
      abel
    dsimp only [D12, D9, E1]
    rw [h12, h9, h10, h11]
    abel
  have hE1_nn : 0 ≤ E1 := fun u => by
    simp only [E1, Finsupp.zero_apply, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hE1_deg : Stage2.degDiv E1 = 3 := by
    simp [E1, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]
  let f : Stage2.QfFuncField ℂ := Stage2.toFuncField 3 Gv / Stage2.toFuncField 3 H0v
  have hf_mem : f ∈ Stage2.rrSpace E1 := by
    intro hf0 u
    have hu : Units.mk0 f hf0 =
        Stage2.toFuncFieldUnit 3 Gv hGv_ne / Stage2.toFuncFieldUnit 3 H0v hH0v_ne := by
      ext; rfl
    rw [hu, Stage2.ordAt_div]
    have hdiff_u : Stage2.divHom 3 Gv hGv_ne u - Stage2.divHom 3 H0v hH0v_ne u =
        Stage2.ordAt u (Stage2.toFuncFieldUnit 3 Gv hGv_ne) -
        Stage2.ordAt u (Stage2.toFuncFieldUnit 3 H0v hH0v_ne) := by
      simp [Stage2.divHom]
    have h1 := hD9_le u
    have h2 : Stage2.divHom 3 H0v hH0v_ne u = D9 u + E1 u := by
      rw [← hD12_eq, hD12_split, Finsupp.add_apply]
    omega
  have hf_const : ∃ c : ℂ, algebraMap ℂ (Stage2.QfFuncField ℂ) c = f := by
    by_contra hnc
    obtain ⟨_, L, hLne, hLmem⟩ :=
      Stage2.exists_nonzero_homSpace_one_of_nonconst_rrSpace hE1_nn (le_of_eq hE1_deg) hf_mem hnc
    rw [homSpace_one_P0P1P4_eq_bot] at hLmem
    exact hLne hLmem
  rcases hf_const with ⟨c, hc⟩
  have hH0_ff : Stage2.toFuncField 3 H0v ≠ 0 := (Stage2.toFuncFieldUnit 3 H0v hH0v_ne).ne_zero
  have heq_v : Gv = c • H0v := Stage2.toFuncField_injective 3 (by
    rw [map_smul, Algebra.smul_def, hc]
    exact (div_mul_cancel₀ _ hH0_ff).symm)
  have heq_G : G = c • H0_T2 := by
    ext k
    have hk := congrArg (fun w : Stage2.V 3 ℂ => w (mon3ToRed k)) heq_v
    have hred : redToMon3 (mon3ToRed k) = k := mon3Equiv.left_inv k
    simpa [Gv, H0v, toV3, hred] using hk
  have hc0 : c = 0 := by
    have h0 := congrFun heq_G 0
    simp [G, H0_T2] at h0
    exact h0
  rw [hc0, zero_smul] at heq_G
  exact hv_ne (by ext k; have := congrFun heq_G k.succ; simpa [G] using this)

/-- Moving cubic family `H_T2 B t` along `γ₂(t)` passing through `R_0..R_5` and `Q_0(t)..Q_2(t)`. -/
noncomputable def H_T2 {C : CanonicalCharts} (B : T2BranchData C) (t : ℂ) : Fin 10 → ℂ :=
  Fin.cons 4 (solveLinear9
    (M_T2_mat (fun l => (B.yp_br l t, B.z_br l t)))
    (rhs_T2_vec (fun l => (B.yp_br l t, B.z_br l t))))

lemma H_T2_zero {C : CanonicalCharts} (B : T2BranchData C) : H_T2 B 0 = H0_T2 := by
  have hQ0 : (fun l => (B.yp_br l 0, B.z_br l 0)) = fun l => (yp0_T2 l, z0_T2 l) := by
    ext l <;> [exact B.hyp_0 l; exact B.hz_0 l]
  have hsol : (M_T2_mat (fun l => (yp0_T2 l, z0_T2 l))).mulVec (fun k => H0_T2 k.succ) =
      rhs_T2_vec (fun l => (yp0_T2 l, z0_T2 l)) := by
    have hrhs : rhs_T2_vec (fun l => (yp0_T2 l, z0_T2 l)) =
        fun r => -H0_T2 0 * (match r with
          | 0 | 1 | 2 | 3 | 4 | 5 => (1 : ℂ)
          | 6 => (z0_T2 0) ^ 3 | 7 => (z0_T2 1) ^ 3 | 8 => (z0_T2 2) ^ 3) := by
      ext r; fin_cases r <;> simp [rhs_T2_vec, H0_T2]
    rw [hrhs, M_T2_mulVec_iff]
    exact ⟨R_pt_T2_H0, z0_yp0_T2_H0⟩
  have hu := solveLinear9_unique M0_T2_det_ne_zero hsol
  ext k; unfold H_T2; rw [hQ0]
  exact Fin.cases (by rw [Fin.cons_zero]; rfl) (fun i => by rw [Fin.cons_succ]; exact (congrFun hu i).symm) k

/-! ## Section 4: Implicit Chart Zeros `s` Near `(P₀, P₁, P₄)` and `T2CubicFamily C` -/

/-- Packaged moving cubic family `H(t)` and chart zeros `s(t)` along `γ₂(t)` around `P₄`. -/
structure T2CubicFamily (C : CanonicalCharts) where
  B : T2BranchData C
  δ : ℝ
  hδ : 0 < δ
  hδ_le : δ ≤ B.r_br
  H : ℂ → Fin 10 → ℂ
  hH_eq : ∀ t, H t = H_T2 B t
  hH0 : H 0 = H0_T2
  hH_diff : ∀ t ∈ Metric.ball 0 δ, ∀ k : Fin 10, DifferentiableAt ℂ (fun w => H w k) t
  hH_d0 : ∀ k : Fin 10, HasDerivAt (fun w => H w k) (v1_T2 k) 0
  hH_R : ∀ t ∈ Metric.ball 0 δ, ∀ m : Fin 6, evalV3 (H t) (R_pt_T2 m).1 (R_pt_T2 m).2 1 = 0
  hH_Q : ∀ t ∈ Metric.ball 0 δ, ∀ l : Fin 3, evalV3 (H t) 1 (B.yp_br l t) (B.z_br l t) = 0
  hH_D_ne : ∀ t ∈ Metric.ball 0 δ, (cubicDetPoly (H t)).eval 0 ≠ 0
  hH_P2_ne : ∀ t ∈ Metric.ball 0 δ, evalV3 (H t) 1 1 0 ≠ 0
  hH_P0dy_ne : ∀ t ∈ Metric.ball 0 δ, evalV3Dy (H t) 1 0 0 ≠ 0
  s : ℂ → (Fin 3 → ℂ)
  hs0 : s 0 = 0
  hs_d0 : HasDerivAt (fun t => s t 0) 0 0 ∧
          HasDerivAt (fun t => s t 1) (-1) 0 ∧
          HasDerivAt (fun t => s t 2) 1 0
  hs_diff : ∀ t ∈ Metric.ball 0 δ, ∀ j : Fin 3, DifferentiableAt ℂ (fun w => s w j) t
  hs_ball : ∀ t ∈ Metric.ball 0 δ, ∀ j : Fin 3, s t j ∈ Metric.ball 0 C.r₀
  hs_zero : ∀ t ∈ Metric.ball 0 δ, ∀ j : Fin 3,
    evalV3 (H t) (C.γ j (s t j) 0) (C.γ j (s t j) 1) (C.γ j (s t j) 2) = 0
  hs_uniq0 : ∀ t ∈ Metric.ball 0 δ, evalV3 (H t) 1 0 0 = 0 → s t 0 = 0
  hs_uniq1 : ∀ t ∈ Metric.ball 0 δ, evalV3 (H t) 0 1 0 = 0 → s t 1 = 0
  hs1_ne : ∀ t ∈ Metric.ball 0 δ, t ≠ 0 → s t 1 ≠ 0
  hs01_sep : ∀ t ∈ Metric.ball 0 δ, t ≠ 0 → s t 0 ≠ 0 → s t 0 / C.w₀ (s t 0) ≠ 1 / s t 1
  hy10_inj : ∀ t ∈ Metric.ball 0 δ,
    Function.Injective (fun j : Fin 10 =>
      match j with
      | 0 => (R_pt_T2 0).2 | 1 => (R_pt_T2 1).2 | 2 => (R_pt_T2 2).2
      | 3 => (R_pt_T2 3).2 | 4 => (R_pt_T2 4).2 | 5 => (R_pt_T2 5).2
      | 6 => (B.Q_aff 0 t).2 | 7 => (B.Q_aff 1 t).2 | 8 => (B.Q_aff 2 t).2
      | 9 => (C.aff 2 (s t 2)).2)
  hy10_bound : ∀ t ∈ Metric.ball 0 δ, ∀ j : Fin 10,
    ‖(match j with
      | 0 => (R_pt_T2 0).2 | 1 => (R_pt_T2 1).2 | 2 => (R_pt_T2 2).2
      | 3 => (R_pt_T2 3).2 | 4 => (R_pt_T2 4).2 | 5 => (R_pt_T2 5).2
      | 6 => (B.Q_aff 0 t).2 | 7 => (B.Q_aff 1 t).2 | 8 => (B.Q_aff 2 t).2
      | 9 => (C.aff 2 (s t 2)).2)‖ < 60
  hy10_disc : ∀ t ∈ Metric.ball 0 δ, ∀ j : Fin 10,
    qfDiscY (match j with
      | 0 => (R_pt_T2 0).2 | 1 => (R_pt_T2 1).2 | 2 => (R_pt_T2 2).2
      | 3 => (R_pt_T2 3).2 | 4 => (R_pt_T2 4).2 | 5 => (R_pt_T2 5).2
      | 6 => (B.Q_aff 0 t).2 | 7 => (B.Q_aff 1 t).2 | 8 => (B.Q_aff 2 t).2
      | 9 => (C.aff 2 (s t 2)).2) ≠ 0

/-- Helper: `HasStrictFDerivAt` of `mon3 k 1 y z` along `(y(t), z(t))`. -/
private lemma mon3_1_hasStrictDerivAt (k : Fin 10) {y z : ℂ → ℂ} {y' z' : ℂ}
    (hy : HasStrictDerivAt y y' 0) (hz : HasStrictDerivAt z z' 0) :
    ∃ d : ℂ, HasStrictDerivAt (fun t => mon3 k 1 (y t) (z t)) d 0 := by
  fin_cases k <;> simp only [mon3, one_pow, one_mul]
  · exact ⟨_, hz.pow 3⟩
  · exact ⟨_, hy.mul (hz.pow 2)⟩
  · exact ⟨_, (hy.pow 2).mul hz⟩
  · exact ⟨_, hy.pow 3⟩
  · exact ⟨_, hz.pow 2⟩
  · exact ⟨_, hy.mul hz⟩
  · exact ⟨_, hy.pow 2⟩
  · exact ⟨_, hz⟩
  · exact ⟨_, hy⟩
  · exact ⟨_, hasStrictDerivAt_const 0 (1 : ℂ)⟩

private lemma mon3_1_differentiableAt (k : Fin 10) {y z : ℂ → ℂ} {t : ℂ}
    (hy : DifferentiableAt ℂ y t) (hz : DifferentiableAt ℂ z t) :
    DifferentiableAt ℂ (fun w => mon3 k 1 (y w) (z w)) t := by
  fin_cases k <;> simp only [mon3, one_pow, one_mul]
  · exact hz.pow 3
  · exact hy.mul (hz.pow 2)
  · exact (hy.pow 2).mul hz
  · exact hy.pow 3
  · exact hz.pow 2
  · exact hy.mul hz
  · exact hy.pow 2
  · exact hz
  · exact hy
  · exact differentiableAt_const 1

/-- Helper: `‖C.w₀ s‖ ≤ 4 * ‖s‖ ^ 2` for small `s`, from `qfPoly 1 s (C.w₀ s) = 0`. -/
private lemma w0_quad_bound (C : CanonicalCharts) :
    ∃ r_w : ℝ, 0 < r_w ∧ r_w ≤ C.r₀ ∧ ∀ s ∈ Metric.ball 0 r_w, ‖C.w₀ s‖ ≤ 4 * ‖s‖ ^ 2 := by
  have hc : ContinuousAt C.w₀ 0 := C.hw0_sm.continuousOn.continuousAt (Metric.ball_mem_nhds 0 C.hr₀)
  obtain ⟨r1, hr1, hr1_sub⟩ := Metric.mem_nhds_iff.mp
    (hc.norm.preimage_mem_nhds (Iio_mem_nhds (show ‖C.w₀ 0‖ < (1 : ℝ) / 100 by rw [C.hw0_0, norm_zero]; norm_num)))
  let r := min (min r1 (1 / 100)) C.r₀
  refine ⟨r, lt_min (lt_min hr1 (by norm_num)) C.hr₀, min_le_right _ _, fun s hs => ?_⟩
  have hs0 : s ∈ Metric.ball 0 C.r₀ := Metric.ball_subset_ball (min_le_right _ _) hs
  have hs1 : s ∈ Metric.ball 0 r1 :=
    Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hs
  have hsn : ‖s‖ < 1 / 100 := by
    have := Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)) hs
    simpa [Metric.mem_ball, dist_zero_right] using this
  have hwn : ‖C.w₀ s‖ < 1 / 100 := hr1_sub hs1
  have hQ := (C.hw0_on s hs0).1
  set w := C.w₀ s
  have hid : w * (1 - 3 * w + 2 * s * w + w ^ 2 + s ^ 2 * w - 3 * s * w ^ 2 + w ^ 3) = s ^ 2 * (1 - s) := by
    unfold qfPoly at hQ; linear_combination hQ
  set u := -3 * w + 2 * s * w + w ^ 2 + s ^ 2 * w - 3 * s * w ^ 2 + w ^ 3
  have hu_le : ‖u‖ ≤ 1 / 2 := by
    have h1 := norm_add_le (-3 * w + 2 * s * w + w ^ 2 + s ^ 2 * w - 3 * s * w ^ 2) (w ^ 3)
    have h2 := norm_sub_le (-3 * w + 2 * s * w + w ^ 2 + s ^ 2 * w) (3 * s * w ^ 2)
    have h3 := norm_add_le (-3 * w + 2 * s * w + w ^ 2) (s ^ 2 * w)
    have h4 := norm_add_le (-3 * w + 2 * s * w) (w ^ 2)
    have h5 := norm_add_le (-3 * w) (2 * s * w)
    simp only [norm_neg, norm_mul, norm_pow, Complex.norm_ofNat] at h1 h2 h3 h4 h5
    have hsn1 : ‖s‖ ≤ 1 := by linarith
    have hwn1 : ‖w‖ ≤ 1 := by linarith
    have hs2 : ‖s‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg s]
    have hw2 : ‖w‖ ^ 2 ≤ 1 / 100 := by nlinarith [norm_nonneg w]
    have hw3 : ‖w‖ ^ 3 ≤ 1 / 100 := by nlinarith [norm_nonneg w]
    have hsw : ‖s‖ * ‖w‖ ≤ 1 / 100 := by nlinarith [norm_nonneg s, norm_nonneg w]
    have hs2w : ‖s‖ ^ 2 * ‖w‖ ≤ 1 / 100 := by nlinarith [norm_nonneg s, norm_nonneg w]
    have hsw2 : ‖s‖ * ‖w‖ ^ 2 ≤ 1 / 100 := by nlinarith [norm_nonneg s, norm_nonneg w]
    dsimp only [u]; linarith
  have hden_ge : 1 / 2 ≤ ‖1 + u‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (-u)
    rw [sub_neg_eq_add, norm_one, norm_neg] at hrev; linarith
  have h1s_le : ‖1 - s‖ ≤ 2 := by
    have := norm_sub_le (1 : ℂ) s; rw [norm_one] at this; linarith
  have hnorm_eq : ‖w‖ * ‖1 + u‖ = ‖s‖ ^ 2 * ‖1 - s‖ := by
    have := congrArg norm hid
    have hrew : 1 - 3 * w + 2 * s * w + w ^ 2 + s ^ 2 * w - 3 * s * w ^ 2 + w ^ 3 = 1 + u := by
      dsimp only [u]; ring
    rw [hrew, norm_mul, norm_mul, norm_pow] at this; exact this
  nlinarith [norm_nonneg w, sq_nonneg ‖s‖]

set_option maxHeartbeats 1600000 in
/-- Construction of the complete moving cubic family `T2CubicFamily C` along `γ₂(t)`. -/
theorem exists_t2CubicFamily (C : CanonicalCharts) : Nonempty (T2CubicFamily C) := by
  obtain ⟨B⟩ := exists_t2BranchData C
  let M : ℂ → Matrix (Fin 9) (Fin 9) ℂ := fun t => M_T2_mat (fun l => (B.yp_br l t, B.z_br l t))
  let rhs : ℂ → Fin 9 → ℂ := fun t => rhs_T2_vec (fun l => (B.yp_br l t, B.z_br l t))
  have hM0_eq : M 0 = M_T2_mat (fun l => (yp0_T2 l, z0_T2 l)) := by
    ext r k; fin_cases r <;> simp [M, M_T2_mat, B.hyp_0, B.hz_0]
  have hM_strict0 : ∀ r k, ∃ L : ℂ →L[ℂ] ℂ, HasStrictFDerivAt (fun t => M t r k) L 0 := by
    intro r k
    fin_cases r
    · exact ⟨0, by simpa [M, M_T2_mat] using hasStrictFDerivAt_const (mon3 k.succ (R_pt_T2 0).1 (R_pt_T2 0).2 1) (0 : ℂ)⟩
    · exact ⟨0, by simpa [M, M_T2_mat] using hasStrictFDerivAt_const (mon3 k.succ (R_pt_T2 1).1 (R_pt_T2 1).2 1) (0 : ℂ)⟩
    · exact ⟨0, by simpa [M, M_T2_mat] using hasStrictFDerivAt_const (mon3 k.succ (R_pt_T2 2).1 (R_pt_T2 2).2 1) (0 : ℂ)⟩
    · exact ⟨0, by simpa [M, M_T2_mat] using hasStrictFDerivAt_const (mon3 k.succ (R_pt_T2 3).1 (R_pt_T2 3).2 1) (0 : ℂ)⟩
    · exact ⟨0, by simpa [M, M_T2_mat] using hasStrictFDerivAt_const (mon3 k.succ (R_pt_T2 4).1 (R_pt_T2 4).2 1) (0 : ℂ)⟩
    · exact ⟨0, by simpa [M, M_T2_mat] using hasStrictFDerivAt_const (mon3 k.succ (R_pt_T2 5).1 (R_pt_T2 5).2 1) (0 : ℂ)⟩
    · obtain ⟨d, hd⟩ := mon3_1_hasStrictDerivAt k.succ (B.hyp_strict0 0) (B.hz_strict0 0)
      exact ⟨_, hd.hasStrictFDerivAt⟩
    · obtain ⟨d, hd⟩ := mon3_1_hasStrictDerivAt k.succ (B.hyp_strict0 1) (B.hz_strict0 1)
      exact ⟨_, hd.hasStrictFDerivAt⟩
    · obtain ⟨d, hd⟩ := mon3_1_hasStrictDerivAt k.succ (B.hyp_strict0 2) (B.hz_strict0 2)
      exact ⟨_, hd.hasStrictFDerivAt⟩
  have hrhs_strict0 : ∀ r, ∃ L : ℂ →L[ℂ] ℂ, HasStrictFDerivAt (fun t => rhs t r) L 0 := by
    intro r
    fin_cases r
    · exact ⟨0, by simpa [rhs, rhs_T2_vec] using hasStrictFDerivAt_const (-4 : ℂ) (0 : ℂ)⟩
    · exact ⟨0, by simpa [rhs, rhs_T2_vec] using hasStrictFDerivAt_const (-4 : ℂ) (0 : ℂ)⟩
    · exact ⟨0, by simpa [rhs, rhs_T2_vec] using hasStrictFDerivAt_const (-4 : ℂ) (0 : ℂ)⟩
    · exact ⟨0, by simpa [rhs, rhs_T2_vec] using hasStrictFDerivAt_const (-4 : ℂ) (0 : ℂ)⟩
    · exact ⟨0, by simpa [rhs, rhs_T2_vec] using hasStrictFDerivAt_const (-4 : ℂ) (0 : ℂ)⟩
    · exact ⟨0, by simpa [rhs, rhs_T2_vec] using hasStrictFDerivAt_const (-4 : ℂ) (0 : ℂ)⟩
    · exact ⟨_, (((B.hz_strict0 0).pow 3).const_mul (-4)).hasStrictFDerivAt⟩
    · exact ⟨_, (((B.hz_strict0 1).pow 3).const_mul (-4)).hasStrictFDerivAt⟩
    · exact ⟨_, (((B.hz_strict0 2).pow 3).const_mul (-4)).hasStrictFDerivAt⟩
  have hM0_det : (M 0).det ≠ 0 := by rw [hM0_eq]; exact M0_T2_det_ne_zero
  obtain ⟨Ldet, hLdet⟩ := matrix_det_hasStrictFDerivAt M 0 hM_strict0
  obtain ⟨Lsol, hLsol⟩ := solveLinear9_hasStrictFDerivAt M rhs 0 hM_strict0 hrhs_strict0 hM0_det
  have hH_strict0 : ∀ k : Fin 10, ∃ d : ℂ, HasStrictDerivAt (fun t => H_T2 B t k) d 0 := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact ⟨0, by simpa [H_T2] using hasStrictDerivAt_const (0 : ℂ) (4 : ℂ)⟩
    · have hpi := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 9 => ℂ) i).hasStrictFDerivAt.comp (0 : ℂ) hLsol).hasStrictDerivAt
      exact ⟨_, by simpa [H_T2] using hpi⟩
  obtain ⟨r_det, hr_det, hr_det_sub⟩ := Metric.mem_nhds_iff.mp
    (hLdet.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hM0_det))
  let r_H := min r_det B.r_br
  have hr_H : 0 < r_H := lt_min hr_det B.hr_br
  have hH_diff_rH : ∀ t ∈ Metric.ball 0 r_H, ∀ k : Fin 10, DifferentiableAt ℂ (fun w => H_T2 B w k) t := by
    intro t ht k
    have htB : t ∈ Metric.ball 0 B.r_br := Metric.ball_subset_ball (min_le_right _ _) ht
    have hdet_t : (M t).det ≠ 0 := hr_det_sub (Metric.ball_subset_ball (min_le_left _ _) ht)
    have hMd : ∀ r j, DifferentiableAt ℂ (fun w => M w r j) t := by
      intro r j; fin_cases r
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact mon3_1_differentiableAt j.succ (B.hyp_diff 0 t htB) (B.hz_diff 0 t htB)
      · exact mon3_1_differentiableAt j.succ (B.hyp_diff 1 t htB) (B.hz_diff 1 t htB)
      · exact mon3_1_differentiableAt j.succ (B.hyp_diff 2 t htB) (B.hz_diff 2 t htB)
    have hrh : ∀ r, DifferentiableAt ℂ (fun w => rhs w r) t := by
      intro r; fin_cases r
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact ((B.hz_diff 0 t htB).pow 3).const_mul (-4)
      · exact ((B.hz_diff 1 t htB).pow 3).const_mul (-4)
      · exact ((B.hz_diff 2 t htB).pow 3).const_mul (-4)
    have hsd := solveLinear9_differentiableAt M rhs t hMd hrh hdet_t
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [H_T2]
    · simpa [H_T2] using differentiableAt_pi.mp hsd i
  have hH_van_rH : ∀ t ∈ Metric.ball 0 r_H,
      (∀ m : Fin 6, evalV3 (H_T2 B t) (R_pt_T2 m).1 (R_pt_T2 m).2 1 = 0) ∧
      (∀ l : Fin 3, evalV3 (H_T2 B t) 1 (B.yp_br l t) (B.z_br l t) = 0) := by
    intro t ht
    have hdet_t : (M t).det ≠ 0 := hr_det_sub (Metric.ball_subset_ball (min_le_left _ _) ht)
    rw [← M_T2_mulVec_iff (fun l => (B.yp_br l t, B.z_br l t)) (H_T2 B t)]
    have hH0_t : H_T2 B t 0 = 4 := Fin.cons_zero 4 _
    have hH_succ : (fun k : Fin 9 => H_T2 B t k.succ) = solveLinear9 (M t) (rhs t) :=
      funext fun k => Fin.cons_succ 4 _ k
    have hrhs_eq : rhs t = fun r => -H_T2 B t 0 * (match r with
        | 0 | 1 | 2 | 3 | 4 | 5 => (1 : ℂ)
        | 6 => (B.z_br 0 t) ^ 3 | 7 => (B.z_br 1 t) ^ 3 | 8 => (B.z_br 2 t) ^ 3) := by
      ext r; fin_cases r <;> simp [rhs, rhs_T2_vec, hH0_t]
    rw [hH_succ, ← hrhs_eq]
    exact solveLinear9_mulVec hdet_t (rhs t)
  -- Prove HasDerivAt (fun w => H_T2 B w k) (v1_T2 k) 0!
  have hH_d0 : ∀ k : Fin 10, HasDerivAt (fun w => H_T2 B w k) (v1_T2 k) 0 := by
    let dH : Fin 10 → ℂ := fun k => deriv (fun w => H_T2 B w k) 0
    have hdH_has : ∀ k, HasDerivAt (fun w => H_T2 B w k) (dH k) 0 := fun k =>
      (hH_diff_rH 0 (Metric.mem_ball_self hr_H) k).hasDerivAt
    have hdH0 : dH 0 = 0 := by
      have hconst : (fun w => H_T2 B w 0) = fun _ => (4 : ℂ) := funext fun _ => Fin.cons_zero 4 _
      dsimp only [dH]; rw [hconst, deriv_const]
    have hdH_R : ∀ m : Fin 6, evalV3 (dH - v1_T2) (R_pt_T2 m).1 (R_pt_T2 m).2 1 = 0 := by
      intro m
      have hsum_d : HasDerivAt (fun w => evalV3 (H_T2 B w) (R_pt_T2 m).1 (R_pt_T2 m).2 1)
          (evalV3 dH (R_pt_T2 m).1 (R_pt_T2 m).2 1) 0 := by
        simp_rw [evalV3_eq_sum_mon3]
        exact HasDerivAt.fun_sum fun k _ => (hdH_has k).mul_const _
      have hev0 : (fun w => evalV3 (H_T2 B w) (R_pt_T2 m).1 (R_pt_T2 m).2 1) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds 0 hr_H] with w hw using (hH_van_rH w hw).1 m
      have hd0_m : evalV3 dH (R_pt_T2 m).1 (R_pt_T2 m).2 1 = 0 :=
        hsum_d.unique ((hasDerivAt_const 0 (0 : ℂ)).congr_of_eventuallyEq hev0)
      have hv1_m := R_pt_T2_v1 m
      unfold evalV3 at hd0_m hv1_m ⊢
      simp only [Pi.sub_apply]
      linear_combination hd0_m - hv1_m
    have hdH_Q : ∀ l : Fin 3, evalV3 (dH - v1_T2) 1 (yp0_T2 l) (z0_T2 l) = 0 := by
      intro l
      have hcd_all : HasDerivAt (fun w => evalV3 (H_T2 B w) 1 (B.yp_br l w) (B.z_br l w))
          (evalV3 dH 1 (yp0_T2 l) (z0_T2 l) +
           evalV3Dy H0_T2 1 (yp0_T2 l) (z0_T2 l) * dyp0_T2 l +
           evalV3Dz H0_T2 1 (yp0_T2 l) (z0_T2 l) * dz0_T2 l) 0 := by
        have hy := B.hyp_d0 l; have hz := B.hz_d0 l
        unfold evalV3 evalV3Dy evalV3Dz
        have h1 := ((((((((((hdH_has 0).mul (hz.pow 3)).add
          (((hdH_has 1).mul hy).mul (hz.pow 2))).add
          (((hdH_has 2).mul (hy.pow 2)).mul hz)).add
          ((hdH_has 3).mul (hy.pow 3))).add
          ((hdH_has 4).mul (hz.pow 2))).add
          (((hdH_has 5).mul hy).mul hz)).add
          ((hdH_has 6).mul (hy.pow 2))).add
          ((hdH_has 7).mul hz)).add
          ((hdH_has 8).mul hy)).add
          (hdH_has 9)
        refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
          simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring)).congr_deriv ?_
        simp only [Pi.mul_apply, Pi.pow_apply, H_T2_zero B, B.hyp_0 l, B.hz_0 l]
        ring
      have hev0 : (fun w => evalV3 (H_T2 B w) 1 (B.yp_br l w) (B.z_br l w)) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds 0 hr_H] with w hw using (hH_van_rH w hw).2 l
      have h0_l := hcd_all.unique ((hasDerivAt_const 0 (0 : ℂ)).congr_of_eventuallyEq hev0)
      have hv1_l := v1_T2_tangent_at_Q0 l
      unfold evalV3 at h0_l hv1_l ⊢
      simp only [Pi.sub_apply]
      linear_combination h0_l - hv1_l
    have hmul0 : (M_T2_mat (fun l => (yp0_T2 l, z0_T2 l))).mulVec (fun k => (dH - v1_T2) k.succ) = 0 := by
      have hiff := (M_T2_mulVec_iff (fun l => (yp0_T2 l, z0_T2 l)) (dH - v1_T2)).mpr ⟨hdH_R, hdH_Q⟩
      have h0sub : (dH - v1_T2) 0 = 0 := by simp [hdH0, v1_T2]
      rw [hiff]; ext r; fin_cases r <;> simp [h0sub]
    have hdiff0 : (fun k : Fin 9 => (dH - v1_T2) k.succ) = 0 := by
      rw [solveLinear9_unique M0_T2_det_ne_zero hmul0]
      simp [solveLinear9]
    intro k
    refine (hdH_has k).congr_deriv ?_
    refine Fin.cases ?_ (fun i => ?_) k
    · exact hdH0
    · exact sub_eq_zero.mp (congrFun hdiff0 i)
  have hH_strict_d0 : ∀ k : Fin 10, HasStrictDerivAt (fun w => H_T2 B w k) (v1_T2 k) 0 := fun k => by
    obtain ⟨d, hd⟩ := hH_strict0 k
    have heq : d = v1_T2 k := hd.hasDerivAt.unique (hH_d0 k)
    rwa [heq] at hd
  -- Implicit branches s_j(t) around (0, 0) for j = 0, 1, 2
  let dLs : Fin 3 → ℂ := ![1, -2, 12]
  let ds0 : Fin 3 → ℂ := ![0, -1, 1]
  have hs_branch : ∀ j : Fin 3,
      ∃ (rj : ℝ) (sj : ℂ → ℂ), 0 < rj ∧ rj ≤ r_H ∧ sj 0 = 0 ∧
        HasStrictDerivAt sj (ds0 j) 0 ∧
        ∀ t ∈ Metric.ball 0 rj,
          sj t ∈ Metric.ball 0 C.r₀ ∧
          evalV3 (H_T2 B t) (C.γ j (sj t) 0) (C.γ j (sj t) 1) (C.γ j (sj t) 2) = 0 ∧
          (evalV3 (H_T2 B t) (C.γ j 0 0) (C.γ j 0 1) (C.γ j 0 2) = 0 → sj t = 0) ∧
          DifferentiableAt ℂ sj t := by
    intro j
    let Gj : ℂ × ℂ → ℂ := fun p => evalV3 (H_T2 B p.1) (C.γ j p.2 0) (C.γ j p.2 1) (C.γ j p.2 2)
    have hγ_sd : ∀ (t s : ℂ), s ∈ Metric.ball 0 C.r₀ →
        ∀ k : Fin 10, HasStrictDerivAt (fun u => mon3 k (C.γ j u 0) (C.γ j u 1) (C.γ j u 2))
          (deriv (fun u => mon3 k (C.γ j u 0) (C.γ j u 1) (C.γ j u 2)) s) s := fun _ s hs k => by
      have hcd : ContDiffAt ℂ (1 : ℕ∞) (fun u => mon3 k (C.γ j u 0) (C.γ j u 1) (C.γ j u 2)) s :=
        ((C.mon3_γ_smooth k j).of_le (by simp)).contDiffAt (Metric.isOpen_ball.mem_nhds hs)
      exact hcd.hasStrictDerivAt (hcd.differentiableAt one_ne_zero).hasDerivAt one_ne_zero
    let Lt : ℂ → ℂ → ℂ := fun t s =>
      ∑ k : Fin 10, deriv (fun w => H_T2 B w k) t * mon3 k (C.γ j s 0) (C.γ j s 1) (C.γ j s 2)
    let Ls : ℂ → ℂ → ℂ := fun t s =>
      ∑ k : Fin 10, H_T2 B t k * deriv (fun u => mon3 k (C.γ j u 0) (C.γ j u 1) (C.γ j u 2)) s
    have hGj_fd : ∀ p : ℂ × ℂ, p.1 ∈ Metric.ball 0 r_H → p.2 ∈ Metric.ball 0 C.r₀ →
        HasFDerivAt Gj
          ((Lt p.1 p.2 • ContinuousLinearMap.id ℂ ℂ).comp (ContinuousLinearMap.fst ℂ ℂ ℂ) +
           Ls p.1 p.2 • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
      intro ⟨t, s⟩ ht hs
      have hrew : Gj = fun q : ℂ × ℂ => ∑ k : Fin 10, H_T2 B q.1 k * mon3 k (C.γ j q.2 0) (C.γ j q.2 1) (C.γ j q.2 2) := by
        ext q; exact evalV3_eq_sum_mon3 _ _ _ _
      rw [hrew]
      have hterm : ∀ k : Fin 10,
          HasFDerivAt (fun q : ℂ × ℂ => H_T2 B q.1 k * mon3 k (C.γ j q.2 0) (C.γ j q.2 1) (C.γ j q.2 2))
            ((deriv (fun w => H_T2 B w k) t * mon3 k (C.γ j s 0) (C.γ j s 1) (C.γ j s 2)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
             (H_T2 B t k * deriv (fun u => mon3 k (C.γ j u 0) (C.γ j u 1) (C.γ j u 2)) s) • ContinuousLinearMap.snd ℂ ℂ ℂ) (t, s) := by
        intro k
        have h1 := ((hH_diff_rH t ht k).hasDerivAt.hasFDerivAt).comp (t, s) (hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ))
        have h2 := ((hγ_sd t s hs k).hasDerivAt.hasFDerivAt).comp (t, s) (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ))
        refine (h1.mul h2).congr_fderiv ?_
        apply ContinuousLinearMap.ext; rintro ⟨dt, ds⟩
        simp [smul_eq_mul]; ring
      refine (HasFDerivAt.fun_sum fun k _ => hterm k).congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨dt, ds⟩
      simp only [sum_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply,
        smul_apply, smul_eq_mul, Lt, Ls, Finset.sum_add_distrib, Finset.sum_mul]
    have hGj_strict0 : HasStrictFDerivAt Gj
        ((Lt 0 0 • ContinuousLinearMap.id ℂ ℂ).comp (ContinuousLinearMap.fst ℂ ℂ ℂ) +
         Ls 0 0 • ContinuousLinearMap.snd ℂ ℂ ℂ) (0, 0) := by
      have hrew : Gj = fun q : ℂ × ℂ => ∑ k : Fin 10, H_T2 B q.1 k * mon3 k (C.γ j q.2 0) (C.γ j q.2 1) (C.γ j q.2 2) := by
        ext q; exact evalV3_eq_sum_mon3 _ _ _ _
      rw [hrew]
      have hterm : ∀ k : Fin 10,
          HasStrictFDerivAt (fun q : ℂ × ℂ => H_T2 B q.1 k * mon3 k (C.γ j q.2 0) (C.γ j q.2 1) (C.γ j q.2 2))
            ((deriv (fun w => H_T2 B w k) 0 * mon3 k (C.γ j 0 0) (C.γ j 0 1) (C.γ j 0 2)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
             (H_T2 B 0 k * deriv (fun u => mon3 k (C.γ j u 0) (C.γ j u 1) (C.γ j u 2)) 0) • ContinuousLinearMap.snd ℂ ℂ ℂ) (0, 0) := by
        intro k
        have hd_eq : deriv (fun w => H_T2 B w k) 0 = v1_T2 k := (hH_d0 k).deriv
        have h1 := ((hH_strict_d0 k).hasStrictFDerivAt).comp ((0 : ℂ), (0 : ℂ)) (hasStrictFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ))
        have h2 := ((hγ_sd 0 0 (Metric.mem_ball_self C.hr₀) k).hasStrictFDerivAt).comp ((0 : ℂ), (0 : ℂ))
          (hasStrictFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ))
        refine (h1.mul h2).congr_fderiv ?_
        apply ContinuousLinearMap.ext; rintro ⟨dt, ds⟩
        simp [hd_eq, smul_eq_mul]; ring
      have hsum_s := HasStrictFDerivAt.sum (𝕜 := ℂ) (u := (Finset.univ : Finset (Fin 10)))
        (A := fun k (q : ℂ × ℂ) => H_T2 B q.1 k * mon3 k (C.γ j q.2 0) (C.γ j q.2 1) (C.γ j q.2 2))
        (A' := fun k =>
          (deriv (fun w => H_T2 B w k) 0 * mon3 k (C.γ j 0 0) (C.γ j 0 1) (C.γ j 0 2)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
          (H_T2 B 0 k * deriv (fun u => mon3 k (C.γ j u 0) (C.γ j u 1) (C.γ j u 2)) 0) • ContinuousLinearMap.snd ℂ ℂ ℂ)
        fun k _ => hterm k
      refine hsum_s.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨dt, ds⟩
      simp only [sum_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply,
        smul_apply, smul_eq_mul, Lt, Ls, Finset.sum_add_distrib, Finset.sum_mul]
    have hLt0 : Lt 0 0 = evalV3 v1_T2 (C.γ j 0 0) (C.γ j 0 1) (C.γ j 0 2) := by
      dsimp only [Lt]; rw [evalV3_eq_sum_mon3]
      refine Finset.sum_congr rfl fun k _ => by rw [(hH_d0 k).deriv]
    have hLs0 : Ls 0 0 = dLs j := by
      have hderiv_sum : HasDerivAt (fun u => evalV3 H0_T2 (C.γ j u 0) (C.γ j u 1) (C.γ j u 2)) (Ls 0 0) 0 := by
        dsimp only [Ls]; simp_rw [evalV3_eq_sum_mon3, H_T2_zero B]
        exact HasDerivAt.fun_sum fun k _ =>
          ((hγ_sd 0 0 (Metric.mem_ball_self C.hr₀) k).hasDerivAt).const_mul (H0_T2 k)
      have hw0' : HasDerivAt C.w₀ 0 0 :=
        ((C.hw0_sm.differentiableOn (by simp)).differentiableAt (Metric.ball_mem_nhds 0 C.hr₀)).hasDerivAt.congr_deriv C.hw0_d0
      have hw1' : HasDerivAt C.w₁ 0 0 :=
        ((C.hw1_sm.differentiableOn (by simp)).differentiableAt (Metric.ball_mem_nhds 0 C.hr₀)).hasDerivAt.congr_deriv C.hw1_d0
      match j with
      | 0 =>
        have hdirect : HasDerivAt (fun u => evalV3 H0_T2 1 u (C.w₀ u)) 1 0 := by
          unfold evalV3 H0_T2
          have hid := hasDerivAt_id (0 : ℂ)
          have h1 := ((((((hw0'.pow 3).const_mul (4 : ℂ)).add
            ((hid.const_mul 1).mul (hw0'.pow 2))).add
            (((hid.pow 2).const_mul (-2)).mul hw0')).add
            ((hid.const_mul (-2)).mul hw0')).add
            (hw0'.const_mul (-2))).add
            (hid.const_mul 1)
          refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp)).congr_deriv ?_
          simp [C.hw0_0]
        exact hderiv_sum.unique hdirect
      | 1 =>
        have hdirect : HasDerivAt (fun u => evalV3 H0_T2 (C.w₁ u) 1 u) (-2) 0 := by
          unfold evalV3 H0_T2
          have hid := hasDerivAt_id (0 : ℂ)
          have h1 := (((((hid.pow 3).const_mul (4 : ℂ)).add
            ((hid.pow 2).const_mul 1)).add
            (hid.const_mul (-2))).add
            ((hw1'.const_mul (-2)).mul hid)).add
            ((((hw1'.pow 2).const_mul (-2)).mul hid).add
            ((hw1'.pow 2).const_mul 1))
          refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp; ring)).congr_deriv ?_
          simp [C.hw1_0]
        exact hderiv_sum.unique hdirect
      | 2 =>
        have hdirect := hasDerivAt_evalV3_gamma2 C H0_T2
        exact (hderiv_sum.unique hdirect).trans (by simp [evalV3Dy, evalV3Dz, H0_T2, dLs]; norm_num)
    have hGj0 : Gj (0, 0) = 0 := by
      dsimp only [Gj]; rw [H_T2_zero B]
      match j with
      | 0 => simp [CanonicalCharts.γ, C.hw0_0, evalV3, H0_T2]
      | 1 => simp [CanonicalCharts.γ, C.hw1_0, evalV3, H0_T2]
      | 2 => simp [CanonicalCharts.γ, C.hw2_0, evalV3, H0_T2]; norm_num
    have hLs0_ne : Ls 0 0 ≠ 0 := by
      rw [hLs0]; match j with | 0 => simp [dLs] | 1 => simp [dLs] | 2 => simp [dLs]
    obtain ⟨r1, δ1, sj, hr1, hδ1, hsj0, hsj_eq, hsj_uniq, hsj_strict, hsj_fd⟩ :=
      holo_implicit_param Gj (0 : ℂ) (0 : ℂ)
        (Lt 0 0 • ContinuousLinearMap.id ℂ ℂ) (Ls 0 0) hGj_strict0 hGj0 hLs0_ne
    have hsj_sd : HasStrictDerivAt sj (ds0 j) 0 := by
      refine hsj_strict.hasStrictDerivAt.congr_deriv ?_
      change -(Ls 0 0)⁻¹ * (Lt 0 0 * 1) = ds0 j
      rw [hLs0, hLt0, mul_one]
      match j with
      | 0 => simp [CanonicalCharts.γ, C.hw0_0, evalV3, v1_T2, dLs, ds0]
      | 1 => simp [CanonicalCharts.γ, C.hw1_0, evalV3, v1_T2, dLs, ds0]
      | 2 => simp [CanonicalCharts.γ, C.hw2_0, evalV3, v1_T2, dLs, ds0]; norm_num
    have hsj_cont : ContinuousAt sj 0 := hsj_strict.continuousAt
    obtain ⟨r2, hr2, hr2_sub⟩ := Metric.mem_nhds_iff.mp
      (hsj_cont.preimage_mem_nhds (by rw [hsj0]; exact Metric.ball_mem_nhds 0 C.hr₀))
    have hLs_cont : ContinuousAt (fun t => Ls t (sj t)) 0 := by
      dsimp only [Ls]
      have hterm_c : ∀ k : Fin 10, ContinuousAt
          (fun t => H_T2 B t k * deriv (fun v => mon3 k (C.γ j v 0) (C.γ j v 1) (C.γ j v 2)) (sj t)) 0 := fun k => by
        have h1 : ContinuousAt (fun t => H_T2 B t k) 0 := (hH_strict_d0 k).hasDerivAt.continuousAt
        have h2 : ContinuousAt (fun u => deriv (fun v => mon3 k (C.γ j v 0) (C.γ j v 1) (C.γ j v 2)) u) 0 := by
          have hcd := ((C.mon3_γ_smooth k j).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuousOn_deriv_of_isOpen Metric.isOpen_ball le_rfl
          exact hcd.continuousAt (Metric.ball_mem_nhds 0 C.hr₀)
        have h2' : ContinuousAt (fun t => deriv (fun v => mon3 k (C.γ j v 0) (C.γ j v 1) (C.γ j v 2)) (sj t)) 0 :=
          ContinuousAt.comp (g := fun u => deriv (fun v => mon3 k (C.γ j v 0) (C.γ j v 1) (C.γ j v 2)) u)
            (f := sj) (by rwa [hsj0]) hsj_cont
        exact h1.mul h2'
      fun_prop
    obtain ⟨r3, hr3, hr3_sub⟩ := Metric.mem_nhds_iff.mp
      (hLs_cont.preimage_mem_nhds (isOpen_ne.mem_nhds (by simpa [hsj0] using hLs0_ne)))
    let rj := min (min r1 r2) (min r3 r_H)
    refine ⟨rj, sj, lt_min (lt_min hr1 hr2) (lt_min hr3 hr_H),
      le_trans (min_le_right _ _) (min_le_right _ _), hsj0, hsj_sd, fun t ht => ?_⟩
    have ht1 : t ∈ Metric.ball 0 r1 :=
      Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) ht
    have ht2 : t ∈ Metric.ball 0 r2 :=
      Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)) ht
    have ht3 : t ∈ Metric.ball 0 r3 :=
      Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) ht
    have htH : t ∈ Metric.ball 0 r_H :=
      Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) ht
    refine ⟨hr2_sub ht2, (hsj_eq t ht1).1, fun h0 => ?_, ?_⟩
    · exact (hsj_uniq t ht1 0 (by simpa using hδ1) h0).symm
    · exact (hsj_fd t ht1 _ _ (hr3_sub ht3) (hGj_fd (t, sj t) htH (hr2_sub ht2))).differentiableAt
  choose rsj sj hrsj hrsj_le hsj0 hsj_sd hsj_prop using hs_branch
  let s : ℂ → (Fin 3 → ℂ) := fun t j => sj j t
  -- Now collect all remaining small-ball open conditions around 0!
  obtain ⟨r_w0, hr_w0, hr_w0_le, hw0_bd⟩ := w0_quad_bound C
  -- s0(t) = o(t) and s1(t) ~ -t give s1(t) ≠ 0 and 4*‖s0(t)‖ < ‖s1(t)‖ for small t ≠ 0!
  have hs0_o : ∀ᶠ t in 𝓝 (0 : ℂ), ‖sj 0 t‖ ≤ (1 / 16 : ℝ) * ‖t‖ := by
    have ho := (hsj_sd 0).hasDerivAt.isLittleO.bound (show (0 : ℝ) < 1 / 16 by norm_num)
    filter_upwards [ho] with t ht
    simpa [hsj0 0, ds0] using ht
  have hs1_lb : ∀ᶠ t in 𝓝 (0 : ℂ), (1 / 2 : ℝ) * ‖t‖ ≤ ‖sj 1 t‖ := by
    have ho := (hsj_sd 1).hasDerivAt.isLittleO.bound (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [ho] with t ht
    simp only [hsj0 1, ds0, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, smul_eq_mul,
      mul_neg, mul_one, sub_neg_eq_add] at ht
    have hrev := norm_sub_norm_le (-t) (sj 1 t)
    have hrew : -t - sj 1 t = -(sj 1 t + t) := by ring
    rw [hrew, norm_neg, norm_neg] at hrev
    linarith
  have hs0_rw0 : { t | sj 0 t ∈ Metric.ball 0 r_w0 } ∈ 𝓝 (0 : ℂ) :=
    (hsj_sd 0).hasDerivAt.continuousAt.preimage_mem_nhds (by rw [hsj0 0]; exact Metric.ball_mem_nhds 0 hr_w0)
  have hH_cont : ContinuousAt (H_T2 B) 0 := continuousAt_pi.mpr fun k => (hH_strict_d0 k).hasDerivAt.continuousAt
  have hD_nhds : { t | (cubicDetPoly (H_T2 B t)).eval 0 ≠ 0 } ∈ 𝓝 (0 : ℂ) :=
    ((cubicDetPoly_eval_continuous 0).continuousAt.comp hH_cont).preimage_mem_nhds
      (isOpen_ne.mem_nhds (show (cubicDetPoly (H_T2 B 0)).eval 0 ≠ 0 by
        rw [H_T2_zero B, cubicDetPoly_H0_T2_eval_zero]; norm_num))
  have hP2_nhds : { t | evalV3 (H_T2 B t) 1 1 0 ≠ 0 } ∈ 𝓝 (0 : ℂ) := by
    have hc : ContinuousAt (fun t => evalV3 (H_T2 B t) 1 1 0) 0 := by
      have hk : ∀ k : Fin 10, ContinuousAt (fun t => H_T2 B t k) 0 := fun k => (hH_strict_d0 k).hasDerivAt.continuousAt
      unfold evalV3; fun_prop
    exact hc.preimage_mem_nhds (isOpen_ne.mem_nhds (by rw [H_T2_zero B]; simp [evalV3, H0_T2]))
  have hP0dy_nhds : { t | evalV3Dy (H_T2 B t) 1 0 0 ≠ 0 } ∈ 𝓝 (0 : ℂ) := by
    have hc : ContinuousAt (fun t => evalV3Dy (H_T2 B t) 1 0 0) 0 := by
      have hrew : (fun t => evalV3Dy (H_T2 B t) 1 0 0) = fun t => H_T2 B t 8 := by
        ext t; simp [evalV3Dy]
      rw [hrew]; exact (hH_strict_d0 8).hasDerivAt.continuousAt
    exact hc.preimage_mem_nhds (isOpen_ne.mem_nhds (by rw [H_T2_zero B]; simp [evalV3Dy, H0_T2]))
  let y10 : Fin 10 → ℂ → ℂ := fun j t =>
    match j with
    | 0 => (R_pt_T2 0).2 | 1 => (R_pt_T2 1).2 | 2 => (R_pt_T2 2).2
    | 3 => (R_pt_T2 3).2 | 4 => (R_pt_T2 4).2 | 5 => (R_pt_T2 5).2
    | 6 => (B.Q_aff 0 t).2 | 7 => (B.Q_aff 1 t).2 | 8 => (B.Q_aff 2 t).2
    | 9 => (C.aff 2 (sj 2 t)).2
  have hy10_0 : ∀ j : Fin 10, y10 j 0 = yBase10_T2 j := fun j => by
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp [y10, T2BranchData.Q_aff, B.hyp_0, B.hz_0, yBase10_T2, yQ0_T2]
    · simp [y10, T2BranchData.Q_aff, B.hyp_0, B.hz_0, yBase10_T2, yQ0_T2]
    · simp [y10, T2BranchData.Q_aff, B.hyp_0, B.hz_0, yBase10_T2, yQ0_T2]
    · simp [y10, CanonicalCharts.aff, hsj0 2, C.hw2_0, yBase10_T2]
  have hy10_cont : ∀ j : Fin 10, ContinuousAt (y10 j) 0 := fun j => by
    fin_cases j
    · exact continuousAt_const
    · exact continuousAt_const
    · exact continuousAt_const
    · exact continuousAt_const
    · exact continuousAt_const
    · exact continuousAt_const
    · exact (B.hyp_strict0 0).hasDerivAt.continuousAt.div (B.hz_strict0 0).hasDerivAt.continuousAt (by rw [B.hz_0]; exact z0_T2_ne_zero 0)
    · exact (B.hyp_strict0 1).hasDerivAt.continuousAt.div (B.hz_strict0 1).hasDerivAt.continuousAt (by rw [B.hz_0]; exact z0_T2_ne_zero 1)
    · exact (B.hyp_strict0 2).hasDerivAt.continuousAt.div (B.hz_strict0 2).hasDerivAt.continuousAt (by rw [B.hz_0]; exact z0_T2_ne_zero 2)
    · have hw2c : ContinuousAt (fun t => C.w₂ (sj 2 t)) 0 :=
        ContinuousAt.comp (f := sj 2) (by rw [hsj0 2]; exact C.hw2_sm.continuousOn.continuousAt (Metric.ball_mem_nhds 0 C.hr₀))
          (hsj_sd 2).hasDerivAt.continuousAt
      exact (continuousAt_const.add (hsj_sd 2).hasDerivAt.continuousAt).div hw2c (by rw [hsj0 2, C.hw2_0]; exact one_ne_zero)
  have hy10_nhds : { t | Function.Injective (fun j : Fin 10 => y10 j t) ∧
      (∀ j : Fin 10, ‖y10 j t‖ < 60) ∧ (∀ j : Fin 10, qfDiscY (y10 j t) ≠ 0) } ∈ 𝓝 (0 : ℂ) := by
    have hpair : ∀ p : Fin 10 × Fin 10, p.1 ≠ p.2 → { t | y10 p.1 t ≠ y10 p.2 t } ∈ 𝓝 (0 : ℂ) := fun p hp =>
      Filter.mem_of_superset (((hy10_cont p.1).sub (hy10_cont p.2)).preimage_mem_nhds
        (isOpen_ne.mem_nhds (sub_ne_zero.mpr (show y10 p.1 0 ≠ y10 p.2 0 by
          rw [hy10_0, hy10_0]; exact fun h => hp (yBase10_T2_injective h)))))
        fun t ht => sub_ne_zero.mp ht
    have h1 : { t | ∀ j₁ j₂ : Fin 10, j₁ ≠ j₂ → y10 j₁ t ≠ y10 j₂ t } ∈ 𝓝 (0 : ℂ) := by
      have hf := (Filter.biInter_finset_mem (Finset.univ.filter fun p : Fin 10 × Fin 10 => p.1 ≠ p.2)).mpr
        (fun p hp => hpair p (Finset.mem_filter.mp hp).2)
      exact Filter.mem_of_superset hf fun t ht j₁ j₂ hne => by
        simp only [Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact ht (j₁, j₂) hne
    have h2 : { t | ∀ j : Fin 10, ‖y10 j t‖ < 60 } ∈ 𝓝 (0 : ℂ) := by
      have hf := (Filter.biInter_finset_mem (Finset.univ : Finset (Fin 10))).mpr fun j _ =>
        (hy10_cont j).norm.preimage_mem_nhds
          (Iio_mem_nhds (show ‖y10 j 0‖ < 60 by rw [hy10_0 j]; linarith [yBase10_T2_norm_lt_50 j]))
      exact Filter.mem_of_superset hf fun t ht j => by simp only [Set.mem_iInter] at ht; exact ht j (Finset.mem_univ j)
    have h3 : { t | ∀ j : Fin 10, qfDiscY (y10 j t) ≠ 0 } ∈ 𝓝 (0 : ℂ) := by
      have hf := (Filter.biInter_finset_mem (Finset.univ : Finset (Fin 10))).mpr fun j _ =>
        (qfDiscY_continuous.continuousAt.comp (hy10_cont j)).preimage_mem_nhds
          (isOpen_ne.mem_nhds (show qfDiscY (y10 j 0) ≠ 0 by rw [hy10_0 j]; exact yBase10_T2_qfDiscY_ne j))
      exact Filter.mem_of_superset hf fun t ht j => by simp only [Set.mem_iInter] at ht; exact ht j (Finset.mem_univ j)
    exact Filter.mem_of_superset (Filter.inter_mem h1 (Filter.inter_mem h2 h3))
      fun t ⟨hi, hb, hd⟩ => ⟨fun j₁ j₂ hEq => by by_contra hne; exact hi j₁ j₂ hne hEq, hb, hd⟩
  have hall := Filter.inter_mem hs0_o (Filter.inter_mem hs1_lb (Filter.inter_mem hs0_rw0
    (Filter.inter_mem hD_nhds (Filter.inter_mem hP2_nhds (Filter.inter_mem hP0dy_nhds hy10_nhds)))))
  obtain ⟨r_all, hr_all, hr_all_sub⟩ := Metric.mem_nhds_iff.mp hall
  let δ := min r_all (min (min (rsj 0) (rsj 1)) (min (rsj 2) r_H))
  have hδ : 0 < δ := lt_min hr_all (lt_min (lt_min (hrsj 0) (hrsj 1)) (lt_min (hrsj 2) hr_H))
  have hδ_le_rH : δ ≤ r_H := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδ_le_B : δ ≤ B.r_br := le_trans hδ_le_rH (min_le_right _ _)
  have ht_rsj : ∀ j : Fin 3, ∀ t ∈ Metric.ball (0 : ℂ) δ, t ∈ Metric.ball (0 : ℂ) (rsj j) := fun j t ht => by
    fin_cases j
    · exact Metric.ball_subset_ball (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))) ht
    · exact Metric.ball_subset_ball (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))) ht
    · exact Metric.ball_subset_ball (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))) ht
  refine ⟨⟨B, δ, hδ, hδ_le_B, H_T2 B, fun _ => rfl, H_T2_zero B,
    fun t ht k => hH_diff_rH t (Metric.ball_subset_ball hδ_le_rH ht) k,
    hH_d0,
    fun t ht m => (hH_van_rH t (Metric.ball_subset_ball hδ_le_rH ht)).1 m,
    fun t ht l => (hH_van_rH t (Metric.ball_subset_ball hδ_le_rH ht)).2 l,
    fun t ht => (hr_all_sub (Metric.ball_subset_ball (min_le_left _ _) ht)).2.2.2.1,
    fun t ht => (hr_all_sub (Metric.ball_subset_ball (min_le_left _ _) ht)).2.2.2.2.1,
    fun t ht => (hr_all_sub (Metric.ball_subset_ball (min_le_left _ _) ht)).2.2.2.2.2.1,
    s,
    by ext j; exact hsj0 j,
    ⟨(hsj_sd 0).hasDerivAt, (hsj_sd 1).hasDerivAt, (hsj_sd 2).hasDerivAt⟩,
    fun t ht j => (hsj_prop j t (ht_rsj j t ht)).2.2.2,
    fun t ht j => (hsj_prop j t (ht_rsj j t ht)).1,
    fun t ht j => (hsj_prop j t (ht_rsj j t ht)).2.1,
    fun t ht h0 => (hsj_prop 0 t (ht_rsj 0 t ht)).2.2.1 (by simpa [CanonicalCharts.γ, C.hw0_0] using h0),
    fun t ht h0 => (hsj_prop 1 t (ht_rsj 1 t ht)).2.2.1 (by simpa [CanonicalCharts.γ, C.hw1_0] using h0),
    fun t ht ht0 => ?_,
    fun t ht ht0 hs0_ne => ?_,
    fun t ht => (hr_all_sub (Metric.ball_subset_ball (min_le_left _ _) ht)).2.2.2.2.2.2.1,
    fun t ht => (hr_all_sub (Metric.ball_subset_ball (min_le_left _ _) ht)).2.2.2.2.2.2.2.1,
    fun t ht => (hr_all_sub (Metric.ball_subset_ball (min_le_left _ _) ht)).2.2.2.2.2.2.2.2⟩⟩
  · -- hs1_ne
    have hlb : (1 / 2 : ℝ) * ‖t‖ ≤ ‖sj 1 t‖ := (hr_all_sub (Metric.ball_subset_ball (min_le_left _ _) ht)).2.1
    intro h0
    dsimp [s] at h0; rw [h0, norm_zero] at hlb
    have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
    linarith
  · -- hs01_sep
    have hm := hr_all_sub (Metric.ball_subset_ball (min_le_left _ _) ht)
    have h0_le : ‖sj 0 t‖ ≤ (1 / 16 : ℝ) * ‖t‖ := hm.1
    have h1_ge : (1 / 2 : ℝ) * ‖t‖ ≤ ‖sj 1 t‖ := hm.2.1
    have hw_le : ‖C.w₀ (sj 0 t)‖ ≤ 4 * ‖sj 0 t‖ ^ 2 := hw0_bd (sj 0 t) hm.2.2.1
    have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
    have hs0_pos : 0 < ‖sj 0 t‖ := norm_pos_iff.mpr hs0_ne
    have hs1_ne : sj 1 t ≠ 0 := fun h => by rw [h, norm_zero] at h1_ge; linarith
    have hw0_ne : C.w₀ (sj 0 t) ≠ 0 := (C.hw0_nz (sj 0 t) (hsj_prop 0 t (ht_rsj 0 t ht)).1 hs0_ne).1
    intro hEq
    dsimp only [s] at hEq
    have hmul : sj 0 t * sj 1 t = C.w₀ (sj 0 t) := by
      rw [div_eq_div_iff hw0_ne hs1_ne, one_mul] at hEq; exact hEq
    have hnorm := congrArg norm hmul
    rw [norm_mul] at hnorm
    have hstrict : 4 * ‖sj 0 t‖ ^ 2 < ‖sj 0 t‖ * ‖sj 1 t‖ := by nlinarith
    linarith

end BdmtvSplitCartan13.Stage3
