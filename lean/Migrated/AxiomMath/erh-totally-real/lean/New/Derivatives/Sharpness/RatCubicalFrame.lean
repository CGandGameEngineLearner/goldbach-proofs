import Lib.CM.Integrality.LogTheta
import New.Derivatives.Sharpness.FiveCopyFromCube
import New.Derivatives.Vacuum.RatLevelSurj

/-!
# Unconditional `k = ℚ` Witness of `HasCubicalFrameAt (P.thetaModel_rat D.towerExp) p`

**Next consumer:** `New.Derivatives.Sharpness.All` (LIVE on `Main.lean`), `FiveCopyFromCube`,
`H1CubicalCharacterBridge`, and `FiveCopyFromTate` (`C/END-28` non-vacuity / `k = ℚ` cubical frame).

## Contents

1. **§1. 1D Elliptic-Curve Theorem of the Cube (`New.CMLattice.theta_cube_mem_multiSeriesRing`):**
   for EVERY `C : New.CMLattice d` (`[PrimeSevenModEight d]`) and EVERY prime `p` (including
   `p = 2` and `p = d`), proves the exact closed-form integral cube quotient identity
   `θ(z₀+z₁+z₂) θ(z₀) θ(z₁) θ(z₂) = θ(z₀+z₁) θ(z₀+z₂) θ(z₁+z₂) * w`
   with `w = cubeNum / ((1 - x₀ x₁)(1 - x₀ x₂)(1 - x₁ x₂)) ∈ C.multiSeriesRing !![1,0,0;0,1,0;0,0,1]`,
   where
   `cubeNum = (1 - x₀ x₁) - x₂ (x₀ + x₁ + y₀ y₁ + a₁ (x₁ y₀ + x₀ y₁ + a₁ x₀ x₁)) - y₂ (x₁ y₀ + x₀ y₁ + a₁ x₀ x₁)`
   is totally symmetric in `(0, 1, 2)` and lies in `C.multiSeriesRing` via the curve equation
   `y² + a₁ x y = x³ + x` alone.
2. **§2. Unconditional `k = ℚ` `HasCubicalFrameAt` Witness (`ERH.GeometricSuppliers.hasCubicalFrameAt_thetaModel_rat`):**
   for EVERY `P : New.Parameters ℚ`, EVERY `D : New.Data P`, and EVERY prime `p` coprime to
   `P.q₁ D.towerExp` (split, inert, and `p = P.d`), proves
   `HasCubicalFrameAt (P.thetaModel_rat D.towerExp) p` unconditionally from:
   - `group`: `P.cmCurve.translatedY_add_mem_multiSeriesRing` (`LogTheta.lean`),
   - `cube`: `P.cmCurve.theta_cube_mem_multiSeriesRing` (§1) + cyclotomic `ℤ`-basis expansion of `ζ^j`,
   - `symm`: `P.cmCurve.theta_neg` (`ThetaSections.lean`, giving `U₁(-Z) = U₁(Z) * 1`).
-/

noncomputable section

open scoped Classical
open MvPowerSeries Finset Nat ComplexConjugate

/-! ## §1. 1D Elliptic-Curve Theorem of the Cube for `New.CMLattice.θ` -/

namespace New.CMLattice

section OneDimCube

variable {d p : ℕ} [Fact p.Prime] [PadicPlace p]

omit [PadicPlace p] in
/-- Auxiliary lemma: if `F : MvPowerSeries (Fin 3) ℂ_[p]` has `pderiv 2 F = 0` and vanishes at
`z₂ = 0` (`F.rescale ![1, 1, 0] = 0`), then `F = 0`. -/
private lemma eq_zero_of_pderiv_two_eq_zero_of_rescale {F : MvPowerSeries (Fin 3) ℂ_[p]}
    (hd : MvPowerSeries.pderiv (2 : Fin 3) F = 0)
    (h0 : F.rescale ![1, 1, 0] = 0) : F = 0 := by
  ext D
  induction hD : D 2 generalizing D with
  | zero =>
    have hc := congrArg (MvPowerSeries.coeff D) h0
    rw [MvPowerSeries.coeff_rescale, map_zero] at hc
    have hprod : (D.prod fun i k ↦ (![(1 : ℂ_[p]), 1, 0] i) ^ k) = 1 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      fin_cases i
      · simp
      · simp
      · exfalso; exact Finsupp.mem_support_iff.1 hi hD
    rw [hprod, one_mul] at hc
    exact hc
  | succ n ih =>
    set D' : Fin 3 →₀ ℕ := D - Finsupp.single 2 1
    have hadd : D' + Finsupp.single 2 1 = D := tsub_add_cancel_of_le (by
      intro i; by_cases hi : i = 2
      · subst hi; simp [hD]
      · simp [Finsupp.single_eq_of_ne hi])
    have hc := congrArg (MvPowerSeries.coeff D') hd
    rw [MvPowerSeries.coeff_pderiv, map_zero, hadd] at hc
    have hne : ((D' 2 + 1 : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    exact (_root_.mul_eq_zero.1 (by simpa [hadd, mul_comm] using hc)).resolve_left hne

omit [PadicPlace p] in
/-- Auxiliary lemma: if `F, G : MvPowerSeries (Fin 3) ℂ_[p]` satisfy `pderiv 2 F = pderiv 2 G` and
`F.rescale ![1, 1, 0] = G.rescale ![1, 1, 0]`, then `F = G`. -/
private lemma eq_of_pderiv_two_eq_of_rescale {F G : MvPowerSeries (Fin 3) ℂ_[p]}
    (hd : MvPowerSeries.pderiv (2 : Fin 3) F = MvPowerSeries.pderiv (2 : Fin 3) G)
    (h0 : F.rescale ![1, 1, 0] = G.rescale ![1, 1, 0]) : F = G :=
  sub_eq_zero.1 <| eq_zero_of_pderiv_two_eq_zero_of_rescale (by rw [map_sub, hd, sub_self])
    (by rw [map_sub, h0, sub_self])

/-- Auxiliary lemma: `pderiv 2` of `f.subst (linearSeries c)` for `f = taylorVia ιₚ C.θ` equals
`-c 2 • (f.subst (linearSeries c) * (d⁄dX C.negLogTheta).subst (linearSeries c))`. -/
private lemma pderiv_theta_subst_linearSeries (C : CMLattice d) {X : Type} [Fintype X]
    (c : X → ℂ_[p]) (j : X) :
    MvPowerSeries.pderiv j ((taylorVia ιₚ C.θ).subst (linearSeries c)) =
      -(c j • ((taylorVia ιₚ C.θ).subst (linearSeries c) *
        (PowerSeries.derivative C.negLogTheta).subst (linearSeries c))) := by
  rw [New.pderiv_subst_linearSeries, C.derivative_taylorVia_theta,
    ← PowerSeries.coe_substAlgHom (New.hasSubst_linearSeries c), map_neg, map_mul,
    PowerSeries.coe_substAlgHom, smul_neg]

/-- Abstract `[CommRing A]` polynomial identity for `N * Nneg` on `y² + a x y = x³ + x`. -/
private lemma poly_cubeNum_mul_neg {A : Type*} [CommRing A] {a x₀ y₀ x₁ y₁ x₂ y₂ : A}
    (hE0 : y₀ ^ 2 + a * x₀ * y₀ - x₀ ^ 3 - x₀ = 0)
    (hE1 : y₁ ^ 2 + a * x₁ * y₁ - x₁ ^ 3 - x₁ = 0)
    (hE2 : y₂ ^ 2 + a * x₂ * y₂ - x₂ ^ 3 - x₂ = 0) :
    let R01 := 1 - x₀ * x₁
    let Q01 := x₁ * y₀ + x₀ * y₁ + a * x₀ * x₁
    let P01 := x₀ + x₁ + y₀ * y₁ + a * Q01
    let N := R01 - x₂ * P01 - y₂ * Q01
    let Nneg := R01 - x₂ * P01 + (y₂ + a * x₂) * Q01
    let rx01 := a ^ 2 * x₀ * x₁ + a * x₀ * y₁ + a * x₁ * y₀ +
      x₀ ^ 2 * x₁ + x₀ * x₁ ^ 2 + x₀ + x₁ + 2 * y₀ * y₁
    N * Nneg = (R01 ^ 2 - rx01 * x₂) * (1 - x₀ * x₂) * (1 - x₁ * x₂) := by
  dsimp only
  linear_combination
    (-(x₂ * x₁ ^ 2 + x₂ ^ 3 * x₁ ^ 2) + x₂ ^ 2 * (y₁ * (a * x₁ + y₁))) * hE0 +
    (-(x₂ * x₀ ^ 2 + x₂ ^ 3 * x₀ ^ 2) + x₂ ^ 2 * (x₀ * (x₀ ^ 2 + 1))) * hE1 -
    (x₁ * y₀ + x₀ * y₁ + a * x₀ * x₁) ^ 2 * hE2

/-- Abstract `[CommRing A]` polynomial identity for `R01 * (D2 N * Nneg - N * D2 Nneg)` on
`y² + a x y = x³ + x`, factored into 4 small degree-≤4 sub-identities for instant elaboration. -/
private lemma poly_cubeWronskian {A : Type*} [CommRing A] {a x₀ y₀ x₁ y₁ x₂ y₂ : A}
    (hE0 : y₀ ^ 2 + a * x₀ * y₀ - x₀ ^ 3 - x₀ = 0)
    (hE1 : y₁ ^ 2 + a * x₁ * y₁ - x₁ ^ 3 - x₁ = 0)
    (hE2 : y₂ ^ 2 + a * x₂ * y₂ - x₂ ^ 3 - x₂ = 0) :
    let R01 := 1 - x₀ * x₁
    let Q01 := x₁ * y₀ + x₀ * y₁ + a * x₀ * x₁
    let P01 := x₀ + x₁ + y₀ * y₁ + a * Q01
    let N := R01 - x₂ * P01 - y₂ * Q01
    let Nneg := R01 - x₂ * P01 + (y₂ + a * x₂) * Q01
    let D2N := -(2 * y₂ + a * x₂) * P01 - (1 + 3 * x₂ ^ 2 - a * y₂) * Q01
    let D2Nneg := -(2 * y₂ + a * x₂) * P01 + (1 + 3 * x₂ ^ 2 + a * y₂ + a ^ 2 * x₂) * Q01
    let rx01 := a ^ 2 * x₀ * x₁ + a * x₀ * y₁ + a * x₁ * y₀ +
      x₀ ^ 2 * x₁ + x₀ * x₁ ^ 2 + x₀ + x₁ + 2 * y₀ * y₁
    let ry01 := a ^ 3 * x₀ ^ 2 * x₁ ^ 2 + a ^ 2 * x₀ ^ 2 * x₁ * y₁ +
      a ^ 2 * x₀ * x₁ ^ 2 * y₀ + a * x₀ ^ 3 * x₁ ^ 2 + a * x₀ ^ 2 * x₁ ^ 3 +
      3 * a * x₀ ^ 2 * x₁ + 3 * a * x₀ * x₁ ^ 2 + a * x₀ * x₁ * y₀ * y₁ - a * y₀ * y₁ +
      x₀ ^ 3 * x₁ * y₁ + 3 * x₀ ^ 2 * y₁ + x₀ * x₁ ^ 3 * y₀ + 3 * x₀ * x₁ * y₀ +
      3 * x₀ * x₁ * y₁ + 3 * x₁ ^ 2 * y₀ + y₀ + y₁
    R01 * (D2N * Nneg - N * D2Nneg) =
      -x₂ * (2 * ry01 + a * rx01 * R01) * (1 - x₀ * x₂) * (1 - x₁ * x₂) +
      x₂ * (2 * y₀ + a * x₀) * R01 * (R01 ^ 2 - rx01 * x₂) * (1 - x₁ * x₂) +
      x₂ * (2 * y₁ + a * x₁) * R01 * (R01 ^ 2 - rx01 * x₂) * (1 - x₀ * x₂) -
      2 * Q01 * (R01 ^ 2 - rx01 * x₂) * (1 - x₀ * x₂) * (1 - x₁ * x₂) := by
  intro R01 Q01 P01 N Nneg D2N D2Nneg rx01 ry01
  -- Step 1: eliminate `y₂` using `hE2` alone (`D2N * Nneg - N * D2Nneg` is cubic in `x₂`!).
  have hW_y2 : D2N * Nneg - N * D2Nneg =
      Q01 * (-2 * R01 - x₂ * (a ^ 2 + a * x₀ * y₁ + a * x₁ * y₀ + 2 * x₀ + 2 * x₁ + 2 * y₀ * y₁) -
        6 * R01 * x₂ ^ 2 +
        x₂ ^ 3 * (a ^ 2 * x₀ * x₁ + a * x₀ * y₁ + a * x₁ * y₀ + 2 * x₀ + 2 * x₁ + 2 * y₀ * y₁)) := by
    dsimp only [D2N, D2Nneg, N, Nneg, R01, P01, Q01]
    linear_combination (-2 * (x₁ * y₀ + x₀ * y₁ + a * x₀ * x₁) *
      (a ^ 2 * x₀ * x₁ + a * x₀ * y₁ + a * x₁ * y₀ + 2 * x₀ + 2 * x₁ + 2 * y₀ * y₁)) * hE2
  -- Step 2: check coefficients of `1, x₂, x₂^2, x₂^3` separately (each tiny!).
  let rdx01 := 2 * ry01 + a * rx01 * R01
  have hc0 : -2 * R01 ^ 2 * Q01 = -2 * Q01 * R01 ^ 2 := by ring
  have hc1 : -R01 * Q01 * (a ^ 2 + a * x₀ * y₁ + a * x₁ * y₀ + 2 * x₀ + 2 * x₁ + 2 * y₀ * y₁) =
      -rdx01 + (2 * y₀ + a * x₀) * R01 ^ 3 + (2 * y₁ + a * x₁) * R01 ^ 3 +
        2 * Q01 * (rx01 + R01 ^ 2 * (x₀ + x₁)) := by
    dsimp only [R01, Q01, rx01, ry01, rdx01]
    linear_combination
      (x₁ * (a * x₁ + 2 * y₁) * (x₀ * x₁ - 3)) * hE0 +
      (x₀ * (a * x₀ + 2 * y₀) * (x₀ * x₁ - 3)) * hE1
  have hc2 : -6 * R01 ^ 2 * Q01 =
      rdx01 * (x₀ + x₁) - (2 * y₀ + a * x₀) * R01 * (rx01 + R01 ^ 2 * x₁) -
        (2 * y₁ + a * x₁) * R01 * (rx01 + R01 ^ 2 * x₀) -
        2 * Q01 * (R01 ^ 2 * x₀ * x₁ + rx01 * (x₀ + x₁)) := by
    dsimp only [R01, Q01, rx01, ry01, rdx01]
    linear_combination
      (2 * (x₁ ^ 2 + 1) * (a * x₁ + 2 * y₁)) * hE0 +
      (2 * (x₀ ^ 2 + 1) * (a * x₀ + 2 * y₀)) * hE1
  have hc3 : R01 * Q01 * (a ^ 2 * x₀ * x₁ + a * x₀ * y₁ + a * x₁ * y₀ + 2 * x₀ + 2 * x₁ + 2 * y₀ * y₁) =
      -rdx01 * x₀ * x₁ + (2 * y₀ + a * x₀) * R01 * rx01 * x₁ +
        (2 * y₁ + a * x₁) * R01 * rx01 * x₀ + 2 * Q01 * rx01 * x₀ * x₁ := by
    dsimp only [R01, Q01, rx01, ry01, rdx01]
    linear_combination
      (-(x₁ * (a * x₁ + 2 * y₁) * (x₀ * x₁ + 1))) * hE0 +
      (-(x₀ * (a * x₀ + 2 * y₀) * (x₀ * x₁ + 1))) * hE1
  rw [hW_y2]
  dsimp only [rdx01] at hc1 hc2 hc3
  linear_combination hc0 + x₂ * hc1 + x₂ ^ 2 * hc2 + x₂ ^ 3 * hc3

/-- Abstract `[CommRing A]` algebraic assembly for `h_log_eq`:
factors out the common factor `R01 * (1 - x₀ x₂) * (1 - x₁ x₂)` first so `ring` runs in < 10 ms! -/
private lemma poly_cubeLogDeriv {A : Type*} [CommRing A]
    {a x₀ y₀ x₁ y₁ x₂ y₂ R01 Q01 rx01 rdx01 A02 B12 C012 h012 h02 h12 h01 : A}
    (h1 : 2 * h012 * R01 * C012 = x₂ * rdx01 + rx01 * R01 * (2 * y₂ + a * x₂))
    (h2 : h02 * A02 = x₂ * y₀ + x₀ * y₂ + a * x₀ * x₂)
    (h3 : h12 * B12 = x₂ * y₁ + x₁ * y₂ + a * x₁ * x₂)
    (h4 : h01 * R01 = Q01) :
    let D := R01 * A02 * B12
    let NNneg := C012 * A02 * B12
    let D2_NNneg := (-rx01 * A02 * B12 - C012 * x₀ * B12 - C012 * A02 * x₁) * (2 * y₂ + a * x₂)
    let D2_D := -R01 * (x₀ * B12 + x₁ * A02) * (2 * y₂ + a * x₂)
    let W := -x₂ * rdx01 * A02 * B12 + x₂ * (2 * y₀ + a * x₀) * R01 * C012 * B12 +
      x₂ * (2 * y₁ + a * x₁) * R01 * C012 * A02 - 2 * Q01 * C012 * A02 * B12
    R01 * (D2_NNneg * D - 2 * NNneg * D2_D) + W * D =
      2 * R01 * NNneg * D * (-h012 + h02 + h12 - h01) := by
  dsimp only
  have hcore :
      R01 * (-rx01 * A02 * B12 + C012 * x₀ * B12 + C012 * A02 * x₁) * (2 * y₂ + a * x₂) +
        (-x₂ * rdx01 * A02 * B12 + x₂ * (2 * y₀ + a * x₀) * R01 * C012 * B12 +
          x₂ * (2 * y₁ + a * x₁) * R01 * C012 * A02 - 2 * Q01 * C012 * A02 * B12) =
      2 * R01 * C012 * A02 * B12 * (-h012 + h02 + h12 - h01) := by
    linear_combination (A02 * B12) * h1 - (2 * R01 * C012 * B12) * h2 -
      (2 * R01 * C012 * A02) * h3 + (2 * C012 * A02 * B12) * h4
  linear_combination (R01 * A02 * B12) * hcore

/-- Step 1 (2 variables): exact Weierstrass zeta addition formula on `y² + a₁ x y = x³ + x`:
`(g'(z₀ + z₁) - g'(z₀) - g'(z₁)) * (1 - x(z₀) x(z₁)) = x(z₁) y(z₀) + x(z₀) y(z₁) + a₁ x(z₀) x(z₁)`. -/
private lemma deriv_negLogTheta_add_mul_one_sub (C : CMLattice d) :
    let μ : Fin 2 → Fin 2 → ℂ_[p] := !![1, 0; 0, 1]
    let x (i : Fin 2) : MvPowerSeries (Fin 2) ℂ_[p] := (taylorVia ιₚ C.translatedX).subst (linearSeries (μ i))
    let y (i : Fin 2) : MvPowerSeries (Fin 2) ℂ_[p] := (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))
    let g' (c : Fin 2 → ℂ_[p]) : MvPowerSeries (Fin 2) ℂ_[p] :=
      (PowerSeries.derivative C.negLogTheta).subst (linearSeries c)
    (g' ![1, 1] - g' ![1, 0] - g' ![0, 1]) * (1 - x 0 * x 1) =
      x 1 * y 0 + x 0 * y 1 + MvPowerSeries.C (ιₚ C.a₁) * x 0 * x 1 := by
  intro μ x y g'
  let a : MvPowerSeries (Fin 2) ℂ_[p] := MvPowerSeries.C (ιₚ C.a₁)
  have h1_unit : IsUnit (1 - x 0 * x 1) := by
    refine MvPowerSeries.isUnit_iff_constantCoeff.2 ?_
    have hx0 : MvPowerSeries.constantCoeff (x 0) = 0 :=
      PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_linearSeries _) _ C.constantCoeff_taylorVia_translatedX
    have hx1 : MvPowerSeries.constantCoeff (x 1) = 0 :=
      PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_linearSeries _) _ C.constantCoeff_taylorVia_translatedX
    simp [hx0, hx1]
  obtain ⟨u, hu⟩ := h1_unit.exists_right_inv
  have hE0 : y 0 ^ 2 + a * x 0 * y 0 - x 0 ^ 3 - x 0 = 0 :=
    sub_eq_zero.2 <| by linear_combination C.taylorVia_curve_eq_subst_linearSeries (μ 0)
  have hE1 : y 1 ^ 2 + a * x 1 * y 1 - x 1 ^ 3 - x 1 = 0 :=
    sub_eq_zero.2 <| by linear_combination C.taylorVia_curve_eq_subst_linearSeries (μ 1)
  let D : Derivation ℂ_[p] (MvPowerSeries (Fin 2) ℂ_[p]) (MvPowerSeries (Fin 2) ℂ_[p]) :=
    MvPowerSeries.pderiv 0 - MvPowerSeries.pderiv 1
  have hDx0 : D (x 0) = 2 * y 0 + a * x 0 := by
    simp [D, x, y, a, μ, C.pderiv_translatedX_subst_linearSeries]
  have hDy0 : D (y 0) = 1 + 3 * x 0 ^ 2 - a * y 0 := by
    simp [D, x, y, a, μ, C.pderiv_translatedY_subst_linearSeries]
  have hDx1 : D (x 1) = -(2 * y 1 + a * x 1) := by
    simp [D, x, y, a, μ, C.pderiv_translatedX_subst_linearSeries]
  have hDy1 : D (y 1) = -(1 + 3 * x 1 ^ 2 - a * y 1) := by
    simp [D, x, y, a, μ, C.pderiv_translatedY_subst_linearSeries]
  have hDa : D a = 0 := by simp [D, a]
  have hDu : D u = -u ^ 2 * D (1 - x 0 * x 1) := by
    have h0 := congrArg D hu
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h0
    have h1 := congrArg (u * ·) h0
    rw [mul_zero] at h1
    linear_combination h1 - D u * hu
  have hDg' (c : Fin 2 → ℂ_[p]) :
      D (g' c) = (c 0 - c 1) • (MvPowerSeries.C (2 * PowerSeries.coeff 2 C.negLogTheta) +
        (taylorVia ιₚ C.translatedX).subst (linearSeries c)) := by
    change MvPowerSeries.pderiv 0 (g' c) - MvPowerSeries.pderiv 1 (g' c) = _
    rw [New.pderiv_subst_linearSeries, New.pderiv_subst_linearSeries,
      C.derivative_derivative_negLogTheta, ← sub_smul,
      ← PowerSeries.coe_substAlgHom (New.hasSubst_linearSeries c), map_add,
      PowerSeries.C_eq_algebraMap, AlgHom.commutes, MvPowerSeries.c_eq_algebraMap,
      PowerSeries.coe_substAlgHom]
  have heq : g' ![1, 1] - g' ![1, 0] - g' ![0, 1] = (x 1 * y 0 + x 0 * y 1 + a * x 0 * x 1) * u := by
    refine New.CMLattice.eq_of_pderiv_sub_eq_of_rescale_eq ?_ ?_
    · change D (g' ![1, 1] - g' ![1, 0] - g' ![0, 1]) = D ((x 1 * y 0 + x 0 * y 1 + a * x 0 * x 1) * u)
      have hLHS : D (g' ![1, 1] - g' ![1, 0] - g' ![0, 1]) = x 1 - x 0 := by
        rw [map_sub, map_sub, hDg', hDg', hDg']
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          sub_self, zero_smul, sub_zero, one_smul, zero_sub, neg_smul, sub_neg_eq_add]
        change -(MvPowerSeries.C (2 * PowerSeries.coeff 2 C.negLogTheta) + x 0) +
          (MvPowerSeries.C (2 * PowerSeries.coeff 2 C.negLogTheta) + x 1) = x 1 - x 0
        ring
      rw [hLHS]
      have hD_rhs : D ((x 1 * y 0 + x 0 * y 1 + a * x 0 * x 1) * u) =
          (D (x 1 * y 0 + x 0 * y 1 + a * x 0 * x 1) * (1 - x 0 * x 1) -
            (x 1 * y 0 + x 0 * y 1 + a * x 0 * x 1) * D (1 - x 0 * x 1)) * u ^ 2 := by
        rw [Derivation.leibniz, hDu, smul_eq_mul, smul_eq_mul]
        linear_combination (D (x 1 * y 0 + x 0 * y 1 + a * x 0 * x 1) * u) * hu.symm
      rw [hD_rhs]
      have hD_num : D (x 1 * y 0 + x 0 * y 1 + a * x 0 * x 1) =
          D (x 1) * y 0 + x 1 * D (y 0) + D (x 0) * y 1 + x 0 * D (y 1) +
            a * D (x 0) * x 1 + a * x 0 * D (x 1) := by
        simp only [map_add, Derivation.leibniz, hDa, smul_eq_mul, mul_zero]; ring
      have hD_den : D (1 - x 0 * x 1) = -(D (x 0) * x 1 + x 0 * D (x 1)) := by
        simp only [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul]; ring
      rw [hD_num, hD_den, hDx0, hDy0, hDx1, hDy1]
      linear_combination (2 * x 1 ^ 2 * u ^ 2) * hE0.symm - (2 * x 0 ^ 2 * u ^ 2) * hE1.symm -
        ((x 1 - x 0) * (1 + (1 - x 0 * x 1) * u)) * hu
    · have hkill_x0 : MvPowerSeries.rescale ![0, 1] (x 0) = 0 := by
        dsimp only [x]
        rw [New.rescale_subst_linearSeries_eq_mul, show linearSeries (![0, 1] * μ 0) = 0 by
          simp [linearSeries, μ], PowerSeries.subst_zero_of_constantCoeff_zero C.constantCoeff_taylorVia_translatedX]
      have hkill_y0 : MvPowerSeries.rescale ![0, 1] (y 0) = 0 := by
        dsimp only [y]
        rw [New.rescale_subst_linearSeries_eq_mul, show linearSeries (![0, 1] * μ 0) = 0 by
          simp [linearSeries, μ], PowerSeries.subst_zero_of_constantCoeff_zero C.isSeriesGenerator_translatedY.constantCoeff_eq_zero]
      have hg'0 : PowerSeries.constantCoeff (PowerSeries.derivative C.negLogTheta) = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_derivative]
        simpa using C.coeff_one_negLogTheta
      have hkill_g0 : MvPowerSeries.rescale ![0, 1] (g' ![1, 0]) = 0 := by
        dsimp only [g']
        rw [New.rescale_subst_linearSeries_eq_mul, show linearSeries (![(0 : ℂ_[p]), 1] * ![1, 0]) = 0 by
          simp [linearSeries, Fin.sum_univ_two], PowerSeries.subst_zero_of_constantCoeff_zero hg'0]
      have hkeep_g : MvPowerSeries.rescale ![0, 1] (g' ![1, 1]) = MvPowerSeries.rescale ![0, 1] (g' ![0, 1]) := by
        dsimp only [g']
        rw [New.rescale_subst_linearSeries_eq_mul, New.rescale_subst_linearSeries_eq_mul]
        congr 2; ext i; fin_cases i <;> simp
      simp only [map_sub, map_mul, map_add, hkill_x0, hkill_y0, hkill_g0, hkeep_g, mul_zero,
        zero_mul, add_zero, sub_zero, sub_self]
  rw [heq, mul_assoc, mul_comm u, hu, mul_one]

/-- Step 2 (2 variables): exact `x(z₀ + z₁)` and `x'(z₀ + z₁)` rational addition formulas on
`y² + a₁ x y = x³ + x`:
`x(z₀ + z₁) * (1 - x₀ x₁)² = a₁² x₀ x₁ + a₁ (x₀ y₁ + x₁ y₀) + x₀² x₁ + x₀ x₁² + x₀ + x₁ + 2 y₀ y₁`. -/
private lemma translatedX_add_mul_sq (C : CMLattice d) :
    let μ : Fin 2 → Fin 2 → ℂ_[p] := !![1, 0; 0, 1]
    let x (i : Fin 2) : MvPowerSeries (Fin 2) ℂ_[p] := (taylorVia ιₚ C.translatedX).subst (linearSeries (μ i))
    let y (i : Fin 2) : MvPowerSeries (Fin 2) ℂ_[p] := (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))
    let a : MvPowerSeries (Fin 2) ℂ_[p] := MvPowerSeries.C (ιₚ C.a₁)
    (taylorVia ιₚ C.translatedX).subst (linearSeries ![1, 1]) * (1 - x 0 * x 1) ^ 2 =
      a ^ 2 * x 0 * x 1 + a * x 0 * y 1 + a * x 1 * y 0 +
        x 0 ^ 2 * x 1 + x 0 * x 1 ^ 2 + x 0 + x 1 + 2 * y 0 * y 1 := by
  intro μ x y a
  let g' (c : Fin 2 → ℂ_[p]) : MvPowerSeries (Fin 2) ℂ_[p] :=
    (PowerSeries.derivative C.negLogTheta).subst (linearSeries c)
  have hadd : (g' ![1, 1] - g' ![1, 0] - g' ![0, 1]) * (1 - x 0 * x 1) =
      x 1 * y 0 + x 0 * y 1 + a * x 0 * x 1 := C.deriv_negLogTheta_add_mul_one_sub (p := p)
  have hd := congrArg (MvPowerSeries.pderiv (0 : Fin 2)) hadd
  have hE0 : y 0 ^ 2 + a * x 0 * y 0 - x 0 ^ 3 - x 0 = 0 :=
    sub_eq_zero.2 <| by linear_combination C.taylorVia_curve_eq_subst_linearSeries (μ 0)
  have hdx0 : MvPowerSeries.pderiv 0 (x 0) = 2 * y 0 + a * x 0 := by
    simp [x, y, a, μ, C.pderiv_translatedX_subst_linearSeries]
  have hdy0 : MvPowerSeries.pderiv 0 (y 0) = 1 + 3 * x 0 ^ 2 - a * y 0 := by
    simp [x, y, a, μ, C.pderiv_translatedY_subst_linearSeries]
  have hdx1 : MvPowerSeries.pderiv 0 (x 1) = 0 := by
    simp [x, μ, C.pderiv_translatedX_subst_linearSeries]
  have hdy1 : MvPowerSeries.pderiv 0 (y 1) = 0 := by
    simp [y, μ, C.pderiv_translatedY_subst_linearSeries]
  have hda : MvPowerSeries.pderiv 0 a = 0 := by simp [a]
  have hdg' (c : Fin 2 → ℂ_[p]) :
      MvPowerSeries.pderiv 0 (g' c) =
        c 0 • (MvPowerSeries.C (2 * PowerSeries.coeff 2 C.negLogTheta) +
          (taylorVia ιₚ C.translatedX).subst (linearSeries c)) := by
    rw [New.pderiv_subst_linearSeries, C.derivative_derivative_negLogTheta,
      ← PowerSeries.coe_substAlgHom (New.hasSubst_linearSeries c), map_add,
      PowerSeries.C_eq_algebraMap, AlgHom.commutes, MvPowerSeries.c_eq_algebraMap,
      PowerSeries.coe_substAlgHom]
  have hdg_diff : MvPowerSeries.pderiv 0 (g' ![1, 1] - g' ![1, 0] - g' ![0, 1]) =
      (taylorVia ιₚ C.translatedX).subst (linearSeries ![1, 1]) - x 0 := by
    rw [map_sub, map_sub, hdg', hdg', hdg']
    simp only [Matrix.cons_val_zero, one_smul, zero_smul, sub_zero]
    change (MvPowerSeries.C (2 * PowerSeries.coeff 2 C.negLogTheta) +
      (taylorVia ιₚ C.translatedX).subst (linearSeries ![1, 1])) -
      (MvPowerSeries.C (2 * PowerSeries.coeff 2 C.negLogTheta) + x 0) = _
    ring
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hdg_diff] at hd
  simp only [map_sub, Derivation.map_one_eq_zero, map_add, Derivation.leibniz, hdx0, hdy0, hdx1, hdy1, hda,
    smul_eq_mul, mul_zero, zero_add, add_zero, zero_sub] at hd
  have hd_mul := congrArg ((1 - x 0 * x 1) * ·) hd
  linear_combination hd_mul + ((2 * y 0 + a * x 0) * x 1) * hadd + (2 * x 1 ^ 2) * hE0

private lemma poly_deriv_translatedX_add {A : Type*} [CommRing A]
    {a x₀ y₀ x₁ y₁ X01 DX01 : A}
    (hE0 : y₀ ^ 2 + a * x₀ * y₀ - x₀ ^ 3 - x₀ = 0)
    (hX : X01 * (1 - x₀ * x₁) ^ 2 =
      a ^ 2 * x₀ * x₁ + a * x₀ * y₁ + a * x₁ * y₀ +
        x₀ ^ 2 * x₁ + x₀ * x₁ ^ 2 + x₀ + x₁ + 2 * y₀ * y₁)
    (hd : DX01 * (1 - x₀ * x₁) ^ 2 + X01 * (2 * (1 - x₀ * x₁) * (-(2 * y₀ + a * x₀) * x₁)) =
      a ^ 2 * (2 * y₀ + a * x₀) * x₁ + a * (2 * y₀ + a * x₀) * y₁ + a * x₁ * (1 + 3 * x₀ ^ 2 - a * y₀) +
        (2 * x₀ * (2 * y₀ + a * x₀)) * x₁ + (2 * y₀ + a * x₀) * x₁ ^ 2 + (2 * y₀ + a * x₀) +
        2 * (1 + 3 * x₀ ^ 2 - a * y₀) * y₁) :
    let rx01 := a ^ 2 * x₀ * x₁ + a * x₀ * y₁ + a * x₁ * y₀ +
      x₀ ^ 2 * x₁ + x₀ * x₁ ^ 2 + x₀ + x₁ + 2 * y₀ * y₁
    let ry01 := a ^ 3 * x₀ ^ 2 * x₁ ^ 2 + a ^ 2 * x₀ ^ 2 * x₁ * y₁ +
      a ^ 2 * x₀ * x₁ ^ 2 * y₀ + a * x₀ ^ 3 * x₁ ^ 2 + a * x₀ ^ 2 * x₁ ^ 3 +
      3 * a * x₀ ^ 2 * x₁ + 3 * a * x₀ * x₁ ^ 2 + a * x₀ * x₁ * y₀ * y₁ - a * y₀ * y₁ +
      x₀ ^ 3 * x₁ * y₁ + 3 * x₀ ^ 2 * y₁ + x₀ * x₁ ^ 3 * y₀ + 3 * x₀ * x₁ * y₀ +
      3 * x₀ * x₁ * y₁ + 3 * x₁ ^ 2 * y₀ + y₀ + y₁
    DX01 * (1 - x₀ * x₁) ^ 3 = 2 * ry01 + a * rx01 * (1 - x₀ * x₁) := by
  dsimp only
  linear_combination (1 - x₀ * x₁) * hd + (2 * (2 * y₀ + a * x₀) * x₁) * hX +
    (4 * x₁ * (a * x₁ + 2 * y₁)) * hE0

/-- Step 2b (2 variables): exact `x'(z₀ + z₁)` rational addition formula obtained by differentiating
`translatedX_add_mul_sq` in `z₀`. -/
private lemma deriv_translatedX_add_mul_cube (C : CMLattice d) :
    let μ : Fin 2 → Fin 2 → ℂ_[p] := !![1, 0; 0, 1]
    let x (i : Fin 2) : MvPowerSeries (Fin 2) ℂ_[p] := (taylorVia ιₚ C.translatedX).subst (linearSeries (μ i))
    let y (i : Fin 2) : MvPowerSeries (Fin 2) ℂ_[p] := (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))
    let a : MvPowerSeries (Fin 2) ℂ_[p] := MvPowerSeries.C (ιₚ C.a₁)
    let rx01 := a ^ 2 * x 0 * x 1 + a * x 0 * y 1 + a * x 1 * y 0 +
      x 0 ^ 2 * x 1 + x 0 * x 1 ^ 2 + x 0 + x 1 + 2 * y 0 * y 1
    let ry01 := a ^ 3 * x 0 ^ 2 * x 1 ^ 2 + a ^ 2 * x 0 ^ 2 * x 1 * y 1 +
      a ^ 2 * x 0 * x 1 ^ 2 * y 0 + a * x 0 ^ 3 * x 1 ^ 2 + a * x 0 ^ 2 * x 1 ^ 3 +
      3 * a * x 0 ^ 2 * x 1 + 3 * a * x 0 * x 1 ^ 2 + a * x 0 * x 1 * y 0 * y 1 - a * y 0 * y 1 +
      x 0 ^ 3 * x 1 * y 1 + 3 * x 0 ^ 2 * y 1 + x 0 * x 1 ^ 3 * y 0 + 3 * x 0 * x 1 * y 0 +
      3 * x 0 * x 1 * y 1 + 3 * x 1 ^ 2 * y 0 + y 0 + y 1
    (PowerSeries.derivative (taylorVia ιₚ C.translatedX)).subst (linearSeries ![1, 1]) * (1 - x 0 * x 1) ^ 3 =
      2 * ry01 + a * rx01 * (1 - x 0 * x 1) := by
  intro μ x y a rx01 ry01
  have hX : (taylorVia ιₚ C.translatedX).subst (linearSeries (![1, 1] : Fin 2 → ℂ_[p])) *
      (1 - x 0 * x 1) ^ 2 = rx01 := C.translatedX_add_mul_sq (p := p)
  have hd := congrArg (MvPowerSeries.pderiv (0 : Fin 2)) hX
  have hE0 : y 0 ^ 2 + a * x 0 * y 0 - x 0 ^ 3 - x 0 = 0 :=
    sub_eq_zero.2 <| by linear_combination C.taylorVia_curve_eq_subst_linearSeries (μ 0)
  have hdx0 : MvPowerSeries.pderiv 0 (x 0) = 2 * y 0 + a * x 0 := by
    simp [x, y, a, μ, C.pderiv_translatedX_subst_linearSeries]
  have hdy0 : MvPowerSeries.pderiv 0 (y 0) = 1 + 3 * x 0 ^ 2 - a * y 0 := by
    simp [x, y, a, μ, C.pderiv_translatedY_subst_linearSeries]
  have hdx1 : MvPowerSeries.pderiv 0 (x 1) = 0 := by
    simp [x, μ, C.pderiv_translatedX_subst_linearSeries]
  have hdy1 : MvPowerSeries.pderiv 0 (y 1) = 0 := by
    simp [y, μ, C.pderiv_translatedY_subst_linearSeries]
  have hda : MvPowerSeries.pderiv 0 a = 0 := by simp [a]
  have hd2_const : MvPowerSeries.pderiv (0 : Fin 2) (2 : MvPowerSeries (Fin 2) ℂ_[p]) = 0 := by
    rw [← map_ofNat (MvPowerSeries.C (σ := Fin 2) (R := ℂ_[p])) 2, MvPowerSeries.pderiv_C]
  have hdx_sum : MvPowerSeries.pderiv 0 ((taylorVia ιₚ C.translatedX).subst (linearSeries (![1, 1] : Fin 2 → ℂ_[p]))) =
      (PowerSeries.derivative (taylorVia ιₚ C.translatedX)).subst (linearSeries (![1, 1] : Fin 2 → ℂ_[p])) := by
    rw [New.pderiv_subst_linearSeries]; simp
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hdx_sum] at hd
  have hd' : (PowerSeries.derivative (taylorVia ιₚ C.translatedX)).subst (linearSeries (![1, 1] : Fin 2 → ℂ_[p])) *
      (1 - x 0 * x 1) ^ 2 +
      (taylorVia ιₚ C.translatedX).subst (linearSeries (![1, 1] : Fin 2 → ℂ_[p])) *
        (2 * (1 - x 0 * x 1) * (-(2 * y 0 + a * x 0) * x 1)) =
      a ^ 2 * (2 * y 0 + a * x 0) * x 1 + a * (2 * y 0 + a * x 0) * y 1 + a * x 1 * (1 + 3 * x 0 ^ 2 - a * y 0) +
        (2 * x 0 * (2 * y 0 + a * x 0)) * x 1 + (2 * y 0 + a * x 0) * x 1 ^ 2 + (2 * y 0 + a * x 0) +
        2 * (1 + 3 * x 0 ^ 2 - a * y 0) * y 1 := by
    dsimp only [rx01] at hd
    simp only [map_add, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, Derivation.leibniz_pow,
      Nat.add_one_sub_one, pow_one, hdx0, hdy0, hdx1, hdy1, hda, hd2_const, smul_eq_mul,
      mul_zero, zero_add, add_zero, zero_sub, nsmul_eq_mul, Nat.cast_ofNat] at hd
    linear_combination hd
  exact poly_deriv_translatedX_add hE0 hX hd'

/-- **1D ELLIPTIC-CURVE THEOREM OF THE CUBE FOR `New.CMLattice.θ` (ALL PRIMES `p`, INCL. `p = 2, d`):**
the ternary cube quotient of `taylorVia ιₚ C.θ` equals the explicit totally symmetric rational
function `cubeNum / ((1 - x₀ x₁)(1 - x₀ x₂)(1 - x₁ x₂))`, hence lies in
`C.multiSeriesRing !![1, 0, 0; 0, 1, 0; 0, 0, 1]`! -/
theorem theta_cube_mem_multiSeriesRing (C : CMLattice d) [PrimeSevenModEight d] :
    ∃ w ∈ C.multiSeriesRing (p := p) !![(1 : ℂ_[p]), 0, 0; 0, 1, 0; 0, 0, 1],
      (taylorVia ιₚ C.θ).subst (linearSeries ![1, 1, 1]) *
        (taylorVia ιₚ C.θ).subst (linearSeries ![1, 0, 0]) *
        (taylorVia ιₚ C.θ).subst (linearSeries ![0, 1, 0]) *
        (taylorVia ιₚ C.θ).subst (linearSeries ![0, 0, 1]) =
      (taylorVia ιₚ C.θ).subst (linearSeries ![1, 1, 0]) *
        (taylorVia ιₚ C.θ).subst (linearSeries ![1, 0, 1]) *
        (taylorVia ιₚ C.θ).subst (linearSeries ![0, 1, 1]) * w := by
  let μ : Fin 3 → Fin 3 → ℂ_[p] := !![1, 0, 0; 0, 1, 0; 0, 0, 1]
  let x (i : Fin 3) : MvPowerSeries (Fin 3) ℂ_[p] := (taylorVia ιₚ C.translatedX).subst (linearSeries (μ i))
  let y (i : Fin 3) : MvPowerSeries (Fin 3) ℂ_[p] := (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))
  let a : MvPowerSeries (Fin 3) ℂ_[p] := MvPowerSeries.C (ιₚ C.a₁)
  have hx_mem (i : Fin 3) : x i ∈ C.multiSeriesRing μ :=
    subst_mem_multiSeriesRing μ C.taylorVia_translatedX_mem_integralSeriesRing i
  have hy_mem (i : Fin 3) : y i ∈ C.multiSeriesRing μ :=
    subst_mem_multiSeriesRing μ C.isSeriesGenerator_translatedY.generator_mem i
  have ha_mem : a ∈ C.multiSeriesRing μ := C.C_mem_multiSeriesRing C.norm_a₁_le_one
  have hx0 (i : Fin 3) : MvPowerSeries.constantCoeff (x i) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_linearSeries _) _ C.constantCoeff_taylorVia_translatedX
  have hy0 (i : Fin 3) : MvPowerSeries.constantCoeff (y i) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_linearSeries _) _
      C.isSeriesGenerator_translatedY.constantCoeff_eq_zero
  -- Invert `1 - x i * x j` inside `C.multiSeriesRing μ`.
  have h_inv_pair (i j : Fin 3) : ∃ u ∈ C.multiSeriesRing μ, (1 - x i * x j) * u = 1 :=
    C.exists_mul_eq_one_of_mem_multiSeriesRing (sub_mem (one_mem _) (mul_mem (hx_mem i) (hx_mem j)))
      (by simp [hx0 i, hx0 j])
  obtain ⟨u01, hu01_mem, hu01⟩ := h_inv_pair 0 1
  obtain ⟨u02, hu02_mem, hu02⟩ := h_inv_pair 0 2
  obtain ⟨u12, hu12_mem, hu12⟩ := h_inv_pair 1 2
  let R01 := 1 - x 0 * x 1
  let Q01 := x 1 * y 0 + x 0 * y 1 + a * x 0 * x 1
  let P01 := x 0 + x 1 + y 0 * y 1 + a * Q01
  let N := R01 - x 2 * P01 - y 2 * Q01
  let Nneg := R01 - x 2 * P01 + (y 2 + a * x 2) * Q01
  let D := (1 - x 0 * x 1) * (1 - x 0 * x 2) * (1 - x 1 * x 2)
  let w := N * (u01 * u02 * u12)
  have hw_mem : w ∈ C.multiSeriesRing μ := by
    refine mul_mem ?_ (mul_mem (mul_mem hu01_mem hu02_mem) hu12_mem)
    refine sub_mem (sub_mem (sub_mem (one_mem _) (mul_mem (hx_mem 0) (hx_mem 1)))
      (mul_mem (hx_mem 2) (add_mem (add_mem (add_mem (hx_mem 0) (hx_mem 1)) (mul_mem (hy_mem 0) (hy_mem 1)))
        (mul_mem ha_mem (add_mem (add_mem (mul_mem (hx_mem 1) (hy_mem 0)) (mul_mem (hx_mem 0) (hy_mem 1)))
          (mul_mem (mul_mem ha_mem (hx_mem 0)) (hx_mem 1)))))))
      (mul_mem (hy_mem 2) (add_mem (add_mem (mul_mem (hx_mem 1) (hy_mem 0)) (mul_mem (hx_mem 0) (hy_mem 1)))
        (mul_mem (mul_mem ha_mem (hx_mem 0)) (hx_mem 1))))
  refine ⟨w, hw_mem, ?_⟩
  -- Define `θ_c c := (taylorVia ιₚ C.θ).subst (linearSeries c)` and prove `θ_{111} θ_{100} θ_{010} θ_{001} = θ_{110} θ_{101} θ_{011} * w`.
  let θ_c (c : Fin 3 → ℂ_[p]) : MvPowerSeries (Fin 3) ℂ_[p] := (taylorVia ιₚ C.θ).subst (linearSeries c)
  let g'_c (c : Fin 3 → ℂ_[p]) : MvPowerSeries (Fin 3) ℂ_[p] :=
    (PowerSeries.derivative C.negLogTheta).subst (linearSeries c)
  have hθ0 (c : Fin 3 → ℂ_[p]) : MvPowerSeries.constantCoeff (θ_c c) = 1 := by
    have hsub := PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_linearSeries c)
      (taylorVia ιₚ C.θ - 1) (by rw [map_sub, C.constantCoeff_taylorVia_theta, map_one, sub_self])
    rw [← PowerSeries.coe_substAlgHom (New.hasSubst_linearSeries c), map_sub, map_one,
      PowerSeries.coe_substAlgHom, map_sub, map_one, sub_eq_zero] at hsub
    exact hsub
  have hθ_unit (c : Fin 3 → ℂ_[p]) : IsUnit (θ_c c) :=
    MvPowerSeries.isUnit_iff_constantCoeff.2 (by rw [hθ0 c]; exact isUnit_one)
  let Θ_num := θ_c ![1, 1, 1] * θ_c ![1, 0, 0] * θ_c ![0, 1, 0] * θ_c ![0, 0, 1]
  let Θ_den := θ_c ![1, 1, 0] * θ_c ![1, 0, 1] * θ_c ![0, 1, 1]
  have hΘ_den_unit : IsUnit Θ_den := ((hθ_unit _).mul (hθ_unit _)).mul (hθ_unit _)
  obtain ⟨Θ_den_inv, hΘ_den_inv⟩ := hΘ_den_unit.exists_right_inv
  have hD_inv : D * (u01 * u02 * u12) = 1 := by
    calc D * (u01 * u02 * u12)
        = ((1 - x 0 * x 1) * u01) * ((1 - x 0 * x 2) * u02) * ((1 - x 1 * x 2) * u12) := by
            dsimp only [D]; ring
      _ = 1 := by rw [hu01, hu02, hu12]; ring
  have hD_unit : IsUnit D := ⟨⟨D, u01 * u02 * u12, hD_inv, mul_comm D _ ▸ hD_inv⟩, rfl⟩
  have hNneg_unit : IsUnit Nneg := by
    refine MvPowerSeries.isUnit_iff_constantCoeff.2 ?_
    simp [Nneg, R01, P01, Q01, hx0, hy0]
  have hN_unit : IsUnit N := by
    refine MvPowerSeries.isUnit_iff_constantCoeff.2 ?_
    simp [N, R01, P01, Q01, hx0, hy0]
  -- Pull back the 2-variable identities along `L : Fin 2 → MvPowerSeries (Fin 3) ℂ_[p]`.
  have h_pull_g' (c₁ c₂ : Fin 3 → ℂ_[p]) :
      (g'_c (c₁ + c₂) - g'_c c₁ - g'_c c₂) *
          (1 - (taylorVia ιₚ C.translatedX).subst (linearSeries c₁) *
            (taylorVia ιₚ C.translatedX).subst (linearSeries c₂)) =
        (taylorVia ιₚ C.translatedX).subst (linearSeries c₂) *
            (taylorVia ιₚ C.translatedY).subst (linearSeries c₁) +
          (taylorVia ιₚ C.translatedX).subst (linearSeries c₁) *
            (taylorVia ιₚ C.translatedY).subst (linearSeries c₂) +
          a * (taylorVia ιₚ C.translatedX).subst (linearSeries c₁) *
            (taylorVia ιₚ C.translatedX).subst (linearSeries c₂) := by
    let L : Fin 2 → MvPowerSeries (Fin 3) ℂ_[p] := ![linearSeries c₁, linearSeries c₂]
    have hL : MvPowerSeries.HasSubst L :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i <;> exact constantCoeff_linearSeries _
    have hsub_lin (f : PowerSeries ℂ_[p]) (b : Fin 2 → ℂ_[p]) :
        (f.subst (linearSeries b)).subst L = f.subst (linearSeries (b 0 • c₁ + b 1 • c₂)) := by
      rw [PowerSeries.subst_def, PowerSeries.subst_def,
        MvPowerSeries.subst_comp_subst_apply (New.hasSubst_linearSeries b).const hL]
      congr 1; funext _
      change (linearSeries b).subst L = linearSeries (b 0 • c₁ + b 1 • c₂)
      rw [linearSeries, Fin.sum_univ_two, ← MvPowerSeries.coe_substAlgHom hL, map_add,
        map_smul, map_smul, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_X]
      simp only [L, linearSeries, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.smul_sum,
        ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_smul, add_smul, smul_eq_mul]
    have h2 := congrArg (fun F : MvPowerSeries (Fin 2) ℂ_[p] ↦ F.subst L)
      (C.deriv_negLogTheta_add_mul_one_sub (p := p))
    dsimp only at h2
    rw [← MvPowerSeries.substAlgHom_apply hL, ← MvPowerSeries.substAlgHom_apply hL] at h2
    simp only [map_mul, map_sub, map_add, map_one, MvPowerSeries.substAlgHom_apply,
      MvPowerSeries.subst_C, hsub_lin, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul, zero_smul, add_zero, zero_add] at h2
    exact h2
  -- Pull back `x(z₀ + z₁)` and `x'(z₀ + z₁)` into `Fin 3` along `![X 0, X 1]`.
  let L01 : Fin 2 → MvPowerSeries (Fin 3) ℂ_[p] := ![MvPowerSeries.X 0, MvPowerSeries.X 1]
  have hL01 : MvPowerSeries.HasSubst L01 :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i <;> exact MvPowerSeries.constantCoeff_X _
  have hsub01 (f : PowerSeries ℂ_[p]) (b : Fin 2 → ℂ_[p]) :
      (f.subst (linearSeries b)).subst L01 = f.subst (linearSeries ![b 0, b 1, 0]) := by
    rw [PowerSeries.subst_def, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply (New.hasSubst_linearSeries b).const hL01]
    congr 1; funext _
    change (linearSeries b).subst L01 = linearSeries ![b 0, b 1, 0]
    rw [linearSeries, Fin.sum_univ_two, ← MvPowerSeries.coe_substAlgHom hL01, map_add,
      map_smul, map_smul, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_X]
    simp [L01, linearSeries, Fin.sum_univ_three]
  let x01 : MvPowerSeries (Fin 3) ℂ_[p] := (taylorVia ιₚ C.translatedX).subst (linearSeries ![1, 1, 0])
  let dx01 : MvPowerSeries (Fin 3) ℂ_[p] :=
    (PowerSeries.derivative (taylorVia ιₚ C.translatedX)).subst (linearSeries ![1, 1, 0])
  let rx01 := a ^ 2 * x 0 * x 1 + a * x 0 * y 1 + a * x 1 * y 0 +
    x 0 ^ 2 * x 1 + x 0 * x 1 ^ 2 + x 0 + x 1 + 2 * y 0 * y 1
  let ry01 := a ^ 3 * x 0 ^ 2 * x 1 ^ 2 + a ^ 2 * x 0 ^ 2 * x 1 * y 1 +
    a ^ 2 * x 0 * x 1 ^ 2 * y 0 + a * x 0 ^ 3 * x 1 ^ 2 + a * x 0 ^ 2 * x 1 ^ 3 +
    3 * a * x 0 ^ 2 * x 1 + 3 * a * x 0 * x 1 ^ 2 + a * x 0 * x 1 * y 0 * y 1 - a * y 0 * y 1 +
    x 0 ^ 3 * x 1 * y 1 + 3 * x 0 ^ 2 * y 1 + x 0 * x 1 ^ 3 * y 0 + 3 * x 0 * x 1 * y 0 +
    3 * x 0 * x 1 * y 1 + 3 * x 1 ^ 2 * y 0 + y 0 + y 1
  have hx01_eq : x01 * R01 ^ 2 = rx01 := by
    have h2 := congrArg (fun F : MvPowerSeries (Fin 2) ℂ_[p] ↦ F.subst L01)
      (C.translatedX_add_mul_sq (p := p))
    rw [← MvPowerSeries.substAlgHom_apply hL01, ← MvPowerSeries.substAlgHom_apply hL01] at h2
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, MvPowerSeries.substAlgHom_apply,
      MvPowerSeries.subst_C, hsub01, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2
    exact h2
  have hdx01_eq : dx01 * R01 ^ 3 = 2 * ry01 + a * rx01 * R01 := by
    have h2 := congrArg (fun F : MvPowerSeries (Fin 2) ℂ_[p] ↦ F.subst L01)
      (C.deriv_translatedX_add_mul_cube (p := p))
    rw [← MvPowerSeries.substAlgHom_apply hL01, ← MvPowerSeries.substAlgHom_apply hL01] at h2
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, MvPowerSeries.substAlgHom_apply,
      MvPowerSeries.subst_C, hsub01, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2
    exact h2
  have hdx01_y : dx01 = 2 * (taylorVia ιₚ C.translatedY).subst (linearSeries ![1, 1, 0]) + a * x01 := by
    have h1 := C.pderiv_translatedX_subst_linearSeries (p := p) ![1, 1, 0] (0 : Fin 3)
    rw [New.pderiv_subst_linearSeries] at h1
    simpa [dx01, x01, a] using h1
  -- Curve equations on `Fin 3`.
  have hE0 : y 0 ^ 2 + a * x 0 * y 0 - x 0 ^ 3 - x 0 = 0 :=
    sub_eq_zero.2 <| by linear_combination C.taylorVia_curve_eq_subst_linearSeries (μ 0)
  have hE1 : y 1 ^ 2 + a * x 1 * y 1 - x 1 ^ 3 - x 1 = 0 :=
    sub_eq_zero.2 <| by linear_combination C.taylorVia_curve_eq_subst_linearSeries (μ 1)
  have hE2 : y 2 ^ 2 + a * x 2 * y 2 - x 2 ^ 3 - x 2 = 0 :=
    sub_eq_zero.2 <| by linear_combination C.taylorVia_curve_eq_subst_linearSeries (μ 2)
  -- Key algebraic identity A: `N * Nneg = (R01^2 - rx01 * x 2) * (1 - x 0 * x 2) * (1 - x 1 * x 2)`.
  have hNNneg : N * Nneg = (R01 ^ 2 - rx01 * x 2) * (1 - x 0 * x 2) * (1 - x 1 * x 2) :=
    poly_cubeNum_mul_neg hE0 hE1 hE2
  -- `pderiv 2` of `x, y, a, N, Nneg, D`.
  have hd2x0 : MvPowerSeries.pderiv 2 (x 0) = 0 := by simp [x, μ, C.pderiv_translatedX_subst_linearSeries]
  have hd2y0 : MvPowerSeries.pderiv 2 (y 0) = 0 := by simp [y, μ, C.pderiv_translatedY_subst_linearSeries]
  have hd2x1 : MvPowerSeries.pderiv 2 (x 1) = 0 := by simp [x, μ, C.pderiv_translatedX_subst_linearSeries]
  have hd2y1 : MvPowerSeries.pderiv 2 (y 1) = 0 := by simp [y, μ, C.pderiv_translatedY_subst_linearSeries]
  have hd2x2 : MvPowerSeries.pderiv 2 (x 2) = 2 * y 2 + a * x 2 := by
    simp [x, y, a, μ, C.pderiv_translatedX_subst_linearSeries]
  have hd2y2 : MvPowerSeries.pderiv 2 (y 2) = 1 + 3 * x 2 ^ 2 - a * y 2 := by
    simp [x, y, a, μ, C.pderiv_translatedY_subst_linearSeries]
  have hd2a : MvPowerSeries.pderiv 2 a = 0 := by simp [a]
  have hd2R01 : MvPowerSeries.pderiv 2 R01 = 0 := by
    simp [R01, Derivation.leibniz, hd2x0, hd2x1]
  have hd2Q01 : MvPowerSeries.pderiv 2 Q01 = 0 := by
    simp [Q01, Derivation.leibniz, hd2x0, hd2x1, hd2y0, hd2y1, hd2a]
  have hd2P01 : MvPowerSeries.pderiv 2 P01 = 0 := by
    simp [P01, Derivation.leibniz, hd2x0, hd2x1, hd2y0, hd2y1, hd2a, hd2Q01]
  have hd2N : MvPowerSeries.pderiv 2 N = -(2 * y 2 + a * x 2) * P01 - (1 + 3 * x 2 ^ 2 - a * y 2) * Q01 := by
    simp only [N, map_sub, Derivation.leibniz, hd2R01, hd2P01, hd2Q01, hd2x2, hd2y2,
      smul_eq_mul, mul_zero, zero_sub]
    ring
  have hd2Nneg : MvPowerSeries.pderiv 2 Nneg =
      -(2 * y 2 + a * x 2) * P01 + (1 + 3 * x 2 ^ 2 + a * y 2 + a ^ 2 * x 2) * Q01 := by
    simp only [Nneg, map_add, map_sub, Derivation.leibniz, hd2R01, hd2P01, hd2Q01, hd2x2, hd2y2, hd2a,
      smul_eq_mul, mul_zero, add_zero, zero_add, zero_sub]
    ring
  have hd2D : MvPowerSeries.pderiv 2 D =
      -(1 - x 0 * x 1) * (x 0 * (1 - x 1 * x 2) + x 1 * (1 - x 0 * x 2)) * (2 * y 2 + a * x 2) := by
    simp only [D, Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, hd2x0, hd2x1, hd2x2,
      smul_eq_mul, mul_zero, add_zero, zero_sub]
    ring
  -- Key algebraic identity B: `R01 * (pderiv 2 N * Nneg - N * pderiv 2 Nneg)` equals the `H(u,v) + H(u,-v)` combination!
  have hW_id :
      R01 * (MvPowerSeries.pderiv 2 N * Nneg - N * MvPowerSeries.pderiv 2 Nneg) =
        -x 2 * (2 * ry01 + a * rx01 * R01) * (1 - x 0 * x 2) * (1 - x 1 * x 2) +
        x 2 * (2 * y 0 + a * x 0) * R01 * (R01 ^ 2 - rx01 * x 2) * (1 - x 1 * x 2) +
        x 2 * (2 * y 1 + a * x 1) * R01 * (R01 ^ 2 - rx01 * x 2) * (1 - x 0 * x 2) -
        2 * Q01 * (R01 ^ 2 - rx01 * x 2) * (1 - x 0 * x 2) * (1 - x 1 * x 2) := by
    rw [hd2N, hd2Nneg]
    exact poly_cubeWronskian hE0 hE1 hE2
  -- Compute `∂₂ log Θ_cube = -(g' 111 + g' 001 - g' 101 - g' 011)` via `h_pull_g'`!
  let L2 := -(g'_c ![1, 1, 1] + g'_c ![0, 0, 1] - g'_c ![1, 0, 1] - g'_c ![0, 1, 1])
  have hd2Θ : MvPowerSeries.pderiv 2 Θ_num * Θ_den - Θ_num * MvPowerSeries.pderiv 2 Θ_den =
      Θ_num * Θ_den * L2 := by
    have hθ_d (c : Fin 3 → ℂ_[p]) : MvPowerSeries.pderiv 2 (θ_c c) = -(c 2 • (θ_c c * g'_c c)) :=
      C.pderiv_theta_subst_linearSeries c 2
    have hnum_d : MvPowerSeries.pderiv 2 Θ_num =
        Θ_num * (-(g'_c ![1, 1, 1] + g'_c ![0, 0, 1])) := by
      simp [Θ_num, Derivation.leibniz, hθ_d]
      ring
    have hden_d : MvPowerSeries.pderiv 2 Θ_den =
        Θ_den * (-(g'_c ![1, 0, 1] + g'_c ![0, 1, 1])) := by
      simp [Θ_den, Derivation.leibniz, hθ_d]
      ring
    rw [hnum_d, hden_d]
    dsimp only [L2]
    ring
  -- Express `2 * N * Nneg * L2` using `h_pull_g'` at `(110, 001)`, `(100, 001)`, `(010, 001)`, `(100, 010)`!
  have hH01 : (g'_c ![1, 1, 0] - g'_c ![1, 0, 0] - g'_c ![0, 1, 0]) * R01 = Q01 := by
    have h := h_pull_g' ![1, 0, 0] ![0, 1, 0]
    have hsum : (![1, 0, 0] + ![0, 1, 0] : Fin 3 → ℂ_[p]) = ![1, 1, 0] := by ext i; fin_cases i <;> simp
    rw [hsum] at h; exact h
  have hH02 : (g'_c ![1, 0, 1] - g'_c ![1, 0, 0] - g'_c ![0, 0, 1]) * (1 - x 0 * x 2) =
      x 2 * y 0 + x 0 * y 2 + a * x 0 * x 2 := by
    have h := h_pull_g' ![1, 0, 0] ![0, 0, 1]
    have hsum : (![1, 0, 0] + ![0, 0, 1] : Fin 3 → ℂ_[p]) = ![1, 0, 1] := by ext i; fin_cases i <;> simp
    rw [hsum] at h; exact h
  have hH12 : (g'_c ![0, 1, 1] - g'_c ![0, 1, 0] - g'_c ![0, 0, 1]) * (1 - x 1 * x 2) =
      x 2 * y 1 + x 1 * y 2 + a * x 1 * x 2 := by
    have h := h_pull_g' ![0, 1, 0] ![0, 0, 1]
    have hsum : (![0, 1, 0] + ![0, 0, 1] : Fin 3 → ℂ_[p]) = ![0, 1, 1] := by ext i; fin_cases i <;> simp
    rw [hsum] at h; exact h
  have hH012 : (g'_c ![1, 1, 1] - g'_c ![1, 1, 0] - g'_c ![0, 0, 1]) * (1 - x01 * x 2) =
      x 2 * (taylorVia ιₚ C.translatedY).subst (linearSeries ![1, 1, 0]) + x01 * y 2 + a * x01 * x 2 := by
    have h := h_pull_g' ![1, 1, 0] ![0, 0, 1]
    have hsum : (![1, 1, 0] + ![0, 0, 1] : Fin 3 → ℂ_[p]) = ![1, 1, 1] := by ext i; fin_cases i <;> simp
    rw [hsum] at h; exact h
  -- Now prove `2 * R01 * Nneg * (pderiv 2 N * D - N * pderiv 2 D - N * D * L2) = 0`!
  have h_log_eq : MvPowerSeries.pderiv 2 N * D - N * MvPowerSeries.pderiv 2 D = N * D * L2 := by
    have hR01_unit : IsUnit R01 := ⟨⟨R01, u01, hu01, mul_comm R01 u01 ▸ hu01⟩, rfl⟩
    have h2_unit : IsUnit (2 : MvPowerSeries (Fin 3) ℂ_[p]) :=
      MvPowerSeries.isUnit_iff_constantCoeff.2 (by rw [map_ofNat]; exact (show (2 : ℂ_[p]) ≠ 0 by norm_num).isUnit)
    apply (h2_unit.mul (hR01_unit.mul hNneg_unit)).mul_left_cancel
    -- Split `2 * Nneg * (∂₂ N * D - N * ∂₂ D) = (∂₂ (N * Nneg) * D - 2 * N * Nneg * ∂₂ D) + (∂₂ N * Nneg - N * ∂₂ Nneg) * D`!
    have h_split :
        2 * R01 * Nneg * (MvPowerSeries.pderiv 2 N * D - N * MvPowerSeries.pderiv 2 D) =
          R01 * (MvPowerSeries.pderiv 2 (N * Nneg) * D - 2 * (N * Nneg) * MvPowerSeries.pderiv 2 D) +
            R01 * (MvPowerSeries.pderiv 2 N * Nneg - N * MvPowerSeries.pderiv 2 Nneg) * D := by
      have hleib : MvPowerSeries.pderiv 2 (N * Nneg) =
          N * MvPowerSeries.pderiv 2 Nneg + Nneg * MvPowerSeries.pderiv 2 N := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rw [hleib]; ring
    have hd2_NNneg : MvPowerSeries.pderiv 2 (N * Nneg) =
        (-rx01 * (1 - x 0 * x 2) * (1 - x 1 * x 2) -
          (R01 ^ 2 - rx01 * x 2) * x 0 * (1 - x 1 * x 2) -
          (R01 ^ 2 - rx01 * x 2) * (1 - x 0 * x 2) * x 1) * (2 * y 2 + a * x 2) := by
      rw [hNNneg]
      have hd2_rx01 : MvPowerSeries.pderiv 2 rx01 = 0 := by
        have hd2_two : MvPowerSeries.pderiv (2 : Fin 3) (2 : MvPowerSeries (Fin 3) ℂ_[p]) = 0 := by
          rw [← map_ofNat (MvPowerSeries.C (σ := Fin 3) (R := ℂ_[p])) 2, MvPowerSeries.pderiv_C]
        dsimp only [rx01]
        simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, hd2x0, hd2x1, hd2y0, hd2y1,
          hd2a, hd2_two, smul_eq_mul, mul_zero, add_zero, smul_zero]
      simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
        hd2R01, hd2_rx01, hd2x0, hd2x1, hd2x2, smul_eq_mul, mul_zero, add_zero, zero_sub]
      ring
    -- Also expand `2 * R01 * N * Nneg * D * L2` via `hH01, hH02, hH12, hH012, hNNneg, hx01_eq, hdx01_eq, hdx01_y`!
    have hL2_decomp : L2 =
        -(g'_c ![1, 1, 1] - g'_c ![1, 1, 0] - g'_c ![0, 0, 1]) +
          (g'_c ![1, 0, 1] - g'_c ![1, 0, 0] - g'_c ![0, 0, 1]) +
          (g'_c ![0, 1, 1] - g'_c ![0, 1, 0] - g'_c ![0, 0, 1]) -
          (g'_c ![1, 1, 0] - g'_c ![1, 0, 0] - g'_c ![0, 1, 0]) := by
      dsimp only [L2]; ring
    have hH012_clear :
        2 * (g'_c ![1, 1, 1] - g'_c ![1, 1, 0] - g'_c ![0, 0, 1]) * R01 * (R01 ^ 2 - rx01 * x 2) =
          x 2 * (2 * ry01 + a * rx01 * R01) + rx01 * R01 * (2 * y 2 + a * x 2) := by
      calc 2 * (g'_c ![1, 1, 1] - g'_c ![1, 1, 0] - g'_c ![0, 0, 1]) * R01 * (R01 ^ 2 - rx01 * x 2)
          = 2 * R01 ^ 3 * ((g'_c ![1, 1, 1] - g'_c ![1, 1, 0] - g'_c ![0, 0, 1]) * (1 - x01 * x 2)) := by
              rw [← hx01_eq]; ring
        _ = 2 * R01 ^ 3 * (x 2 * (taylorVia ιₚ C.translatedY).subst (linearSeries ![1, 1, 0]) +
              x01 * y 2 + a * x01 * x 2) := by rw [hH012]
        _ = x 2 * ((2 * (taylorVia ιₚ C.translatedY).subst (linearSeries ![1, 1, 0]) + a * x01) * R01 ^ 3) +
              (x01 * R01 ^ 2) * R01 * (2 * y 2 + a * x 2) := by ring
        _ = x 2 * (2 * ry01 + a * rx01 * R01) + rx01 * R01 * (2 * y 2 + a * x 2) := by
              rw [← hdx01_y, hdx01_eq, hx01_eq]
    have h_lhs_eval :
        2 * R01 * Nneg * (MvPowerSeries.pderiv 2 N * D - N * MvPowerSeries.pderiv 2 D) =
          R01 * (MvPowerSeries.pderiv 2 (N * Nneg) * D - 2 * (N * Nneg) * MvPowerSeries.pderiv 2 D) +
            R01 * (MvPowerSeries.pderiv 2 N * Nneg - N * MvPowerSeries.pderiv 2 Nneg) * D := h_split
    -- Both sides equal the exact same polynomial in `rx01, ry01, R01, Q01, x, y, a`!
    rw [show 2 * (R01 * Nneg) * (MvPowerSeries.pderiv 2 N * D - N * MvPowerSeries.pderiv 2 D) =
          2 * R01 * Nneg * (MvPowerSeries.pderiv 2 N * D - N * MvPowerSeries.pderiv 2 D) by ring,
      h_lhs_eval, hd2_NNneg, hd2D, hW_id,
      show 2 * (R01 * Nneg) * (N * D * L2) = 2 * R01 * (N * Nneg) * D * L2 by ring,
      hNNneg, hL2_decomp]
    exact poly_cubeLogDeriv hH012_clear hH02 hH12 hH01
  -- Conclude `Θ_num * Θ_den_inv = N * (u01 * u02 * u12)` by `eq_of_pderiv_two_eq_of_rescale`!
  have hratio_eq : Θ_num * Θ_den_inv = w := by
    have h_quot_deriv : MvPowerSeries.pderiv 2 (Θ_num * Θ_den_inv * D * (N.invOfUnit 1)) = 0 := by
      have hN_inv : N * N.invOfUnit 1 = 1 := MvPowerSeries.mul_invOfUnit N 1 (by
        simp [N, R01, P01, Q01, hx0, hy0])
      have hd_inv : MvPowerSeries.pderiv 2 (N.invOfUnit 1) =
          -(N.invOfUnit 1) ^ 2 * MvPowerSeries.pderiv 2 N := by
        have h0 := congrArg (MvPowerSeries.pderiv 2) hN_inv
        rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h0
        have h1 := congrArg (N.invOfUnit 1 * ·) h0
        rw [mul_zero] at h1
        linear_combination h1 - MvPowerSeries.pderiv 2 (N.invOfUnit 1) * hN_inv
      have hd_Θinv : MvPowerSeries.pderiv 2 Θ_den_inv =
          -Θ_den_inv ^ 2 * MvPowerSeries.pderiv 2 Θ_den := by
        have h0 := congrArg (MvPowerSeries.pderiv 2) hΘ_den_inv
        rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h0
        have h1 := congrArg (Θ_den_inv * ·) h0
        rw [mul_zero] at h1
        linear_combination h1 - MvPowerSeries.pderiv 2 Θ_den_inv * hΘ_den_inv
      simp only [Derivation.leibniz, hd_inv, hd_Θinv, smul_eq_mul]
      linear_combination
        (Θ_den_inv ^ 2 * D * N.invOfUnit 1) * hd2Θ -
        (Θ_num * Θ_den_inv * (N.invOfUnit 1) ^ 2) * h_log_eq +
        (MvPowerSeries.pderiv 2 Θ_num * Θ_den_inv * D * N.invOfUnit 1 -
          Θ_num * Θ_den_inv * D * L2 * N.invOfUnit 1) * hΘ_den_inv.symm +
        (Θ_num * Θ_den_inv * MvPowerSeries.pderiv 2 D * N.invOfUnit 1 +
          Θ_num * Θ_den_inv * D * L2 * N.invOfUnit 1) * hN_inv.symm
    have h_quot_zero : (Θ_num * Θ_den_inv * D * N.invOfUnit 1).rescale ![1, 1, 0] =
        (1 : MvPowerSeries (Fin 3) ℂ_[p]).rescale ![1, 1, 0] := by
      have hkill_x2 : MvPowerSeries.rescale ![1, 1, 0] (x 2) = 0 := by
        dsimp only [x]
        rw [New.rescale_subst_linearSeries_eq_mul, show linearSeries (![(1 : ℂ_[p]), 1, 0] * μ 2) = 0 by
          simp [linearSeries, μ, Fin.sum_univ_three], PowerSeries.subst_zero_of_constantCoeff_zero C.constantCoeff_taylorVia_translatedX]
      have hkill_y2 : MvPowerSeries.rescale ![1, 1, 0] (y 2) = 0 := by
        dsimp only [y]
        rw [New.rescale_subst_linearSeries_eq_mul, show linearSeries (![(1 : ℂ_[p]), 1, 0] * μ 2) = 0 by
          simp [linearSeries, μ, Fin.sum_univ_three], PowerSeries.subst_zero_of_constantCoeff_zero C.isSeriesGenerator_translatedY.constantCoeff_eq_zero]
      have hθ_r (c : Fin 3 → ℂ_[p]) :
          MvPowerSeries.rescale ![1, 1, 0] (θ_c c) = θ_c ![c 0, c 1, 0] := by
        dsimp only [θ_c]
        rw [New.rescale_subst_linearSeries_eq_mul]
        congr 2; ext i; fin_cases i <;> simp
      have hθ_000 : θ_c ![0, 0, 0] = 1 := by
        dsimp only [θ_c]
        rw [show linearSeries (![(0 : ℂ_[p]), 0, 0]) = 0 by simp [linearSeries, Fin.sum_univ_three],
          PowerSeries.subst_zero_eq_C_constantCoeff, C.constantCoeff_taylorVia_theta, map_one, map_one]
      have hΘ_r : MvPowerSeries.rescale ![1, 1, 0] Θ_num = MvPowerSeries.rescale ![1, 1, 0] Θ_den := by
        simp only [Θ_num, Θ_den, map_mul, hθ_r, Matrix.cons_val_zero, Matrix.cons_val_one, hθ_000, mul_one]
      have hDN_r : MvPowerSeries.rescale ![1, 1, 0] D = MvPowerSeries.rescale ![1, 1, 0] N := by
        simp only [D, N, R01, map_mul, map_sub, map_one, hkill_x2, hkill_y2, mul_zero, zero_mul, sub_zero, mul_one]
      have hΘ_inv_r : MvPowerSeries.rescale ![1, 1, 0] Θ_den * MvPowerSeries.rescale ![1, 1, 0] Θ_den_inv = 1 := by
        rw [← map_mul, hΘ_den_inv, map_one]
      have hN_inv_r : MvPowerSeries.rescale ![1, 1, 0] N * MvPowerSeries.rescale ![1, 1, 0] (N.invOfUnit 1) = 1 := by
        rw [← map_mul, MvPowerSeries.mul_invOfUnit N 1 (by simp [N, R01, P01, Q01, hx0, hy0]), map_one]
      simp only [map_mul, map_one, hΘ_r, hDN_r, hΘ_inv_r, one_mul, hN_inv_r]
    have h_quot_one : Θ_num * Θ_den_inv * D * N.invOfUnit 1 = 1 :=
      eq_of_pderiv_two_eq_of_rescale (by rw [h_quot_deriv, Derivation.map_one_eq_zero]) h_quot_zero
    have hN_inv : N * N.invOfUnit 1 = 1 := MvPowerSeries.mul_invOfUnit N 1 (by
      simp [N, R01, P01, Q01, hx0, hy0])
    have h1 := congrArg (fun z ↦ z * N * (u01 * u02 * u12)) h_quot_one
    dsimp only [w]
    linear_combination h1 - (Θ_num * Θ_den_inv * D * (u01 * u02 * u12)) * hN_inv -
      (Θ_num * Θ_den_inv) * hD_inv
  have h1 := congrArg (Θ_den * ·) hratio_eq
  linear_combination h1 - Θ_num * hΘ_den_inv

end OneDimCube

end New.CMLattice

/-! ## §2. Unconditional `k = ℚ` Witness of `HasCubicalFrameAt (P.thetaModel_rat D.towerExp) p` -/

namespace ERH.GeometricSuppliers

section RatCubicalFrame

private lemma mem_normPairClosure_intCast' {d p : ℕ} [Fact p.Prime] [New.PadicPlace p] (n : ℤ) :
    ((n : ℂ_[p]), ((n : ℂ_[p]) ^ 2)) ∈ New.normPairClosure d := by
  refine subset_closure ⟨(n : ℂ), intCast_mem _ n, ?_⟩
  simp [sq]

private lemma mem_normPairClosure_inv_natCast' {d p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    {N : ℕ} (hN : p.Coprime N) :
    (((N : ℂ_[p])⁻¹), (((N : ℂ_[p])⁻¹) ^ 2)) ∈ New.normPairClosure d := by
  have hN_norm : ‖(N : ℂ_[p])‖ = 1 := hN.norm_natCast_eq_one ℂ_[p]
  have hN_ne : (N : ℂ_[p]) ≠ 0 := norm_pos_iff.1 (by linarith)
  let a : ℕ → ℕ := fun n ↦
    (((ZMod.unitOfCoprime N (hN.pow_left n).symm : (ZMod (p ^ n))ˣ)⁻¹ : ZMod (p ^ n))).val
  have ha_tendsto : Filter.Tendsto (fun n : ℕ ↦ (a n : ℂ_[p])) Filter.atTop
      (nhds ((N : ℂ_[p])⁻¹)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hp_lt : ‖(p : ℂ_[p])‖ < 1 := New.norm_p_lt_one
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp_lt)) ε hε
    refine ⟨max M 1, fun n hn ↦ ?_⟩
    have hzmod : ((a n * N : ℕ) : ZMod (p ^ n)) = 1 := by
      have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
      let u : (ZMod (p ^ n))ˣ := ZMod.unitOfCoprime N (hN.pow_left n).symm
      have h1 : ((a n : ZMod (p ^ n)) * (N : ZMod (p ^ n))) = 1 := by
        simp only [a, ZMod.natCast_zmod_val]
        change (u⁻¹ : (ZMod (p ^ n))ˣ).val * (N : ZMod (p ^ n)) = 1
        rw [← ZMod.coe_unitOfCoprime N (hN.pow_left n).symm]
        exact_mod_cast Units.inv_mul u
      simpa [Nat.cast_mul] using h1
    have h_dvd : ((p ^ n : ℕ) : ℤ) ∣ (a n : ℤ) * (N : ℤ) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simpa [Nat.cast_mul] using sub_eq_zero.2 hzmod
    obtain ⟨k, hk⟩ := h_dvd
    have h_diff : (a n : ℂ_[p]) * (N : ℂ_[p]) - 1 = (p : ℂ_[p]) ^ n * (k : ℂ_[p]) := by
      simpa [Nat.cast_pow] using congrArg (Int.cast (R := ℂ_[p])) hk
    have h_dist : dist (a n : ℂ_[p]) (N : ℂ_[p])⁻¹ ≤ ‖(p : ℂ_[p])‖ ^ n := by
      rw [dist_eq_norm, show (a n : ℂ_[p]) - (N : ℂ_[p])⁻¹ =
        ((a n : ℂ_[p]) * (N : ℂ_[p]) - 1) * (N : ℂ_[p])⁻¹ by field_simp [hN_ne],
        norm_mul, norm_inv, hN_norm, inv_one, mul_one, h_diff, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) n) (intCast_mem (New.valRingCp p) k)
    have h_lt := hM n (le_trans (le_max_left M 1) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg _) n)] at h_lt
    exact h_dist.trans_lt h_lt
  refine mem_closure_iff_seq_limit.2 ⟨fun n ↦ (New.ιₚ (a n : ℂ), New.ιₚ ((a n : ℂ) * conj (a n : ℂ))),
    fun n ↦ ⟨(a n : ℂ), natCast_mem _ (a n), rfl⟩, ?_⟩
  have h_eq : (fun n ↦ (New.ιₚ (a n : ℂ), New.ιₚ ((a n : ℂ) * conj (a n : ℂ)))) =
      fun n ↦ ((a n : ℂ_[p]), (a n : ℂ_[p]) ^ 2) := funext fun n ↦ by simp [sq]
  rw [h_eq]
  exact ha_tendsto.prodMk_nhds (ha_tendsto.pow 2)

private lemma multiSeriesRing_le_of_gens {d p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    {C : New.CMLattice d} {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
    {μ : I → X → ℂ_[p]} {μ' : J → X → ℂ_[p]}
    (h_gen : ∀ j : J, (New.taylorVia New.ιₚ C.translatedY).subst (New.linearSeries (μ' j)) ∈
      C.multiSeriesRing μ) :
    C.multiSeriesRing μ' ≤ C.multiSeriesRing μ := by
  intro H hH
  obtain ⟨G, rfl⟩ := C.mem_multiSeriesRing_iff.1 hH
  choose B hB using fun j : J ↦ C.mem_multiSeriesRing_iff.1 (h_gen j)
  have hB0 (j : J) : MvPowerSeries.constantCoeff (B j) = 0 := by
    apply Subtype.ext
    have h1 := congrArg MvPowerSeries.constantCoeff (hB j)
    rw [C.constantCoeff_subst_translatedY_subst, C.constantCoeff_translatedY_subst_linearSeries,
      MvPowerSeries.constantCoeff_map] at h1
    exact h1
  refine C.mem_multiSeriesRing_iff.2 ⟨G.subst B, ?_⟩
  rw [New.seriesToCp, MvPowerSeries.map_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hB0),
    MvPowerSeries.subst_comp_subst_apply
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by simp [hB0 j])
      (C.hasSubst_translatedY_subst μ)]
  congr 1; funext j; exact hB j

private lemma translatedY_add_mem_multi {d p : ℕ} [Fact p.Prime] [New.PrimeSevenModEight d]
    [New.PadicPlace p] {C : New.CMLattice d} {I X : Type} [Fintype I] [Fintype X]
    {μ : I → X → ℂ_[p]} {c₁ c₂ : X → ℂ_[p]}
    (h₁ : (New.taylorVia New.ιₚ C.translatedY).subst (New.linearSeries c₁) ∈ C.multiSeriesRing μ)
    (h₂ : (New.taylorVia New.ιₚ C.translatedY).subst (New.linearSeries c₂) ∈ C.multiSeriesRing μ) :
    (New.taylorVia New.ιₚ C.translatedY).subst (New.linearSeries (c₁ + c₂)) ∈ C.multiSeriesRing μ := by
  let id2 : Fin 2 → Fin 2 → ℂ_[p] := !![1, 0; 0, 1]
  obtain ⟨G, hG⟩ := C.mem_multiSeriesRing_iff.1 (C.translatedY_add_mem_multiSeriesRing (p := p))
  let L : Fin 2 → MvPowerSeries X ℂ_[p] := fun i ↦ New.linearSeries (![c₁, c₂] i)
  have hL : MvPowerSeries.HasSubst L :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ New.constantCoeff_linearSeries _
  have h_lhs : ((New.taylorVia New.ιₚ C.translatedY).subst (New.linearSeries (1 : Fin 2 → ℂ_[p]))).subst L =
      (New.taylorVia New.ιₚ C.translatedY).subst (New.linearSeries (c₁ + c₂)) := by
    rw [PowerSeries.subst_def, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply (New.hasSubst_linearSeries _).const hL]
    congr 1; funext _
    simp only [New.linearSeries, Fin.sum_univ_two, Pi.one_apply, one_smul]
    rw [MvPowerSeries.subst_add hL, MvPowerSeries.subst_X hL, MvPowerSeries.subst_X hL]
    simp only [L, New.linearSeries, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← Finset.sum_add_distrib, Pi.add_apply, add_smul]
  have h_rhs : ((New.seriesToCp G).subst fun i : Fin 2 ↦
      (New.taylorVia New.ιₚ C.translatedY).subst (New.linearSeries (id2 i))).subst L =
      (New.seriesToCp G).subst fun i : Fin 2 ↦
        (New.taylorVia New.ιₚ C.translatedY).subst (New.linearSeries (![c₁, c₂] i)) := by
    rw [MvPowerSeries.subst_comp_subst_apply (C.hasSubst_translatedY_subst id2) hL]
    congr 1; funext i
    rw [PowerSeries.subst_def, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply (New.hasSubst_linearSeries _).const hL]
    congr 1; funext _
    fin_cases i
    · change (New.linearSeries (id2 0)).subst L = L 0
      rw [New.linearSeries, Fin.sum_univ_two]
      simp [id2, MvPowerSeries.subst_X hL]
    · change (New.linearSeries (id2 1)).subst L = L 1
      rw [New.linearSeries, Fin.sum_univ_two]
      simp [id2, MvPowerSeries.subst_X hL]
  have h_pair : (New.taylorVia New.ιₚ C.translatedY).subst (New.linearSeries (c₁ + c₂)) ∈
      C.multiSeriesRing ![c₁, c₂] := by
    rw [← h_lhs, ← hG, h_rhs]; exact C.mem_multiSeriesRing_iff.2 ⟨G, rfl⟩
  refine multiSeriesRing_le_of_gens (μ' := ![c₁, c₂]) (fun j ↦ ?_) h_pair
  fin_cases j
  · exact h₁
  · exact h₂

private lemma translatedY_smul_mem_multi {d p : ℕ} [Fact p.Prime] [New.PrimeSevenModEight d]
    [New.PadicPlace p] {C : New.CMLattice d} {I X : Type} [Fintype I] [Fintype X]
    {μ : I → X → ℂ_[p]} {δ s : ℂ_[p]} (h_pair : (δ, s) ∈ New.normPairClosure d) {c : X → ℂ_[p]}
    (hc : (New.taylorVia New.ιₚ C.translatedY).subst (New.linearSeries c) ∈ C.multiSeriesRing μ) :
    (New.taylorVia New.ιₚ C.translatedY).subst (New.linearSeries (δ • c)) ∈ C.multiSeriesRing μ := by
  have h_mem := New.CMLattice.subst_mem_multiSeriesRing (fun _ : Unit ↦ c)
    (C.rescale_translatedY_mem_of_mem_normPairClosure h_pair) ()
  have h_resc : (PowerSeries.rescale δ (New.taylorVia New.ιₚ C.translatedY)).subst (New.linearSeries c) =
      (New.taylorVia New.ιₚ C.translatedY).subst (New.linearSeries (δ • c)) := by
    have h1 : PowerSeries.rescale δ (New.taylorVia New.ιₚ C.translatedY) =
        MvPowerSeries.rescale (fun _ : Unit ↦ δ) (New.taylorVia New.ιₚ C.translatedY) := by
      ext n; simpa [PowerSeries.coeff, MvPowerSeries.coeff_rescale] using
        PowerSeries.coeff_rescale (New.taylorVia New.ιₚ C.translatedY) δ n
    rw [PowerSeries.subst_def, PowerSeries.subst_def, h1, MvPowerSeries.rescale_eq_subst,
      MvPowerSeries.subst_comp_subst_apply (.smul_X _) (New.hasSubst_linearSeries c).const]
    congr 1; funext _
    change MvPowerSeries.subst (fun _ ↦ New.linearSeries c)
        (δ • (MvPowerSeries.X () : MvPowerSeries Unit ℂ_[p])) = New.linearSeries (δ • c)
    rw [MvPowerSeries.subst_smul (New.hasSubst_linearSeries c).const,
      MvPowerSeries.subst_X (New.hasSubst_linearSeries c).const]
    simp [New.linearSeries, Finset.smul_sum, smul_smul]
  rw [h_resc] at h_mem
  exact multiSeriesRing_le_of_gens (fun _ ↦ hc) h_mem

private lemma rat_zeta_basis (P : New.Parameters ℚ) (s r : ℕ) :
    ∃ a : P.Φ s → ℤ, P.ζ s ^ r = ∑ τ : P.Φ s, (a τ : P.E s) * P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val := by
  set Φq : Polynomial ℤ := Polynomial.cyclotomic (P.q₁ s) ℤ
  have h_monic : Φq.Monic := Polynomial.cyclotomic.monic (P.q₁ s) ℤ
  have h_card : Fintype.card (P.Φ s) = (P.q₁ s).totient := by
    have h_ab : Module.finrank (New.abelianSubfield ℚ) ℚ = 1 :=
      New.finrank_abelianSubfield_eq_one_of_eq_top New.abelianSubfield_rat
    have h := P.numInfPlaces_E s
    rw [h_ab, one_mul, mul_comm, ← P.totient_q₁_eq] at h
    exact h
  have h_deg : Φq.natDegree = Fintype.card (P.Φ s) := by
    rw [Polynomial.natDegree_cyclotomic, h_card]
  have h_root : Polynomial.aeval (P.ζ s) Φq = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map,
      show Φq.map (algebraMap ℤ (P.E s)) = Polynomial.cyclotomic (P.q₁ s) (P.E s) from
        Polynomial.map_cyclotomic_int (P.q₁ s) (P.E s)]
    exact (P.isPrimitiveRoot_zeta (s := s)).isRoot_cyclotomic (NeZero.pos (P.q₁ s))
  let rem : Polynomial ℤ := Polynomial.X ^ r %ₘ Φq
  have h_eval : Polynomial.aeval (P.ζ s) rem = P.ζ s ^ r := by
    have h_ap := congrArg (Polynomial.aeval (P.ζ s)) (Polynomial.modByMonic_add_div (Polynomial.X ^ r) Φq)
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, h_root, zero_mul, add_zero] at h_ap
    exact h_ap
  have h_rem_lt : rem.natDegree < Fintype.card (P.Φ s) := by
    by_cases h0 : rem = 0
    · rw [h0, Polynomial.natDegree_zero]; exact Fintype.card_pos
    · rw [← h_deg]; exact Polynomial.natDegree_lt_natDegree h0 (Polynomial.degree_modByMonic_lt _ h_monic)
  refine ⟨fun τ ↦ rem.coeff (Fintype.equivFin (P.Φ s) τ).val, ?_⟩
  rw [← h_eval, Polynomial.aeval_eq_sum_range' h_rem_lt, ← Fin.sum_univ_eq_sum_range]
  refine (Fintype.sum_equiv (Fintype.equivFin (P.Φ s)) _ _ fun τ ↦ ?_).symm
  simp [Algebra.smul_def]

private def ratMu (P : New.Parameters ℚ) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p] :
    P.Φ s → P.Φ s → ℂ_[p] := fun τ σ ↦
  New.ιₚ (P.periodFactor s * conj (New.Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val)))

private def ratMu' (P : New.Parameters ℚ) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p] :
    Fin (P.q₁ s) → P.Φ s → ℂ_[p] := fun j σ ↦
  New.ιₚ (P.periodFactor s / (P.q₁ s : ℂ) * conj (New.Φ σ (P.ζ s ^ j.val)))

private def ratMuCopy (P : New.Parameters ℚ) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (κ : Type) : P.Φ s × κ → P.Φ s × κ → ℂ_[p] := fun y z ↦
  if y.2 = z.2 then ratMu P s p y.1 z.1 else 0

private lemma rat_mu'_copy_mem (P : New.Parameters ℚ) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ s)) (κ : Type) [Fintype κ] (j : Fin (P.q₁ s)) (a_idx : κ) :
    (New.taylorVia New.ιₚ P.cmCurve.translatedY).subst
      (New.linearSeries (fun z : P.Φ s × κ ↦ if z.2 = a_idx then ratMu' P s p j z.1 else 0)) ∈
      P.cmCurve.multiSeriesRing (ratMuCopy P s p κ) := by
  obtain ⟨c_int, hc_int⟩ := rat_zeta_basis P s j.val
  have h_vec_eq : (fun z : P.Φ s × κ ↦ if z.2 = a_idx then ratMu' P s p j z.1 else 0) =
      ((P.q₁ s : ℂ_[p])⁻¹) • ∑ τ : P.Φ s, (c_int τ : ℂ_[p]) • ratMuCopy P s p κ (τ, a_idx) := by
    ext ⟨σ, k⟩
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ratMuCopy]
    by_cases hk : k = a_idx
    · subst hk
      simp only [↓reduceIte, ratMu', ratMu]
      have h_phi := congrArg (fun x : P.E s ↦ conj (New.Φ σ x)) hc_int
      simp only [map_sum, map_mul, map_intCast] at h_phi
      have h_iota := congrArg (fun z : ℂ ↦ New.ιₚ (P.periodFactor s / (P.q₁ s : ℂ) * z)) h_phi
      simp only [Finset.mul_sum, map_sum, map_mul, map_div₀, map_natCast, map_intCast] at h_iota
      rw [map_mul, map_div₀, map_natCast, h_iota, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [map_mul]; ring
    · rw [ite_eq_right hk]
      have h0 : ∑ τ : P.Φ s, (c_int τ : ℂ_[p]) * (if a_idx = k then ratMu P s p τ σ else 0) = 0 :=
        Finset.sum_eq_zero fun τ _ ↦ by rw [ite_eq_right (Ne.symm hk), mul_zero]
      rw [h0, mul_zero]
  rw [h_vec_eq]
  refine translatedY_smul_mem_multi (mem_normPairClosure_inv_natCast' hcop) ?_
  suffices h : ∀ S : Finset (P.Φ s),
      (New.taylorVia New.ιₚ P.cmCurve.translatedY).subst
        (New.linearSeries (∑ τ ∈ S, (c_int τ : ℂ_[p]) • ratMuCopy P s p κ (τ, a_idx))) ∈
        P.cmCurve.multiSeriesRing (ratMuCopy P s p κ) from h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, show New.linearSeries (0 : P.Φ s × κ → ℂ_[p]) = 0 by simp [New.linearSeries],
      PowerSeries.subst_zero_of_constantCoeff_zero
        P.cmCurve.isSeriesGenerator_translatedY.constantCoeff_eq_zero]
    exact zero_mem _
  | insert τ S hτ ih =>
    rw [Finset.sum_insert hτ]
    exact translatedY_add_mem_multi
      (translatedY_smul_mem_multi (mem_normPairClosure_intCast' (c_int τ))
        (New.CMLattice.subst_mem_multiSeriesRing (ratMuCopy P s p κ)
          P.cmCurve.isSeriesGenerator_translatedY.generator_mem (τ, a_idx))) ih

private lemma rat_theta_even (P : New.Parameters ℚ) (p : ℕ) [Fact p.Prime] [New.PadicPlace p] :
    PowerSeries.rescale (-1 : ℂ_[p]) (New.taylorVia New.ιₚ P.cmCurve.θ) =
      New.taylorVia New.ιₚ P.cmCurve.θ := by
  have h1 : New.taylorAtZero (fun z : ℂ ↦ P.cmCurve.θ (-z)) = New.taylorAtZero P.cmCurve.θ :=
    congrArg New.taylorAtZero (funext P.cmCurve.theta_neg)
  have h2 : New.taylorAtZero (fun z : ℂ ↦ P.cmCurve.θ (-z)) =
      PowerSeries.rescale (-1 : ℂ) (New.taylorAtZero P.cmCurve.θ) := by
    ext n
    rw [PowerSeries.coeff_rescale]
    simp only [New.taylorAtZero, PowerSeries.coeff_mk, mul_comm ((-1 : ℂ) ^ n)]
    have hiter : iteratedDeriv n (fun z : ℂ ↦ P.cmCurve.θ (-z)) 0 =
        (-1 : ℂ) ^ n * iteratedDeriv n P.cmCurve.θ 0 := by
      simpa [neg_zero] using iteratedDeriv_comp_neg n P.cmCurve.θ 0
    rw [hiter]; ring
  rw [h2] at h1
  ext n
  have h1n := congrArg (fun f ↦ New.ιₚ (PowerSeries.coeff n f)) h1
  simpa [New.taylorVia, PowerSeries.coeff_rescale] using h1n

private lemma rat_cube_factor_mem (P : New.Parameters ℚ) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ s)) (j : Fin (P.q₁ s)) :
    ∃ wj ∈ P.cmCurve.multiSeriesRing (ratMuCopy P s p (Fin 3)),
      let f := (New.taylorVia New.ιₚ P.cmCurve.θ).subst (New.linearSeries (ratMu' P s p j))
      f.subst (Cubical.lin (![1, 1, 1] : Fin 3 → ℂ_[p])) *
        f.subst (Cubical.lin (![1, 0, 0] : Fin 3 → ℂ_[p])) *
        f.subst (Cubical.lin (![0, 1, 0] : Fin 3 → ℂ_[p])) *
        f.subst (Cubical.lin (![0, 0, 1] : Fin 3 → ℂ_[p])) =
      f.subst (Cubical.lin (![1, 1, 0] : Fin 3 → ℂ_[p])) *
        f.subst (Cubical.lin (![1, 0, 1] : Fin 3 → ℂ_[p])) *
        f.subst (Cubical.lin (![0, 1, 1] : Fin 3 → ℂ_[p])) * wj := by
  obtain ⟨w₁, hw₁_mem, hw₁_eq⟩ := P.cmCurve.theta_cube_mem_multiSeriesRing (p := p)
  obtain ⟨G₁, hG₁⟩ := P.cmCurve.mem_multiSeriesRing_iff.1 hw₁_mem
  let id3 : Fin 3 → Fin 3 → ℂ_[p] := !![1, 0, 0; 0, 1, 0; 0, 0, 1]
  let c_copy : Fin 3 → P.Φ s × Fin 3 → ℂ_[p] := fun a_idx z ↦ if z.2 = a_idx then ratMu' P s p j z.1 else 0
  let L : Fin 3 → MvPowerSeries (P.Φ s × Fin 3) ℂ_[p] := fun a_idx ↦ New.linearSeries (c_copy a_idx)
  have hL : MvPowerSeries.HasSubst L :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ New.constantCoeff_linearSeries _
  have hsub_θ (b : Fin 3 → ℂ_[p]) :
      ((New.taylorVia New.ιₚ P.cmCurve.θ).subst (New.linearSeries b)).subst L =
        ((New.taylorVia New.ιₚ P.cmCurve.θ).subst (New.linearSeries (ratMu' P s p j))).subst (Cubical.lin b) := by
    have hlin_b : MvPowerSeries.HasSubst (Cubical.lin (Φ := P.Φ s) b) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun τ ↦ by simp [Cubical.lin]
    rw [PowerSeries.subst_def, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply (New.hasSubst_linearSeries b).const hL,
      MvPowerSeries.subst_comp_subst_apply (New.hasSubst_linearSeries (ratMu' P s p j)).const hlin_b]
    congr 1; funext _
    change (New.linearSeries b).subst L = (New.linearSeries (ratMu' P s p j)).subst (Cubical.lin b)
    rw [← MvPowerSeries.coe_substAlgHom hL, ← MvPowerSeries.coe_substAlgHom hlin_b]
    simp only [New.linearSeries, Cubical.lin, map_sum, map_smul, MvPowerSeries.substAlgHom_X,
      L, c_copy, Fintype.sum_prod_type, Finset.smul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp [smul_smul, mul_comm]
    · intro r _ hr; simp [hr.symm]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hsub_w : w₁.subst L ∈ P.cmCurve.multiSeriesRing (ratMuCopy P s p (Fin 3)) := by
    have h_rhs : w₁.subst L =
        (New.seriesToCp G₁).subst fun a_idx : Fin 3 ↦
          (New.taylorVia New.ιₚ P.cmCurve.translatedY).subst (New.linearSeries (c_copy a_idx)) := by
      have hG₁' : (New.seriesToCp G₁).subst (fun i : Fin 3 ↦
          (New.taylorVia New.ιₚ P.cmCurve.translatedY).subst (New.linearSeries (id3 i))) = w₁ := hG₁
      rw [← hG₁', MvPowerSeries.subst_comp_subst_apply (P.cmCurve.hasSubst_translatedY_subst id3) hL]
      congr 1; funext a_idx
      rw [PowerSeries.subst_def, PowerSeries.subst_def,
        MvPowerSeries.subst_comp_subst_apply (New.hasSubst_linearSeries _).const hL]
      congr 1; funext _
      change (New.linearSeries (id3 a_idx)).subst L = New.linearSeries (c_copy a_idx)
      rw [New.linearSeries, Fin.sum_univ_three, ← MvPowerSeries.coe_substAlgHom hL, map_add, map_add,
        map_smul, map_smul, map_smul, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_X,
        MvPowerSeries.substAlgHom_X]
      fin_cases a_idx <;> simp [id3, L]
    have h_in_c : w₁.subst L ∈ P.cmCurve.multiSeriesRing c_copy := by
      rw [h_rhs]; exact P.cmCurve.mem_multiSeriesRing_iff.2 ⟨G₁, rfl⟩
    have h_gen : ∀ a_idx : Fin 3,
        (New.taylorVia New.ιₚ P.cmCurve.translatedY).subst (New.linearSeries (c_copy a_idx)) ∈
          P.cmCurve.multiSeriesRing (ratMuCopy P s p (Fin 3)) :=
      fun a_idx ↦ by convert rat_mu'_copy_mem P s p hcop (Fin 3) j a_idx using 3; ext z; simp [c_copy]
    exact multiSeriesRing_le_of_gens (μ := ratMuCopy P s p (Fin 3)) (μ' := c_copy) h_gen h_in_c
  refine ⟨w₁.subst L, hsub_w, ?_⟩
  have h_ap := congrArg (fun F : MvPowerSeries (Fin 3) ℂ_[p] ↦ F.subst L) hw₁_eq
  rw [← MvPowerSeries.substAlgHom_apply hL, ← MvPowerSeries.substAlgHom_apply hL] at h_ap
  simp only [map_mul, MvPowerSeries.substAlgHom_apply, hsub_θ] at h_ap
  exact h_ap

/-- **General `k = ℚ` `HasCubicalFrameAt` constructor** for ANY `TM : ERH.ThetaModel P D.towerExp`
realizing `P.ratUnitSeries D.towerExp` and `P.ratCoordSeries D.towerExp` (in particular
`P.thetaModel_rat D.towerExp` below), valid for EVERY prime `p` coprime to `P.q₁ D.towerExp`
(split, inert, and `p = P.d`!). -/
theorem hasCubicalFrameAt_of_ratUnitSeries_ratCoordSeries (P : New.Parameters ℚ) (D : New.Data P)
    (TM : ERH.ThetaModel P D.towerExp)
    (hU : TM.U.map TM.K.val.toRingHom = P.ratUnitSeries D.towerExp)
    (hX : ∀ τ : D.Φ, (TM.X τ).map TM.K.val.toRingHom = P.ratCoordSeries D.towerExp τ)
    (p : ℕ) [hp : Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) :
    HasCubicalFrameAt (D := D) TM p := by
  let s := D.towerExp
  let U₁ : MvPowerSeries D.Φ ℂ_[p] := TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)
  let X₁ : D.Φ → MvPowerSeries D.Φ ℂ_[p] := fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)
  have hX₁_eq (τ : D.Φ) : X₁ τ = (New.taylorVia New.ιₚ P.cmCurve.translatedY).subst (New.linearSeries (ratMu P s p τ)) := by
    change (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom) = _
    rw [← MvPowerSeries.map_map, hX τ, New.Parameters.ratCoordSeries,
      PowerSeries.map_subst (New.hasSubst_linearSeries _)]
    congr 1
    simp only [s, New.linearSeries, ratMu, map_sum, MvPowerSeries.smul_eq_C_mul, map_mul,
      MvPowerSeries.map_C, MvPowerSeries.map_X]
  have hU₁_eq : U₁ = ∏ j : Fin (P.q₁ s),
      ((New.taylorVia New.ιₚ P.cmCurve.θ).subst (New.linearSeries (ratMu' P s p j))) ^ P.q₁ s := by
    change TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) = _
    rw [← MvPowerSeries.map_map, hU, New.Parameters.ratUnitSeries, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_pow, PowerSeries.map_subst (New.hasSubst_linearSeries _)]
    congr 2
    simp only [s, New.linearSeries, ratMu', map_sum, MvPowerSeries.smul_eq_C_mul, map_mul,
      MvPowerSeries.map_C, MvPowerSeries.map_X]
  have hU₁0 : MvPowerSeries.constantCoeff U₁ = 1 := by
    change MvPowerSeries.constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)) = 1
    rw [← MvPowerSeries.map_map, hU, MvPowerSeries.constantCoeff_map,
      P.constantCoeff_ratUnitSeries s, map_one]
  have h_copies_eq (κ : Type) [Fintype κ] (y : D.Φ × κ) :
      Cubical.copies X₁ κ y = (New.taylorVia New.ιₚ P.cmCurve.translatedY).subst
        (New.linearSeries (ratMuCopy P s p κ y)) := by
    change MvPowerSeries.rename (fun τ ↦ (τ, y.2)) (X₁ y.1) = _
    rw [hX₁_eq y.1, MvPowerSeries.rename_eq_subst, PowerSeries.subst_def, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply (New.hasSubst_linearSeries _).const (.X_comp _)]
    congr 1; funext _
    change (New.linearSeries (ratMu P s p y.1)).subst (MvPowerSeries.X ∘ fun τ ↦ (τ, y.2)) = _
    rw [← MvPowerSeries.coe_substAlgHom (.X_comp _)]
    simp only [New.linearSeries, map_sum, map_smul, MvPowerSeries.substAlgHom_X, Function.comp_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.sum_eq_single y.2]
    · simp [ratMuCopy]
    · intro k _ hk; simp [ratMuCopy, hk.symm]
    · intro h; exact absurd (Finset.mem_univ y.2) h
  have h_mem_intHom (κ : Type) [Fintype κ] {F : MvPowerSeries (D.Φ × κ) ℂ_[p]}
      (hF : F ∈ P.cmCurve.multiSeriesRing (ratMuCopy P s p κ)) :
      F ∈ (Cubical.intHom (New.valRingCp p)
        (Cubical.constantCoeff_copies (constantCoeff_coord_map (p := p) TM) κ)).range := by
    obtain ⟨G, rfl⟩ := P.cmCurve.mem_multiSeriesRing_iff.1 hF
    refine ⟨G, ?_⟩
    rw [Cubical.intHom_apply]
    congr 1; funext y; exact h_copies_eq κ y
  have hU₁_norm : MvPowerSeries.C (MvPowerSeries.constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))⁻¹ *
      TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) = U₁ := by
    change MvPowerSeries.C (MvPowerSeries.constantCoeff U₁)⁻¹ * U₁ = U₁
    rw [hU₁0, inv_one, map_one, one_mul]
  refine hasCubicalFrameAt_of_group_cube_symm TM ?_ ?_ ?_
  · -- (1) `group`: `X₁ τ (z₀ + z₁) ∈ (Cubical.intHom ...).range`
    intro τ
    refine h_mem_intHom (Fin 2) ?_
    have h_eq : (X₁ τ).subst (fun τ' ↦ (MvPowerSeries.X (τ', (0 : Fin 2)) + MvPowerSeries.X (τ', 1) :
        MvPowerSeries (D.Φ × Fin 2) ℂ_[p])) =
        (New.taylorVia New.ιₚ P.cmCurve.translatedY).subst
          (New.linearSeries (ratMuCopy P s p (Fin 2) (τ, 0) + ratMuCopy P s p (Fin 2) (τ, 1))) := by
      have hs2 : MvPowerSeries.HasSubst (fun τ' : D.Φ ↦
          (MvPowerSeries.X (τ', (0 : Fin 2)) + MvPowerSeries.X (τ', 1) : MvPowerSeries (D.Φ × Fin 2) ℂ_[p])) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp
      rw [hX₁_eq τ, PowerSeries.subst_def, PowerSeries.subst_def,
        MvPowerSeries.subst_comp_subst_apply (New.hasSubst_linearSeries _).const hs2]
      congr 1; funext _
      change (New.linearSeries (ratMu P s p τ)).subst _ = _
      rw [← MvPowerSeries.coe_substAlgHom hs2]
      simp only [New.linearSeries, map_sum, map_smul, MvPowerSeries.substAlgHom_X, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Fin.sum_univ_two]
      simp [ratMuCopy, smul_add]
    rw [h_eq]
    exact translatedY_add_mem_multi
      (New.CMLattice.subst_mem_multiSeriesRing (ratMuCopy P s p (Fin 2))
        P.cmCurve.isSeriesGenerator_translatedY.generator_mem (τ, 0))
      (New.CMLattice.subst_mem_multiSeriesRing (ratMuCopy P s p (Fin 2))
        P.cmCurve.isSeriesGenerator_translatedY.generator_mem (τ, 1))
  · -- (2) `cube`: from `rat_cube_factor_mem`!
    choose wj hwj_mem hwj_eq using fun j ↦ rat_cube_factor_mem P s p hcop j
    refine ⟨∏ j : Fin (P.q₁ s), wj j ^ P.q₁ s,
      h_mem_intHom (Fin 3) (prod_mem fun j _ ↦ pow_mem (hwj_mem j) _), ?_⟩
    simp only [hU₁_norm]
    have h_sub_prod (b : Fin 3 → ℂ_[p]) :
        U₁.subst (Cubical.lin b) = ∏ j : Fin (P.q₁ s),
          (((New.taylorVia New.ιₚ P.cmCurve.θ).subst (New.linearSeries (ratMu' P s p j))).subst (Cubical.lin b)) ^ P.q₁ s := by
      have hb : MvPowerSeries.HasSubst (Cubical.lin (Φ := D.Φ) b) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp [Cubical.lin]
      rw [hU₁_eq, ← MvPowerSeries.substAlgHom_apply hb, map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ by rw [map_pow, MvPowerSeries.substAlgHom_apply]
    simp only [h_sub_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [← mul_pow]
    exact congrArg (· ^ P.q₁ s) (hwj_eq j)
  · -- (3) `symm`: `U₁(-Z) = U₁(Z) * 1` from `rat_theta_even`!
    refine ⟨1, ⟨1, map_one _⟩, ?_⟩
    rw [mul_one, hU₁_norm]
    have h_neg_s : MvPowerSeries.HasSubst (fun τ : D.Φ ↦ (-1 : ℂ_[p]) • (MvPowerSeries.X τ : MvPowerSeries D.Φ ℂ_[p])) :=
      .smul_X _
    rw [hU₁_eq, ← MvPowerSeries.substAlgHom_apply h_neg_s, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_pow, MvPowerSeries.substAlgHom_apply]
    congr 1
    rw [show ((New.taylorVia New.ιₚ P.cmCurve.θ).subst (New.linearSeries (ratMu' P s p j))).subst
          (fun τ : D.Φ ↦ (-1 : ℂ_[p]) • (MvPowerSeries.X τ : MvPowerSeries D.Φ ℂ_[p])) =
        ((New.taylorVia New.ιₚ P.cmCurve.θ).subst (New.linearSeries (ratMu' P s p j))).rescale (fun _ ↦ (-1 : ℂ_[p])) by
          rw [MvPowerSeries.rescale_eq_subst]; rfl,
      New.rescale_subst_linearSeries_eq_mul]
    have h_resc_eq : (PowerSeries.rescale (-1 : ℂ_[p]) (New.taylorVia New.ιₚ P.cmCurve.θ)).subst
        (New.linearSeries (ratMu' P s p j)) =
        (New.taylorVia New.ιₚ P.cmCurve.θ).subst (New.linearSeries ((fun _ ↦ (-1 : ℂ_[p])) * ratMu' P s p j)) := by
      have hres : PowerSeries.rescale (-1 : ℂ_[p]) (New.taylorVia New.ιₚ P.cmCurve.θ) =
          MvPowerSeries.rescale (fun _ : Unit ↦ (-1 : ℂ_[p])) (New.taylorVia New.ιₚ P.cmCurve.θ) := by
        ext n; simpa [PowerSeries.coeff, MvPowerSeries.coeff_rescale] using
          PowerSeries.coeff_rescale (New.taylorVia New.ιₚ P.cmCurve.θ) (-1 : ℂ_[p]) n
      rw [PowerSeries.subst_def, PowerSeries.subst_def, hres, MvPowerSeries.rescale_eq_subst,
        MvPowerSeries.subst_comp_subst_apply (.smul_X _) (New.hasSubst_linearSeries _).const]
      congr 1; funext _
      change MvPowerSeries.subst (fun _ ↦ New.linearSeries (ratMu' P s p j))
          ((-1 : ℂ_[p]) • (MvPowerSeries.X () : MvPowerSeries Unit ℂ_[p])) =
        New.linearSeries ((fun _ ↦ (-1 : ℂ_[p])) * ratMu' P s p j)
      rw [MvPowerSeries.subst_smul (New.hasSubst_linearSeries _).const,
        MvPowerSeries.subst_X (New.hasSubst_linearSeries _).const]
      simp [New.linearSeries, Finset.smul_sum, smul_smul]
    rw [← h_resc_eq, rat_theta_even]

/-- **UNCONDITIONAL `k = ℚ` WITNESS OF `HasCubicalFrameAt (P.thetaModel_rat D.towerExp) p`:**
for EVERY `P : New.Parameters ℚ`, EVERY `D : New.Data P`, and EVERY prime `p` coprime to
`P.q₁ D.towerExp` (split, inert, and `p = P.d`!), the canonical unconditional rational theta model
`P.thetaModel_rat D.towerExp` satisfies `HasCubicalFrameAt (P.thetaModel_rat D.towerExp) p`. -/
theorem hasCubicalFrameAt_thetaModel_rat (P : New.Parameters ℚ) (D : New.Data P)
    (p : ℕ) [hp : Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) :
    HasCubicalFrameAt (D := D) (P.thetaModel_rat D.towerExp) p :=
  hasCubicalFrameAt_of_ratUnitSeries_ratCoordSeries P D (P.thetaModel_rat D.towerExp)
    (P.thetaModel_rat_U D.towerExp) (P.thetaModel_rat_X D.towerExp) p hcop

end RatCubicalFrame

end ERH.GeometricSuppliers

end
