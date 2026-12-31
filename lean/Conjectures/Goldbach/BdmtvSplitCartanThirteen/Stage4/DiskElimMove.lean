import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskSeries
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.PadicIntegrals
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindPairing
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindBidiff
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalShift
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalReadout

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination Moving-Family Engine

Provides the general analytic and algebraic moving-family machinery over `PowerSeries ℤ_[7]`:
1. `PowerSeries ℤ_[7]` unit inversion (`invUnitPS`, `modSer5Inv`) and matrix linear algebra
   (`invMatPS`, `solveMatPS`, `evalPS_mat_mulVec`).
2. Exact power-series factor cancellation (`divXPowPS`, `divLinearPS`,
   `log7_evalPS_unit_div_eq_intPS`, `log7_evalPS_ratio_cancel`, `log7_evalPS_div_of_mul_cancel`).
3. Power-series composition (`compPS`, `ModSer5.comp`), the 7-adic integral chain rule
   (`intPS_compPS_eq`), and the composed bidifferential convergent series
   (`pairThirdKindAll_compPS_series`, `ModBiv4.evalDoubleInt3`).
4. Recursive power-series Hensel root lifting (`henselRootPS`, `evalV_BivPS`,
   `evalV_BivModSer5`) with pointwise vanishing, uniqueness, and mod-`7^5` characterization.
5. Self-cancelling `V_3` moving-family theorem (`v3MovingFamily`, `v3_moving_family`,
   `v3_moving_family_of_disjoint`).
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology
open scoped Classical Matrix

/-! ## Section 1: `PowerSeries ℤ_[7]` Linear Algebra (`invUnitPS`, `invMatPS`, `solveMatPS`) -/

/-- Formal inverse of a truncated power series in `ModSer5` (valid whenever `mod5To7 u.c0 ≠ 0`). -/
def modSer5Inv (u : ModSer5) : ModSer5 :=
  let i0 := u.c0⁻¹
  let b0 := i0
  let b1 := -i0 * (u.c1 * b0)
  let b2 := -i0 * (u.c1 * b1 + u.c2 * b0)
  let b3 := -i0 * (u.c1 * b2 + u.c2 * b1 + u.c3 * b0)
  let b4 := -i0 * (u.c1 * b3 + u.c2 * b2 + u.c3 * b1 + u.c4 * b0)
  ⟨b0, b1, b2, b3, b4⟩

private theorem zmod5_mul_inv_eq_one_of_mod5To7_ne_zero {a : ZMod (7 ^ 5)}
    (ha : mod5To7 a ≠ 0) : a * a⁻¹ = 1 := by
  have hnot7 : ¬ (7 ∣ a.val) := by
    intro hdvd
    apply ha
    have ha_eq : a = (a.val : ZMod (7 ^ 5)) := (ZMod.natCast_zmod_val a).symm
    rw [ha_eq, map_natCast, ZMod.natCast_eq_zero_iff]
    exact hdvd
  have hcop7 : Nat.Coprime a.val 7 :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr hnot7 |>.symm
  have hcop : Nat.Coprime a.val (7 ^ 5) := hcop7.pow_right 5
  have hu : IsUnit a := (ZMod.isUnit_iff_coprime a.val (7 ^ 5)).mpr hcop |> fun h => by
    rwa [ZMod.natCast_zmod_val] at h
  exact ZMod.mul_inv_of_unit a hu

theorem mul_modSer5Inv (u : ModSer5) (hu : mod5To7 u.c0 ≠ 0) :
    u * modSer5Inv u = 1 := by
  have h0 : u.c0 * u.c0⁻¹ = 1 := zmod5_mul_inv_eq_one_of_mod5To7_ne_zero hu
  apply ModSer5.ext
  · change u.c0 * u.c0⁻¹ = 1; exact h0
  · simp only [ModSer5.mul_c1, ModSer5.one_c1, modSer5Inv]
    linear_combination -(u.c1 * u.c0⁻¹) * h0
  · simp only [ModSer5.mul_c2, ModSer5.one_c2, modSer5Inv]
    linear_combination -(u.c1 * (-u.c0⁻¹ * (u.c1 * u.c0⁻¹)) + u.c2 * u.c0⁻¹) * h0
  · simp only [ModSer5.mul_c3, ModSer5.one_c3, modSer5Inv]
    linear_combination -(u.c1 * (-u.c0⁻¹ * (u.c1 * (-u.c0⁻¹ * (u.c1 * u.c0⁻¹)) + u.c2 * u.c0⁻¹)) +
      u.c2 * (-u.c0⁻¹ * (u.c1 * u.c0⁻¹)) + u.c3 * u.c0⁻¹) * h0
  · simp only [ModSer5.mul_c4, ModSer5.one_c4, modSer5Inv]
    linear_combination -(u.c1 * (-u.c0⁻¹ * (u.c1 * (-u.c0⁻¹ * (u.c1 * (-u.c0⁻¹ * (u.c1 * u.c0⁻¹)) + u.c2 * u.c0⁻¹)) +
      u.c2 * (-u.c0⁻¹ * (u.c1 * u.c0⁻¹)) + u.c3 * u.c0⁻¹)) +
      u.c2 * (-u.c0⁻¹ * (u.c1 * (-u.c0⁻¹ * (u.c1 * u.c0⁻¹)) + u.c2 * u.c0⁻¹)) +
      u.c3 * (-u.c0⁻¹ * (u.c1 * u.c0⁻¹)) + u.c4 * u.c0⁻¹) * h0

theorem modSer5Inv_mul (u : ModSer5) (hu : mod5To7 u.c0 ≠ 0) :
    modSer5Inv u * u = 1 := by
  rw [mul_comm, mul_modSer5Inv u hu]

/-- Multiplicative inverse in `PowerSeries ℤ_[7]` of any unit power series (`u(0) ≢ 0 mod 7`). -/
noncomputable def invUnitPS (u : PowerSeries ℤ_[7])
    (hu : PadicInt.toZMod (PowerSeries.constantCoeff u) ≠ 0) : PowerSeries ℤ_[7] :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr hu)).unit⁻¹.1

theorem mul_invUnitPS (u : PowerSeries ℤ_[7])
    (hu : PadicInt.toZMod (PowerSeries.constantCoeff u) ≠ 0) :
    u * invUnitPS u hu = 1 :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr hu)).mul_val_inv

theorem invUnitPS_mul (u : PowerSeries ℤ_[7])
    (hu : PadicInt.toZMod (PowerSeries.constantCoeff u) ≠ 0) :
    invUnitPS u hu * u = 1 :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr hu)).val_inv_mul

theorem invUnitPS_unique {u v : PowerSeries ℤ_[7]}
    (hu : PadicInt.toZMod (PowerSeries.constantCoeff u) ≠ 0) (huv : u * v = 1) :
    v = invUnitPS u hu := by
  calc v = 1 * v := (one_mul v).symm
    _ = (invUnitPS u hu * u) * v := by rw [invUnitPS_mul u hu]
    _ = invUnitPS u hu * (u * v) := by ring
    _ = invUnitPS u hu := by rw [huv, mul_one]

theorem toModSer5_invUnitPS (u : PowerSeries ℤ_[7])
    (hu : PadicInt.toZMod (PowerSeries.constantCoeff u) ≠ 0) :
    toModSer5 (invUnitPS u hu) = modSer5Inv (toModSer5 u) := by
  have h1 : toModSer5 (invUnitPS u hu) * toModSer5 u = 1 := by
    rw [← map_mul, invUnitPS_mul, map_one]
  have hu5 : mod5To7 (toModSer5 u).c0 ≠ 0 := by
    change mod5To7 (PadicInt.toZModPow 5 (PowerSeries.coeff 0 u)) ≠ 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    have hcomp : mod5To7 (PadicInt.toZModPow 5 (PowerSeries.constantCoeff u)) =
        PadicInt.toZMod (PowerSeries.constantCoeff u) :=
      toZMod_comp_toZModPow 5 (by omega) _
    rwa [hcomp]
  exact modSer5_eq_of_mul_eq_one h1 (modSer5Inv_mul (toModSer5 u) hu5)

theorem evalPS_invUnitPS_mul (u : PowerSeries ℤ_[7])
    (hu : PadicInt.toZMod (PowerSeries.constantCoeff u) ≠ 0)
    {t : ℤ_[7]} (ht : (7 : ℤ_[7]) ∣ t) :
    evalPS t ht u * evalPS t ht (invUnitPS u hu) = 1 := by
  rw [← map_mul, mul_invUnitPS, map_one]

/-- Exact inverse of a square matrix over `PowerSeries ℤ_[7]` whose determinant has unit constant term. -/
noncomputable def invMatPS {k : ℕ} (M : Matrix (Fin k) (Fin k) (PowerSeries ℤ_[7]))
    (hdet : PadicInt.toZMod (PowerSeries.constantCoeff M.det) ≠ 0) :
    Matrix (Fin k) (Fin k) (PowerSeries ℤ_[7]) :=
  invUnitPS M.det hdet • M.adjugate

theorem mul_invMatPS {k : ℕ} (M : Matrix (Fin k) (Fin k) (PowerSeries ℤ_[7]))
    (hdet : PadicInt.toZMod (PowerSeries.constantCoeff M.det) ≠ 0) :
    M * invMatPS M hdet = 1 := by
  unfold invMatPS
  rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, invUnitPS_mul, one_smul]

theorem invMatPS_mul {k : ℕ} (M : Matrix (Fin k) (Fin k) (PowerSeries ℤ_[7]))
    (hdet : PadicInt.toZMod (PowerSeries.constantCoeff M.det) ≠ 0) :
    invMatPS M hdet * M = 1 := by
  unfold invMatPS
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, invUnitPS_mul, one_smul]

/-- Exact linear-system solver `M⁻¹ *ᵥ rhs` over `PowerSeries ℤ_[7]`. -/
noncomputable def solveMatPS {k : ℕ} (M : Matrix (Fin k) (Fin k) (PowerSeries ℤ_[7]))
    (hdet : PadicInt.toZMod (PowerSeries.constantCoeff M.det) ≠ 0)
    (rhs : Fin k → PowerSeries ℤ_[7]) : Fin k → PowerSeries ℤ_[7] :=
  invMatPS M hdet *ᵥ rhs

theorem mulVec_solveMatPS {k : ℕ} (M : Matrix (Fin k) (Fin k) (PowerSeries ℤ_[7]))
    (hdet : PadicInt.toZMod (PowerSeries.constantCoeff M.det) ≠ 0)
    (rhs : Fin k → PowerSeries ℤ_[7]) :
    M *ᵥ solveMatPS M hdet rhs = rhs := by
  unfold solveMatPS
  rw [Matrix.mulVec_mulVec, mul_invMatPS, Matrix.one_mulVec]

theorem solveMatPS_unique {k : ℕ} (M : Matrix (Fin k) (Fin k) (PowerSeries ℤ_[7]))
    (hdet : PadicInt.toZMod (PowerSeries.constantCoeff M.det) ≠ 0)
    {rhs x : Fin k → PowerSeries ℤ_[7]} (hx : M *ᵥ x = rhs) :
    x = solveMatPS M hdet rhs := by
  unfold solveMatPS
  rw [← hx, Matrix.mulVec_mulVec, invMatPS_mul, Matrix.one_mulVec]

theorem evalPS_mat_mulVec_at {k l : ℕ} (M : Matrix (Fin k) (Fin l) (PowerSeries ℤ_[7]))
    (v : Fin l → PowerSeries ℤ_[7]) {t : ℤ_[7]} (ht : (7 : ℤ_[7]) ∣ t) :
    M.map (evalPS t ht) *ᵥ (evalPS t ht ∘ v) = evalPS t ht ∘ (M *ᵥ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem evalPS_mat_mulVec {k l : ℕ} (M : Matrix (Fin k) (Fin l) (PowerSeries ℤ_[7]))
    (v : Fin l → PowerSeries ℤ_[7]) (m : ℤ_[7]) :
    M.map (evalPS (7 * m) (dvd_mul_right 7 m)) *ᵥ (evalPS (7 * m) (dvd_mul_right 7 m) ∘ v) =
      evalPS (7 * m) (dvd_mul_right 7 m) ∘ (M *ᵥ v) :=
  evalPS_mat_mulVec_at M v (dvd_mul_right 7 m)

/-! ## Section 2: Exact Power-Series Factor Cancellation (`divXPowPS`, `divLinearPS`, `log7`) -/

/-- Exact division by `X ^ k` in `PowerSeries ℤ_[7]` for any series vanishing to order `≥ k`. -/
noncomputable def divXPowPS (k : ℕ) (f : PowerSeries ℤ_[7])
    (_hf : ∀ j < k, PowerSeries.coeff j f = 0) : PowerSeries ℤ_[7] :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + k) f

theorem coeff_divXPowPS (k : ℕ) (f : PowerSeries ℤ_[7])
    (hf : ∀ j < k, PowerSeries.coeff j f = 0) (n : ℕ) :
    PowerSeries.coeff n (divXPowPS k f hf) = PowerSeries.coeff (n + k) f :=
  PowerSeries.coeff_mk n _

theorem eq_X_pow_mul_divXPowPS (k : ℕ) (f : PowerSeries ℤ_[7])
    (hf : ∀ j < k, PowerSeries.coeff j f = 0) :
    f = PowerSeries.X ^ k * divXPowPS k f hf := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hkn
  · rw [coeff_divXPowPS, Nat.sub_add_cancel hkn]
  · exact hf n (by omega)

theorem evalPS_divXPowPS (k : ℕ) (f : PowerSeries ℤ_[7])
    (hf : ∀ j < k, PowerSeries.coeff j f = 0) {t : ℤ_[7]} (ht : (7 : ℤ_[7]) ∣ t) :
    evalPS t ht f = t ^ k * evalPS t ht (divXPowPS k f hf) := by
  conv_lhs => rw [eq_X_pow_mul_divXPowPS k f hf]
  rw [map_mul, map_pow, evalPS_X]

/-- Exact linear-factor division by `X - C (7 * m₀)` in `PowerSeries ℤ_[7]` via `shiftPS`. -/
noncomputable def divLinearPS (m₀ : ℤ_[7]) (f : PowerSeries ℤ_[7])
    (h0 : evalPS (7 * m₀) (dvd_mul_right 7 m₀) f = 0) : PowerSeries ℤ_[7] :=
  shiftPS (-m₀) (divXPowPS 1 (shiftPS m₀ f) fun j hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftPS]
    exact h0)

theorem eq_X_sub_mul_divLinearPS (m₀ : ℤ_[7]) (f : PowerSeries ℤ_[7])
    (h0 : evalPS (7 * m₀) (dvd_mul_right 7 m₀) f = 0) :
    f = (PowerSeries.X - PowerSeries.C (7 * m₀)) * divLinearPS m₀ f h0 := by
  have hshift := eq_X_pow_mul_divXPowPS 1 (shiftPS m₀ f) (fun j hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftPS]
    exact h0)
  rw [pow_one] at hshift
  have h1 := congrArg (shiftPS (-m₀)) hshift
  rw [shiftPS_neg_cancel, map_mul, shiftPS_X] at h1
  simpa [divLinearPS, mul_neg, sub_eq_add_neg] using h1

theorem toZMod_constantCoeff_divLinearPS (m₀ : ℤ_[7]) (f : PowerSeries ℤ_[7])
    (h0 : evalPS (7 * m₀) (dvd_mul_right 7 m₀) f = 0) :
    PadicInt.toZMod (PowerSeries.constantCoeff (divLinearPS m₀ f h0)) =
      PadicInt.toZMod (PowerSeries.coeff 1 f) := by
  have h1 := congrArg (PowerSeries.coeff 0) (toZMod_shiftPS (-m₀) (divXPowPS 1 (shiftPS m₀ f) (fun j hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftPS]
    exact h0)))
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_divXPowPS, zero_add] at h1
  have h2 := congrArg (PowerSeries.coeff 1) (toZMod_shiftPS m₀ f)
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at h2
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  exact h1.trans h2

theorem intPS_sub (f g : PowerSeries ℤ_[7]) (m : ℤ_[7]) :
    intPS (f - g) m = intPS f m - intPS g m := by
  have h := intPS_add (f - g) g m
  rw [sub_add_cancel] at h
  linear_combination -h

private theorem coe_evalPS_ne_zero_of_unit (p : PowerSeries ℤ_[7])
    (hp : PadicInt.toZMod (PowerSeries.constantCoeff p) ≠ 0) {t : ℤ_[7]} (ht : (7 : ℤ_[7]) ∣ t) :
    (evalPS t ht p : ℚ_[7]) ≠ 0 := by
  intro h0
  have hz : evalPS t ht p = 0 := PadicInt.coe_eq_zero.mp h0
  have hm := congrArg PadicInt.toZMod hz
  rw [toZMod_evalPS, map_zero] at hm
  exact hp hm

/-- Exact logarithmic integral formula for ratios of unit power series on `7 ℤ_[7]`. -/
theorem log7_evalPS_unit_div_eq_intPS (p q : PowerSeries ℤ_[7])
    (hp : PadicInt.toZMod (PowerSeries.constantCoeff p) ≠ 0)
    (hq : PadicInt.toZMod (PowerSeries.constantCoeff q) ≠ 0)
    (m : ℤ_[7]) :
    log7 ((evalPS (7 * m) (dvd_mul_right 7 m) p : ℚ_[7]) /
          (evalPS (7 * m) (dvd_mul_right 7 m) q : ℚ_[7])) =
      log7 ((evalPS 0 (dvd_zero 7) p : ℚ_[7]) / (evalPS 0 (dvd_zero 7) q : ℚ_[7])) +
      intPS (derivPS p * invUnitPS p hp - derivPS q * invUnitPS q hq) m := by
  have hp_m : (evalPS (7 * m) (dvd_mul_right 7 m) p : ℚ_[7]) ≠ 0 :=
    coe_evalPS_ne_zero_of_unit p hp (dvd_mul_right 7 m)
  have hq_m : (evalPS (7 * m) (dvd_mul_right 7 m) q : ℚ_[7]) ≠ 0 :=
    coe_evalPS_ne_zero_of_unit q hq (dvd_mul_right 7 m)
  have hp_0 : (evalPS 0 (dvd_zero 7) p : ℚ_[7]) ≠ 0 :=
    coe_evalPS_ne_zero_of_unit p hp (dvd_zero 7)
  have hq_0 : (evalPS 0 (dvd_zero 7) q : ℚ_[7]) ≠ 0 :=
    coe_evalPS_ne_zero_of_unit q hq (dvd_zero 7)
  have hp0_eq : evalPS (7 * 0) (dvd_mul_right 7 0) p = evalPS 0 (dvd_zero 7) p := by
    change evalPSFun (7 * 0) p = evalPSFun 0 p; rw [mul_zero]
  have hq0_eq : evalPS (7 * 0) (dvd_mul_right 7 0) q = evalPS 0 (dvd_zero 7) q := by
    change evalPSFun (7 * 0) q = evalPSFun 0 q; rw [mul_zero]
  have hlp := log7_evalPS_div_eq_intPS_logDeriv p hp m 0
  have hlq := log7_evalPS_div_eq_intPS_logDeriv q hq m 0
  dsimp only at hlp hlq
  rw [intPS_zero, sub_zero, hp0_eq, log7_div hp_m hp_0] at hlp
  rw [intPS_zero, sub_zero, hq0_eq, log7_div hq_m hq_0] at hlq
  rw [log7_div hp_m hq_m, log7_div hp_0 hq_0, intPS_sub]
  unfold invUnitPS
  linear_combination hlp - hlq

/-- Common-factor cancellation inside `log7` of a ratio of power series evaluations. -/
theorem log7_evalPS_ratio_cancel {f g u p q : PowerSeries ℤ_[7]}
    (hf : f = u * p) (hg : g = u * q) {m : ℤ_[7]}
    (hu : evalPS (7 * m) (dvd_mul_right 7 m) u ≠ 0) :
    log7 ((evalPS (7 * m) (dvd_mul_right 7 m) f : ℚ_[7]) /
          (evalPS (7 * m) (dvd_mul_right 7 m) g : ℚ_[7])) =
      log7 ((evalPS (7 * m) (dvd_mul_right 7 m) p : ℚ_[7]) /
            (evalPS (7 * m) (dvd_mul_right 7 m) q : ℚ_[7])) := by
  have huQ : (evalPS (7 * m) (dvd_mul_right 7 m) u : ℚ_[7]) ≠ 0 :=
    fun h0 => hu (PadicInt.coe_eq_zero.mp h0)
  rw [hf, hg, map_mul, map_mul, PadicInt.coe_mul, PadicInt.coe_mul, mul_div_mul_left _ _ huQ]

/-- Combined common-factor cancellation and logarithmic integral formula. -/
theorem log7_evalPS_div_of_mul_cancel {f g u p q : PowerSeries ℤ_[7]}
    (hf : f = u * p) (hg : g = u * q)
    (hp : PadicInt.toZMod (PowerSeries.constantCoeff p) ≠ 0)
    (hq : PadicInt.toZMod (PowerSeries.constantCoeff q) ≠ 0)
    {m : ℤ_[7]} (hu : evalPS (7 * m) (dvd_mul_right 7 m) u ≠ 0) :
    log7 ((evalPS (7 * m) (dvd_mul_right 7 m) f : ℚ_[7]) /
          (evalPS (7 * m) (dvd_mul_right 7 m) g : ℚ_[7])) =
      log7 ((evalPS 0 (dvd_zero 7) p : ℚ_[7]) / (evalPS 0 (dvd_zero 7) q : ℚ_[7])) +
      intPS (derivPS p * invUnitPS p hp - derivPS q * invUnitPS q hq) m := by
  rw [log7_evalPS_ratio_cancel hf hg hu, log7_evalPS_unit_div_eq_intPS p q hp hq m]

/-! ## Section 3: Power-Series Composition (`compPS`), Integral Chain Rule, and Composed Bidifferential -/

/-- General formal power series composition `f(s(T))` over any commutative ring `R`
(well-behaved as a ring homomorphism whenever `PowerSeries.constantCoeff s = 0`). -/
noncomputable def compPSGen {R : Type*} [CommRing R] (f s : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff n (s ^ k)

theorem coeff_compPSGen {R : Type*} [CommRing R] (f s : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (compPSGen f s) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff n (s ^ k) :=
  PowerSeries.coeff_mk n _

private lemma coeff_mul_range {R : Type*} [CommRing R] (f g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ a ∈ Finset.range (n + 1), PowerSeries.coeff a f * PowerSeries.coeff (n - a) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n

private lemma coeff_lt_one_eq_zero {s : PowerSeries ℤ_[7]}
    (hs : PowerSeries.constantCoeff s = 0) :
    ∀ j < 1, PowerSeries.coeff j s = 0 := fun j hj => by
  have hj0 : j = 0 := by omega
  subst hj0
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  exact hs

theorem coeff_pow_zero_of_lt {R : Type*} [CommRing R] {s : PowerSeries R}
    (hs : PowerSeries.constantCoeff s = 0) {k n : ℕ} (hnk : n < k) :
    PowerSeries.coeff n (s ^ k) = 0 := by
  let s' : PowerSeries R := PowerSeries.mk fun j => PowerSeries.coeff (j + 1) s
  have hfac : s = PowerSeries.X * s' := by
    apply PowerSeries.ext; intro j
    cases j with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hs, map_mul, PowerSeries.constantCoeff_X, zero_mul]
    | succ r =>
      have h1 : PowerSeries.coeff (r + 1) (PowerSeries.X ^ 1 * s') = PowerSeries.coeff r s' := by
        rw [PowerSeries.coeff_X_pow_mul']
        simp
      rw [pow_one] at h1
      rw [h1, PowerSeries.coeff_mk]
  rw [hfac, mul_pow, PowerSeries.coeff_X_pow_mul']
  simp [not_le_of_gt hnk]

theorem coeff_compPSGen_eq_range {R : Type*} [CommRing R] (f : PowerSeries R) {s : PowerSeries R}
    (hs : PowerSeries.constantCoeff s = 0) {n M : ℕ} (hM : n < M) :
    PowerSeries.coeff n (compPSGen f s) =
      ∑ k ∈ Finset.range M, PowerSeries.coeff k f * PowerSeries.coeff n (s ^ k) := by
  rw [coeff_compPSGen]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hM)) fun k _ hk => ?_
  rw [Finset.mem_range] at hk
  rw [coeff_pow_zero_of_lt hs (by omega), mul_zero]

theorem compPSGen_zero {R : Type*} [CommRing R] (s : PowerSeries R) :
    compPSGen (0 : PowerSeries R) s = 0 := by
  apply PowerSeries.ext; intro n; simp [coeff_compPSGen]

theorem compPSGen_one {R : Type*} [CommRing R] (s : PowerSeries R) :
    compPSGen (1 : PowerSeries R) s = 1 := by
  apply PowerSeries.ext; intro n
  rw [coeff_compPSGen, Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_one]
  · intro k _ hk; simp [PowerSeries.coeff_one, hk]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot

theorem compPSGen_C {R : Type*} [CommRing R] (c : R) (s : PowerSeries R) :
    compPSGen (PowerSeries.C c) s = PowerSeries.C c := by
  apply PowerSeries.ext; intro n
  rw [coeff_compPSGen, Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_C, PowerSeries.coeff_one]
  · intro k _ hk; simp [PowerSeries.coeff_C, hk]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot

theorem compPSGen_X {R : Type*} [CommRing R] {s : PowerSeries R}
    (hs : PowerSeries.constantCoeff s = 0) :
    compPSGen (PowerSeries.X : PowerSeries R) s = s := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
    rw [coeff_compPSGen, Finset.sum_range_one, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_X, zero_mul, hs]
  | succ r =>
    rw [coeff_compPSGen, Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro k _ hk; simp [PowerSeries.coeff_X, hk]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

theorem compPSGen_add {R : Type*} [CommRing R] (f g s : PowerSeries R) :
    compPSGen (f + g) s = compPSGen f s + compPSGen g s := by
  apply PowerSeries.ext; intro n
  simp only [coeff_compPSGen, map_add, add_mul, Finset.sum_add_distrib]

theorem compPSGen_mul {R : Type*} [CommRing R] (f g : PowerSeries R) {s : PowerSeries R}
    (hs : PowerSeries.constantCoeff s = 0) :
    compPSGen (f * g) s = compPSGen f s * compPSGen g s := by
  apply PowerSeries.ext; intro n
  rw [coeff_mul_range, coeff_compPSGen]
  have hR : ∑ a ∈ Finset.range (n + 1),
      PowerSeries.coeff a (compPSGen f s) * PowerSeries.coeff (n - a) (compPSGen g s) =
      ∑ a ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff a (s ^ i)) *
        (∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j g * PowerSeries.coeff (n - a) (s ^ j)) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [coeff_compPSGen_eq_range f hs (by omega : a < n + 1),
        coeff_compPSGen_eq_range g hs (by omega : n - a < n + 1)]
  rw [hR]
  have hswap :
      ∑ a ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff a (s ^ i)) *
        (∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j g * PowerSeries.coeff (n - a) (s ^ j)) =
      ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g *
          PowerSeries.coeff n (s ^ (p.1 + p.2)) := by
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    trans ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        PowerSeries.coeff i f * PowerSeries.coeff j g * PowerSeries.coeff n (s ^ (i + j))
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add, coeff_mul_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    · rw [Finset.sum_product]
  rw [hswap]
  have hfilt :
      ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g * PowerSeries.coeff n (s ^ (p.1 + p.2)) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 < n + 1),
        PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g * PowerSeries.coeff n (s ^ (p.1 + p.2)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
    simp only [Finset.mem_filter, not_and, not_lt] at hnot
    rw [coeff_pow_zero_of_lt hs (by have := hnot hp; omega), mul_zero]
  rw [hfilt]
  have hbi : (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 < n + 1) =
      (Finset.range (n + 1)).biUnion
        (fun k => (Finset.range (k + 1)).image (fun i => (i, k - i))) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨_, _⟩, hij⟩
      refine ⟨i + j, hij, i, by omega, ?_⟩
      exact Prod.ext rfl (by omega)
    · rintro ⟨k, hk, a, ha, heq⟩
      have h1 : a = i := congrArg Prod.fst heq
      have h2 : k - a = j := congrArg Prod.snd heq
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [hbi, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_image (fun x _ y _ hxy => congrArg Prod.fst hxy), coeff_mul_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.add_sub_of_le hi']
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro p ha hb
    rw [Finset.mem_image] at ha hb
    rcases ha with ⟨i1, hi1, rfl⟩
    rcases hb with ⟨i2, hi2, heq⟩
    have h1 : i2 = i1 := congrArg Prod.fst heq
    have h2 : b - i2 = a - i1 := congrArg Prod.snd heq
    have := Finset.mem_range.mp hi1
    have := Finset.mem_range.mp hi2
    omega

/-- Ring homomorphism `f ↦ f(s(T))` on `PowerSeries R` when `constantCoeff s = 0`. -/
noncomputable def compPSHomGen {R : Type*} [CommRing R] (s : PowerSeries R)
    (hs : PowerSeries.constantCoeff s = 0) : PowerSeries R →+* PowerSeries R where
  toFun f := compPSGen f s
  map_one' := compPSGen_one s
  map_mul' f g := compPSGen_mul f g hs
  map_zero' := compPSGen_zero s
  map_add' f g := compPSGen_add f g s

theorem map_compPSGen {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f s : PowerSeries R) :
    PowerSeries.map φ (compPSGen f s) = compPSGen (PowerSeries.map φ f) (PowerSeries.map φ s) := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_map, coeff_compPSGen, coeff_compPSGen, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, PowerSeries.coeff_map, ← map_pow, PowerSeries.coeff_map]

/-- Formal chain rule `derivPS (f(s)) = (derivPS f)(s) * derivPS s` over any commutative ring `R`. -/
theorem derivPS_compPSGen {R : Type*} [CommRing R] (f : PowerSeries R) {s : PowerSeries R}
    (hs : PowerSeries.constantCoeff s = 0) :
    derivPS (compPSGen f s) = compPSGen (derivPS f) s * derivPS s := by
  apply PowerSeries.ext; intro n
  rw [coeff_derivPS, coeff_compPSGen, Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.range (n + 2),
      ((n + 1 : ℕ) : R) * (PowerSeries.coeff k f * PowerSeries.coeff (n + 1) (s ^ k)) =
      ∑ k ∈ Finset.range (n + 2), PowerSeries.coeff k f * PowerSeries.coeff n (derivPS (s ^ k)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_derivPS]; ring
  rw [h1, Finset.sum_range_succ']
  simp only [pow_zero, derivPS_one, map_zero, mul_zero, add_zero]
  have h2 : ∀ j : ℕ, PowerSeries.coeff (j + 1) f * PowerSeries.coeff n (derivPS (s ^ (j + 1))) =
      PowerSeries.coeff j (derivPS f) * PowerSeries.coeff n (s ^ j * derivPS s) := fun j => by
    rw [derivPS_pow, Nat.succ_sub_one, show ((j + 1 : ℕ) : PowerSeries R) * s ^ j * derivPS s =
      PowerSeries.C ((j + 1 : ℕ) : R) * (s ^ j * derivPS s) by
      rw [map_natCast]; ring, PowerSeries.coeff_C_mul, coeff_derivPS]
    ring
  simp_rw [h2, coeff_mul_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [coeff_compPSGen_eq_range (derivPS f) hs (by omega : a < n + 1), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Formal power-series composition `f(s(T))` in `PowerSeries ℤ_[7]` (`constantCoeff s = 0`). -/
noncomputable def compPS (f s : PowerSeries ℤ_[7]) (_hs : PowerSeries.constantCoeff s = 0) :
    PowerSeries ℤ_[7] :=
  compPSGen f s

/-- Ring homomorphism `f ↦ compPS f s hs` on `PowerSeries ℤ_[7]`. -/
noncomputable def compPSHom (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    PowerSeries ℤ_[7] →+* PowerSeries ℤ_[7] :=
  compPSHomGen s hs

theorem compPS_eq_compPSHom (f s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    compPS f s hs = compPSHom s hs f := rfl

theorem compPS_zero (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    compPS 0 s hs = 0 := compPSGen_zero s

theorem compPS_one (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    compPS 1 s hs = 1 := compPSGen_one s

theorem compPS_add (f g s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    compPS (f + g) s hs = compPS f s hs + compPS g s hs := compPSGen_add f g s

theorem compPS_sub (f g s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    compPS (f - g) s hs = compPS f s hs - compPS g s hs := map_sub (compPSHom s hs) f g

theorem compPS_mul (f g s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    compPS (f * g) s hs = compPS f s hs * compPS g s hs := compPSGen_mul f g hs

theorem compPS_pow (f s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) (k : ℕ) :
    compPS (f ^ k) s hs = (compPS f s hs) ^ k := map_pow (compPSHom s hs) f k

theorem compPS_C (c : ℤ_[7]) (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    compPS (PowerSeries.C c) s hs = PowerSeries.C c := compPSGen_C c s

theorem compPS_X (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    compPS PowerSeries.X s hs = s := compPSGen_X hs

theorem derivPS_compPS (f s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    derivPS (compPS f s hs) = compPS (derivPS f) s hs * derivPS s :=
  derivPS_compPSGen f hs

theorem evalPS_eq_mul_divXPow1 (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0)
    {t : ℤ_[7]} (ht : (7 : ℤ_[7]) ∣ t) :
    evalPS t ht s = t * evalPS t ht (divXPowPS 1 s (coeff_lt_one_eq_zero hs)) := by
  simpa [pow_one] using evalPS_divXPowPS 1 s (coeff_lt_one_eq_zero hs) ht

theorem seven_dvd_evalPS_of_constantCoeff_zero (s : PowerSeries ℤ_[7])
    (hs : PowerSeries.constantCoeff s = 0) {t : ℤ_[7]} (ht : (7 : ℤ_[7]) ∣ t) :
    (7 : ℤ_[7]) ∣ evalPS t ht s := by
  rw [evalPS_eq_mul_divXPow1 s hs ht]
  exact dvd_mul_of_dvd_left ht _

/-- Convergent evaluation commutes with `compPS`: `(f ∘ s)(t) = f(s(t))`. -/
theorem evalPS_compPS (f s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0)
    {t : ℤ_[7]} (ht : (7 : ℤ_[7]) ∣ t) :
    evalPS t ht (compPS f s hs) =
      evalPS (evalPS t ht s) (seven_dvd_evalPS_of_constantCoeff_zero s hs ht) f := by
  rw [← PadicInt.ext_of_toZModPow]
  intro N
  change PadicInt.toZModPow N (evalPSFun t (compPS f s hs)) =
    PadicInt.toZModPow N (evalPSFun (evalPS t ht s) f)
  rw [toZModPow_evalPSFun N (compPS f s hs) ht,
      toZModPow_evalPSFun N f (seven_dvd_evalPS_of_constantCoeff_zero s hs ht)]
  have h1 : ∑ n ∈ Finset.range N,
      PadicInt.toZModPow N (PowerSeries.coeff n (compPS f s hs)) * (PadicInt.toZModPow N t) ^ n =
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
        PadicInt.toZModPow N (PowerSeries.coeff k f) *
          (PadicInt.toZModPow N (PowerSeries.coeff n (s ^ k)) * (PadicInt.toZModPow N t) ^ n) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [compPS, coeff_compPSGen_eq_range f hs (Finset.mem_range.mp hn), map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, ← toZModPow_evalPSFun N (s ^ k) ht]
  change PadicInt.toZModPow N (PowerSeries.coeff k f) * PadicInt.toZModPow N (evalPS t ht (s ^ k)) = _
  rw [map_pow, map_pow]

theorem evalPS_seven_mul_compPS (f s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0)
    (m : ℤ_[7]) :
    let sTilde := divXPowPS 1 s (coeff_lt_one_eq_zero hs)
    evalPS (7 * m) (dvd_mul_right 7 m) (compPS f s hs) =
      evalPS (7 * (m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde)) (dvd_mul_right 7 _) f := by
  intro sTilde
  rw [evalPS_compPS f s hs (dvd_mul_right 7 m)]
  have heq : evalPS (7 * m) (dvd_mul_right 7 m) s =
      7 * (m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) := by
    rw [evalPS_eq_mul_divXPow1 s hs (dvd_mul_right 7 m), mul_assoc]
  change evalPSFun (evalPS (7 * m) (dvd_mul_right 7 m) s) f = evalPSFun _ f
  rw [heq]

/-- Truncated composition `a(s(T))` in `ModSer5` (valid when `s.c0 = 0`). -/
def ModSer5.comp (a s : ModSer5) : ModSer5 :=
  ModSer5.ofConst a.c0 + ModSer5.ofConst a.c1 * s + ModSer5.ofConst a.c2 * s ^ 2 +
  ModSer5.ofConst a.c3 * s ^ 3 + ModSer5.ofConst a.c4 * s ^ 4

theorem toModSer5_compPS (f s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    toModSer5 (compPS f s hs) = ModSer5.comp (toModSer5 f) (toModSer5 s) := by
  have h5 : ∀ n : ℕ, n < 5 →
      PadicInt.toZModPow 5 (PowerSeries.coeff n (compPS f s hs)) =
        ∑ k ∈ Finset.range 5,
          PadicInt.toZModPow 5 (PowerSeries.coeff k f) *
            PadicInt.toZModPow 5 (PowerSeries.coeff n (s ^ k)) := fun n hn => by
    rw [compPS, coeff_compPSGen_eq_range f hs hn, map_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [map_mul]
  have hp : ∀ k : ℕ, toModSer5 (s ^ k) = (toModSer5 s) ^ k := fun k => map_pow toModSer5 s k
  apply ModSer5.ext
  · change PadicInt.toZModPow 5 (PowerSeries.coeff 0 (compPS f s hs)) = _
    rw [h5 0 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      ModSer5.comp, ModSer5.sum_c0, ModSer5.mul_c0, ModSer5.ofConst_c0]
    have hc2 : PadicInt.toZModPow 5 (PowerSeries.coeff 0 (s ^ 2)) = ((toModSer5 s) ^ 2).c0 :=
      congrArg ModSer5.c0 (hp 2)
    have hc3 : PadicInt.toZModPow 5 (PowerSeries.coeff 0 (s ^ 3)) = ((toModSer5 s) ^ 3).c0 :=
      congrArg ModSer5.c0 (hp 3)
    have hc4 : PadicInt.toZModPow 5 (PowerSeries.coeff 0 (s ^ 4)) = ((toModSer5 s) ^ 4).c0 :=
      congrArg ModSer5.c0 (hp 4)
    rw [hc2, hc3, hc4]; simp [toModSer5, PowerSeries.coeff_one]
  · change PadicInt.toZModPow 5 (PowerSeries.coeff 1 (compPS f s hs)) = _
    rw [h5 1 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      ModSer5.comp, ModSer5.sum_c1, ModSer5.mul_c1, ModSer5.ofConst_c0, ModSer5.ofConst_c1,
      zero_mul, add_zero, zero_add]
    have hc2 : PadicInt.toZModPow 5 (PowerSeries.coeff 1 (s ^ 2)) = ((toModSer5 s) ^ 2).c1 :=
      congrArg ModSer5.c1 (hp 2)
    have hc3 : PadicInt.toZModPow 5 (PowerSeries.coeff 1 (s ^ 3)) = ((toModSer5 s) ^ 3).c1 :=
      congrArg ModSer5.c1 (hp 3)
    have hc4 : PadicInt.toZModPow 5 (PowerSeries.coeff 1 (s ^ 4)) = ((toModSer5 s) ^ 4).c1 :=
      congrArg ModSer5.c1 (hp 4)
    rw [hc2, hc3, hc4]; simp [toModSer5, PowerSeries.coeff_one]
  · change PadicInt.toZModPow 5 (PowerSeries.coeff 2 (compPS f s hs)) = _
    rw [h5 2 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      ModSer5.comp, ModSer5.sum_c2, ModSer5.mul_c2, ModSer5.ofConst_c0, ModSer5.ofConst_c1,
      ModSer5.ofConst_c2, zero_mul, add_zero, zero_add]
    have hc2 : PadicInt.toZModPow 5 (PowerSeries.coeff 2 (s ^ 2)) = ((toModSer5 s) ^ 2).c2 :=
      congrArg ModSer5.c2 (hp 2)
    have hc3 : PadicInt.toZModPow 5 (PowerSeries.coeff 2 (s ^ 3)) = ((toModSer5 s) ^ 3).c2 :=
      congrArg ModSer5.c2 (hp 3)
    have hc4 : PadicInt.toZModPow 5 (PowerSeries.coeff 2 (s ^ 4)) = ((toModSer5 s) ^ 4).c2 :=
      congrArg ModSer5.c2 (hp 4)
    rw [hc2, hc3, hc4]; simp [toModSer5, PowerSeries.coeff_one]
  · change PadicInt.toZModPow 5 (PowerSeries.coeff 3 (compPS f s hs)) = _
    rw [h5 3 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      ModSer5.comp, ModSer5.sum_c3, ModSer5.mul_c3, ModSer5.ofConst_c0, ModSer5.ofConst_c1,
      ModSer5.ofConst_c2, ModSer5.ofConst_c3, zero_mul, add_zero, zero_add]
    have hc2 : PadicInt.toZModPow 5 (PowerSeries.coeff 3 (s ^ 2)) = ((toModSer5 s) ^ 2).c3 :=
      congrArg ModSer5.c3 (hp 2)
    have hc3 : PadicInt.toZModPow 5 (PowerSeries.coeff 3 (s ^ 3)) = ((toModSer5 s) ^ 3).c3 :=
      congrArg ModSer5.c3 (hp 3)
    have hc4 : PadicInt.toZModPow 5 (PowerSeries.coeff 3 (s ^ 4)) = ((toModSer5 s) ^ 4).c3 :=
      congrArg ModSer5.c3 (hp 4)
    rw [hc2, hc3, hc4]; simp [toModSer5, PowerSeries.coeff_one]
  · change PadicInt.toZModPow 5 (PowerSeries.coeff 4 (compPS f s hs)) = _
    rw [h5 4 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      ModSer5.comp, ModSer5.sum_c4, ModSer5.mul_c4, ModSer5.ofConst_c0, ModSer5.ofConst_c1,
      ModSer5.ofConst_c2, ModSer5.ofConst_c3, ModSer5.ofConst_c4, zero_mul, add_zero, zero_add]
    have hc2 : PadicInt.toZModPow 5 (PowerSeries.coeff 4 (s ^ 2)) = ((toModSer5 s) ^ 2).c4 :=
      congrArg ModSer5.c4 (hp 2)
    have hc3 : PadicInt.toZModPow 5 (PowerSeries.coeff 4 (s ^ 3)) = ((toModSer5 s) ^ 3).c4 :=
      congrArg ModSer5.c4 (hp 3)
    have hc4 : PadicInt.toZModPow 5 (PowerSeries.coeff 4 (s ^ 4)) = ((toModSer5 s) ^ 4).c4 :=
      congrArg ModSer5.c4 (hp 4)
    rw [hc2, hc3, hc4]; simp [toModSer5, PowerSeries.coeff_one]

/-! ### 7-Adic Fundamental Theorem of Calculus and Integral Chain Rule `intPS_compPS_eq` -/

/-- Exact 7-adic Fundamental Theorem of Calculus: `∫_0^{7m} F'(T) dT = F(7m) - F(0)`. -/
theorem intPS_derivPS (F : PowerSeries ℤ_[7]) (m : ℤ_[7]) :
    intPS (derivPS F) m =
      evalPS (7 * m) (dvd_mul_right 7 m) F - PowerSeries.constantCoeff F := by
  have hterm : ∀ k : ℕ,
      intPSCoeff (derivPS F) (k + 1) * m ^ (k + 1) =
        PowerSeries.coeff (k + 1) F * (7 * m) ^ (k + 1) := fun k => by
    apply PadicInt.coe_inj.mp
    have hk0 : ((k + 1 : ℕ) : ℚ_[7]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have h7c : ((7 : ℤ_[7]) : ℚ_[7]) = (7 : ℚ_[7]) := padicInt_coe_ofNat 7
    simp only [intPSCoeff, coeff_derivPS, PadicInt.coe_mul, PadicInt.coe_pow,
      coe_scaleDiv7Pow, PadicInt.coe_natCast, h7c, mul_pow]
    field_simp [hk0]
  have hL : intPS (derivPS F) m =
      ∑' k : ℕ, PowerSeries.coeff (k + 1) F * (7 * m) ^ (k + 1) := by
    rw [intPS, (summable_intPS_term (derivPS F) m).tsum_eq_zero_add, intPSCoeff_zero,
      zero_mul, zero_add]
    exact tsum_congr hterm
  have hR : evalPS (7 * m) (dvd_mul_right 7 m) F =
      PowerSeries.constantCoeff F + ∑' k : ℕ, PowerSeries.coeff (k + 1) F * (7 * m) ^ (k + 1) := by
    change evalPSFun (7 * m) F = _
    rw [evalPSFun, (summable_powerSeries_term F (dvd_mul_right 7 m)).tsum_eq_zero_add,
      pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff]
  rw [hL, hR]; ring

private theorem multiplicity_seven_add_le_of_two_mul {k N : ℕ} (hk : 1 ≤ k) (hkN : 2 * N ≤ k) :
    multiplicity 7 k + N ≤ k := by
  have hle : 7 ^ multiplicity 7 k ≤ k := seven_pow_le_of_dvd hk (pow_multiplicity_dvd 7 k)
  have hgt : 1 + 6 * multiplicity 7 k ≤ 7 ^ multiplicity 7 k := seven_pow_gt_mul_six _
  omega

private theorem seven_pow_dvd_scaleDiv7Pow_of_two_mul {k N : ℕ} (hk : 1 ≤ k) (hkN : 2 * N ≤ k)
    (a : ℤ_[7]) : (7 : ℤ_[7]) ^ N ∣ scaleDiv7Pow k hk a := by
  rw [← norm_le_seven_neg_pow_iff_dvd]
  refine le_trans (norm_scaleDiv7Pow_le k hk a) ?_
  have hle := multiplicity_seven_add_le_of_two_mul hk hkN
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 7) (by omega)

private theorem seven_pow_dvd_intPS_of_coeff_zero (N : ℕ) {f : PowerSeries ℤ_[7]}
    (hf : ∀ j < 2 * N, PowerSeries.coeff j f = 0) (m : ℤ_[7]) :
    (7 : ℤ_[7]) ^ N ∣ intPS f m := by
  rw [← norm_le_seven_neg_pow_iff_dvd, intPS]
  refine norm_tsum_le_of_forall_norm_le (by positivity) (summable_intPS_term f m) fun n => ?_
  cases n with
  | zero => simp [intPSCoeff]
  | succ k =>
    by_cases hk : k < 2 * N
    · simp [intPSCoeff, hf k hk, scaleDiv7Pow_zero]
    · rw [norm_le_seven_neg_pow_iff_dvd]
      exact dvd_mul_of_dvd_left
        (seven_pow_dvd_scaleDiv7Pow_of_two_mul (Nat.succ_pos k) (by omega) _) _

private theorem intPS_finset_sum {ι : Type*} (S : Finset ι) (f : ι → PowerSeries ℤ_[7])
    (m : ℤ_[7]) :
    intPS (∑ i ∈ S, f i) m = ∑ i ∈ S, intPS (f i) m := by
  induction S using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 : intPS 0 m = 0 := by
      have h := intPS_add 0 0 m; rw [add_zero] at h; linear_combination -h
    exact h0
  | cons a S ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, intPS_add, ih]

private theorem intPS_X_pow (k : ℕ) (m : ℤ_[7]) :
    intPS (PowerSeries.X ^ k) m = scaleDiv7Pow (k + 1) (Nat.succ_pos k) 1 * m ^ (k + 1) := by
  rw [intPS, tsum_eq_single (k + 1)]
  · simp [intPSCoeff, PowerSeries.coeff_X_pow]
  · intro n hn
    cases n with
    | zero => simp [intPSCoeff]
    | succ r =>
      have hrk : r ≠ k := fun h => hn (by rw [h])
      simp [intPSCoeff, PowerSeries.coeff_X_pow, hrk, scaleDiv7Pow_zero]

private theorem intPS_X_pow_compPS (k : ℕ) (s : PowerSeries ℤ_[7])
    (hs : PowerSeries.constantCoeff s = 0) (m : ℤ_[7]) :
    let sTilde := divXPowPS 1 s (coeff_lt_one_eq_zero hs)
    intPS (PowerSeries.X ^ k) (m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) =
      intPS (s ^ k * derivPS s) m := by
  intro sTilde
  have hk0 : ((k + 1 : ℕ) : ℤ_[7]) ≠ 0 := fun h0 => by
    have hq := congrArg (fun z : ℤ_[7] => (z : ℚ_[7])) h0
    rw [PadicInt.coe_natCast, PadicInt.coe_zero] at hq
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k) hq
  apply mul_left_cancel₀ hk0
  have hL : ((k + 1 : ℕ) : ℤ_[7]) *
      intPS (PowerSeries.X ^ k) (m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) =
      (7 * (m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde)) ^ (k + 1) := by
    rw [intPS_X_pow, ← mul_assoc, natCast_mul_scaleDiv7Pow, one_mul, mul_pow, mul_pow, mul_pow]
  have hR : ((k + 1 : ℕ) : ℤ_[7]) * intPS (s ^ k * derivPS s) m =
      (evalPS (7 * m) (dvd_mul_right 7 m) s) ^ (k + 1) := by
    rw [← intPS_C_mul]
    have hd : PowerSeries.C ((k + 1 : ℕ) : ℤ_[7]) * (s ^ k * derivPS s) = derivPS (s ^ (k + 1)) := by
      rw [derivPS_pow, Nat.succ_sub_one, map_natCast]; ring
    rw [hd, intPS_derivPS, map_pow, map_pow, hs, zero_pow (Nat.succ_ne_zero k), sub_zero]
  have hs_ev : evalPS (7 * m) (dvd_mul_right 7 m) s =
      7 * (m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) := by
    rw [evalPS_eq_mul_divXPow1 s hs (dvd_mul_right 7 m), mul_assoc]
  rw [hL, hR, hs_ev]

/-- **7-Adic Integral Chain Rule**:
`∫_0^{s(7m)} ω(U) dU = ∫_0^{7m} ω(s(T)) s'(T) dT` for every `ω, s ∈ ℤ_[7][[T]]` (`s(0) = 0`). -/
theorem intPS_compPS_eq (ω s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0)
    (m : ℤ_[7]) :
    let sTilde := divXPowPS 1 s (coeff_lt_one_eq_zero hs)
    intPS ω (m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) =
      intPS (compPS ω s hs * derivPS s) m := by
  intro sTilde
  set ms := m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde
  rw [← PadicInt.ext_of_toZModPow]
  intro N
  let ωT : PowerSeries ℤ_[7] :=
    ∑ k ∈ Finset.range (2 * N), PowerSeries.C (PowerSeries.coeff k ω) * PowerSeries.X ^ k
  let ωR : PowerSeries ℤ_[7] := ω - ωT
  have hω_split : ω = ωT + ωR := by simp [ωR]
  have hωR_zero : ∀ j < 2 * N, PowerSeries.coeff j ωR = 0 := by
    intro j hj
    simp only [ωR, map_sub, ωT, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
  have htailL : PadicInt.toZModPow N (intPS ωR ms) = 0 :=
    (toZModPow_eq_zero_iff_dvd_seven_pow N _).mpr (seven_pow_dvd_intPS_of_coeff_zero N hωR_zero ms)
  have htailR_zero : ∀ j < 2 * N, PowerSeries.coeff j (compPS ωR s hs * derivPS s) = 0 := by
    intro j hj
    rw [coeff_mul_range]
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha' : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hcomp0 : PowerSeries.coeff a (compPS ωR s hs) = 0 := by
      rw [compPS, coeff_compPSGen]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkj : k < 2 * N := by have := Finset.mem_range.mp hk; omega
      rw [hωR_zero k hkj, zero_mul]
    rw [hcomp0, zero_mul]
  have htailR : PadicInt.toZModPow N (intPS (compPS ωR s hs * derivPS s) m) = 0 :=
    (toZModPow_eq_zero_iff_dvd_seven_pow N _).mpr (seven_pow_dvd_intPS_of_coeff_zero N htailR_zero m)
  have htrunc_eq : intPS ωT ms = intPS (compPS ωT s hs * derivPS s) m := by
    have hcompT : compPS ωT s hs * derivPS s =
        ∑ k ∈ Finset.range (2 * N), PowerSeries.C (PowerSeries.coeff k ω) * (s ^ k * derivPS s) := by
      rw [compPS_eq_compPSHom, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← compPS_eq_compPSHom, compPS_mul, compPS_C, compPS_pow, compPS_X]; ring
    rw [hcompT, intPS_finset_sum, intPS_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intPS_C_mul, intPS_C_mul, intPS_X_pow_compPS k s hs m]
  conv_lhs => rw [hω_split, intPS_add, map_add, htailL, add_zero]
  conv_rhs => rw [hω_split, compPS_add, add_mul, intPS_add, map_add, htailR, add_zero]
  rw [htrunc_eq]

/-! ### Composed Bidifferential Convergent Series (`compBidiffCoeff`, `pairThirdKindAll_compPS_series`) -/

/-- Exact mod-`7^3` double integral evaluator for `ModBiv4`. -/
def ModBiv4.evalDoubleInt3 (B : ModBiv4) (m₁ m₀ n₁ n₀ : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  49 * ZMod.castHom (show 7 ^ 3 ∣ 7 ^ 5 by decide) (ZMod (7 ^ 3)) B.r0.c0 * (m₁ - m₀) * (n₁ - n₀)

theorem toZModPow3_doubleIntBidiff (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (m₁ m₀ n₁ n₀ : ℤ_[7]) :
    PadicInt.toZModPow 3 (doubleIntBidiff Q₁ Q₂ hne m₁ m₀ n₁ n₀) =
      ModBiv4.evalDoubleInt3 (toModBiv4 (bidiffBivPS Q₁ Q₂ hne))
        (PadicInt.toZModPow 3 m₁) (PadicInt.toZModPow 3 m₀)
        (PadicInt.toZModPow 3 n₁) (PadicInt.toZModPow 3 n₀) := by
  have hcast : ∀ x : ℤ_[7],
      ZMod.castHom (show 7 ^ 3 ∣ 7 ^ 5 by decide) (ZMod (7 ^ 3)) (PadicInt.toZModPow 5 x) =
        PadicInt.toZModPow 3 x := fun x =>
    congrArg (fun φ : ℤ_[7] →+* ZMod (7 ^ 3) => φ x)
      (PadicInt.zmod_cast_comp_toZModPow (p := 7) 3 5 (by omega))
  rw [← hcast, toZModPow5_doubleIntBidiff]
  unfold ModBiv4.evalDoubleInt5 ModSer4.evalInt5 ModBiv4.evalDoubleInt3
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hcast]
  have h7_8428 : (7 : ZMod (7 ^ 3)) * 8428 = 0 := by decide
  have h8428_7 : (8428 : ZMod (7 ^ 3)) * 7 = 0 := by decide
  have h8428_8428 : (8428 : ZMod (7 ^ 3)) * 8428 = 0 := by decide
  have h11319 : (11319 : ZMod (7 ^ 3)) = 0 := by decide
  have h4802 : (4802 : ZMod (7 ^ 3)) = 0 := by decide
  rw [h11319, h4802]
  simp only [zero_mul, add_zero]
  set c00 := ZMod.castHom (show 7 ^ 3 ∣ 7 ^ 5 by decide) (ZMod (7 ^ 3)) (toModBiv4 (bidiffBivPS Q₁ Q₂ hne)).r0.c0
  set c10 := ZMod.castHom (show 7 ^ 3 ∣ 7 ^ 5 by decide) (ZMod (7 ^ 3)) (toModBiv4 (bidiffBivPS Q₁ Q₂ hne)).r0.c1
  set c01 := ZMod.castHom (show 7 ^ 3 ∣ 7 ^ 5 by decide) (ZMod (7 ^ 3)) (toModBiv4 (bidiffBivPS Q₁ Q₂ hne)).r1.c0
  set c11 := ZMod.castHom (show 7 ^ 3 ∣ 7 ^ 5 by decide) (ZMod (7 ^ 3)) (toModBiv4 (bidiffBivPS Q₁ Q₂ hne)).r1.c1
  set mm1 := PadicInt.toZModPow 3 m₁; set mm0 := PadicInt.toZModPow 3 m₀
  set nn1 := PadicInt.toZModPow 3 n₁; set nn0 := PadicInt.toZModPow 3 n₀
  linear_combination
    (c10 * (mm1 ^ 2 - mm0 ^ 2) * (nn1 - nn0)) * h7_8428 +
    (c01 * (mm1 - mm0) * (nn1 ^ 2 - nn0 ^ 2)) * h8428_7 +
    (c11 * (mm1 ^ 2 - mm0 ^ 2) * (nn1 ^ 2 - nn0 ^ 2)) * h8428_8428

/-- Explicit Taylor coefficients of `m ↦ pairThirdKindAll Q₁ (m * sTilde(7m)) 0 Q₂ hne m 0`. -/
noncomputable def compBidiffCoeff (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁)
    (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) (n : ℕ) : ℤ_[7] :=
  if n < 2 then 0
  else
    ∑ j ∈ Finset.range (n - 1),
      scaleDiv7Pow (j + 1) (Nat.succ_pos j)
        (intPSCoeff (compPS (PowerSeries.coeff j (bidiffBivPS Q₁ Q₂ hne)) s hs * derivPS s) (n - 1 - j))

theorem compBidiffCoeff_zero (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁)
    (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    compBidiffCoeff Q₁ Q₂ hne s hs 0 = 0 := by
  simp [compBidiffCoeff]

theorem compBidiffCoeff_one (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁)
    (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    compBidiffCoeff Q₁ Q₂ hne s hs 1 = 0 := by
  simp [compBidiffCoeff]

theorem seven_sq_dvd_compBidiffCoeff (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁)
    (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) {n : ℕ} (hn : 2 ≤ n) :
    (7 : ℤ_[7]) ^ 2 ∣ compBidiffCoeff Q₁ Q₂ hne s hs n := by
  unfold compBidiffCoeff
  simp only [not_lt_of_ge hn, ↓reduceIte]
  refine Finset.dvd_sum fun j _ => ?_
  rcases seven_dvd_intPSCoeff (compPS (PowerSeries.coeff j (bidiffBivPS Q₁ Q₂ hne)) s hs * derivPS s)
    (n - 1 - j) with ⟨x, hx⟩
  rw [hx, scaleDiv7Pow_mul_left, sq]
  exact mul_dvd_mul_left 7 (by
    simpa [pow_one] using seven_pow_dvd_scaleDiv7Pow (k := j + 1) (N := 1)
      (Nat.succ_pos j) (by norm_num) (Nat.succ_pos j) x)

theorem seven_cube_dvd_compBidiffCoeff (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁)
    (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) {n : ℕ} (hn : 3 ≤ n) :
    (7 : ℤ_[7]) ^ 3 ∣ compBidiffCoeff Q₁ Q₂ hne s hs n := by
  unfold compBidiffCoeff
  simp only [show ¬ n < 2 by omega, ↓reduceIte]
  refine Finset.dvd_sum fun j hj => ?_
  have hjlt : j < n - 1 := Finset.mem_range.mp hj
  by_cases hj0 : j = 0
  · subst hj0
    have hq2 : 2 ≤ n - 1 - 0 := by omega
    rcases seven_sq_dvd_intPSCoeff_ge_two
      (compPS (PowerSeries.coeff 0 (bidiffBivPS Q₁ Q₂ hne)) s hs * derivPS s) hq2 with ⟨x, hx⟩
    rw [hx, scaleDiv7Pow_mul_left, show (7 : ℤ_[7]) ^ 3 = (7 : ℤ_[7]) ^ 2 * 7 by ring]
    exact mul_dvd_mul_left ((7 : ℤ_[7]) ^ 2) (by
      simpa [pow_one] using seven_pow_dvd_scaleDiv7Pow (k := 1) (N := 1) le_rfl (by norm_num) le_rfl x)
  · have hj2 : 2 ≤ j + 1 := by omega
    rcases seven_dvd_intPSCoeff
      (compPS (PowerSeries.coeff j (bidiffBivPS Q₁ Q₂ hne)) s hs * derivPS s) (n - 1 - j) with ⟨x, hx⟩
    rw [hx, scaleDiv7Pow_mul_left, show (7 : ℤ_[7]) ^ 3 = 7 * (7 : ℤ_[7]) ^ 2 by ring]
    exact mul_dvd_mul_left 7
      (seven_pow_dvd_scaleDiv7Pow (k := j + 1) (N := 2) (Nat.succ_pos j) (by norm_num) hj2 x)

private theorem norm_compBidiffCoeff_le (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁)
    (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) (n : ℕ) :
    ‖compBidiffCoeff Q₁ Q₂ hne s hs n‖ ≤ ((n : ℝ) ^ 2) * ((7 : ℝ)⁻¹) ^ n := by
  unfold compBidiffCoeff
  split_ifs with hlt
  · simp
  · refine norm_finset_sum_le_of_forall_norm_le (by positivity) _ fun j hj => ?_
    have hjlt : j < n - 1 := Finset.mem_range.mp hj
    have hq_pos : 1 ≤ n - 1 - j := by omega
    have h1 : ‖scaleDiv7Pow (j + 1) (Nat.succ_pos j)
        (intPSCoeff (compPS (PowerSeries.coeff j (bidiffBivPS Q₁ Q₂ hne)) s hs * derivPS s) (n - 1 - j))‖ ≤
        ‖intPSCoeff (compPS (PowerSeries.coeff j (bidiffBivPS Q₁ Q₂ hne)) s hs * derivPS s) (n - 1 - j)‖ *
          (((j + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (j + 1)) := by
      rw [norm_scaleDiv7Pow]
      have hsc := norm_scaleDiv7Pow_le_linear_geom (j + 1) (Nat.succ_pos j) 1
      rw [norm_scaleDiv7Pow, norm_one, one_mul] at hsc
      exact mul_le_mul_of_nonneg_left hsc (norm_nonneg _)
    have h2 : ‖intPSCoeff (compPS (PowerSeries.coeff j (bidiffBivPS Q₁ Q₂ hne)) s hs * derivPS s) (n - 1 - j)‖ ≤
        ((n - 1 - j : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (n - 1 - j) := by
      cases hq : n - 1 - j with
      | zero => omega
      | succ r =>
        simpa [intPSCoeff] using norm_scaleDiv7Pow_le_linear_geom (r + 1) (Nat.succ_pos r) _
    have hsum_exp : (j + 1) + (n - 1 - j) = n := by omega
    have hle_j : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show j + 1 ≤ n by omega)
    have hle_q : ((n - 1 - j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show n - 1 - j ≤ n by omega)
    calc ‖scaleDiv7Pow (j + 1) (Nat.succ_pos j) _‖
        ≤ (((n - 1 - j : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (n - 1 - j)) *
            (((j + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (j + 1)) :=
          h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      _ = (((j + 1 : ℕ) : ℝ) * ((n - 1 - j : ℕ) : ℝ)) *
            (((7 : ℝ)⁻¹) ^ (j + 1) * ((7 : ℝ)⁻¹) ^ (n - 1 - j)) := by ring
      _ = (((j + 1 : ℕ) : ℝ) * ((n - 1 - j : ℕ) : ℝ)) * ((7 : ℝ)⁻¹) ^ n := by
          rw [← pow_add, hsum_exp]
      _ ≤ ((n : ℝ) * (n : ℝ)) * ((7 : ℝ)⁻¹) ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul hle_j hle_q (by positivity) (by positivity)) (by positivity)
      _ = ((n : ℝ) ^ 2) * ((7 : ℝ)⁻¹) ^ n := by rw [sq]

private theorem summable_sq_mul_geom_seven_inv :
    Summable (fun n : ℕ => ((n : ℝ) ^ 2) * ((7 : ℝ)⁻¹) ^ n) := by
  have hmaj : Summable (fun n : ℕ => ((4 : ℝ) / 7) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hmaj
  have h2n : (n : ℝ) ≤ 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ k ih =>
      have hk1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      push_cast; rw [pow_succ]; linarith
  have hsq : (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ n := by
    calc (n : ℝ) ^ 2 ≤ (2 ^ n) ^ 2 := by nlinarith
      _ = ((2 : ℝ) ^ 2) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (4 : ℝ) ^ n := by norm_num
  calc ((n : ℝ) ^ 2) * ((7 : ℝ)⁻¹) ^ n
      ≤ (4 : ℝ) ^ n * ((7 : ℝ)⁻¹) ^ n := mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = ((4 : ℝ) / 7) ^ n := by rw [← mul_pow]; ring_nf

theorem summable_compBidiff_term (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁)
    (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) (m : ℤ_[7]) :
    Summable (fun n : ℕ => compBidiffCoeff Q₁ Q₂ hne s hs n * m ^ n) := by
  refine Summable.of_norm_bounded summable_sq_mul_geom_seven_inv fun n => ?_
  rw [norm_mul, norm_pow]
  calc ‖compBidiffCoeff Q₁ Q₂ hne s hs n‖ * ‖m‖ ^ n
      ≤ (((n : ℝ) ^ 2) * ((7 : ℝ)⁻¹) ^ n) * 1 :=
        mul_le_mul (norm_compBidiffCoeff_le Q₁ Q₂ hne s hs n)
          (pow_le_one₀ (norm_nonneg m) (PadicInt.norm_le_one m)) (by positivity) (by positivity)
    _ = ((n : ℝ) ^ 2) * ((7 : ℝ)⁻¹) ^ n := mul_one _

/-- **Composed Bidifferential Convergent Series**:
`pairThirdKindAll Q₁ (m * sTilde(7m)) 0 Q₂ hne m 0 = ∑' n, compBidiffCoeff Q₁ Q₂ hne s hs n * m ^ n`
with `c 0 = c 1 = 0`, `7^2 ∣ c n` (`n ≥ 2`), `7^3 ∣ c n` (`n ≥ 3`), and exact mod-`7^3` formula. -/
theorem pairThirdKindAll_compPS_series (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁)
    (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    let sTilde := divXPowPS 1 s (coeff_lt_one_eq_zero hs)
    let c := compBidiffCoeff Q₁ Q₂ hne s hs
    (∀ m : ℤ_[7], Summable (fun n : ℕ => c n * m ^ n)) ∧
    c 0 = 0 ∧ c 1 = 0 ∧
    (∀ n : ℕ, 2 ≤ n → (7 : ℤ_[7]) ^ 2 ∣ c n) ∧
    (∀ n : ℕ, 3 ≤ n → (7 : ℤ_[7]) ^ 3 ∣ c n) ∧
    (∀ m : ℤ_[7],
      pairThirdKindAll Q₁ (m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) 0 Q₂ hne m 0 =
        ∑' n : ℕ, c n * m ^ n) ∧
    (∀ m : ℤ_[7],
      PadicInt.toZModPow 3
          (pairThirdKindAll Q₁ (m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) 0 Q₂ hne m 0) =
        ModBiv4.evalDoubleInt3 (toModBiv4 (bidiffBivPS Q₁ Q₂ hne))
          (PadicInt.toZModPow 3 m *
            ZMod.castHom (show 7 ^ 3 ∣ 7 ^ 5 by decide) (ZMod (7 ^ 3)) (toModSer5 sTilde).c0)
          0 (PadicInt.toZModPow 3 m) 0) := by
  intro sTilde c
  refine ⟨summable_compBidiff_term Q₁ Q₂ hne s hs,
    compBidiffCoeff_zero Q₁ Q₂ hne s hs,
    compBidiffCoeff_one Q₁ Q₂ hne s hs,
    fun n hn => seven_sq_dvd_compBidiffCoeff Q₁ Q₂ hne s hs hn,
    fun n hn => seven_cube_dvd_compBidiffCoeff Q₁ Q₂ hne s hs hn,
    ?_, ?_⟩
  · intro m
    set ms := m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde
    let hRow : ℕ → PowerSeries ℤ_[7] := fun j =>
      compPS (PowerSeries.coeff j (bidiffBivPS Q₁ Q₂ hne)) s hs * derivPS s
    have hL_eq : pairThirdKindAll Q₁ ms 0 Q₂ hne m 0 =
        intPS (PowerSeries.mk fun j => intPS (hRow j) m) m := by
      rw [pairThirdKindAll_eq_doubleIntBidiff, doubleIntBidiff_symm]
      unfold doubleIntBidiff
      dsimp only
      rw [intPS_zero, sub_zero]
      congr 1; apply PowerSeries.ext; intro j
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, intPS_zero, sub_zero]
      have hrow_eq : (PowerSeries.mk fun i => bidiffCoeff Q₂ Q₁ hne.symm j i) =
          PowerSeries.coeff j (bidiffBivPS Q₁ Q₂ hne) := by
        apply PowerSeries.ext; intro i
        rw [PowerSeries.coeff_mk, bidiffCoeff_symm Q₂ Q₁ hne.symm j i, bidiffCoeff]
      rw [hrow_eq]
      exact intPS_compPS_eq (PowerSeries.coeff j (bidiffBivPS Q₁ Q₂ hne)) s hs m
    rw [hL_eq, ← PadicInt.ext_of_toZModPow]
    intro N
    set M : ℕ := 2 * N + 2 with hM
    let T : ℕ × ℕ → ℤ_[7] := fun p =>
      scaleDiv7Pow (p.1 + 1) (Nat.succ_pos p.1) (intPSCoeff (hRow p.1) (p.2 + 1)) * m ^ (p.1 + p.2 + 2)
    have hT_zero_of_ge : ∀ j a : ℕ, (2 * N ≤ j + 1 ∨ 2 * N ≤ a + 1) →
        (7 : ℤ_[7]) ^ N ∣ T (j, a) := by
      intro j a hja
      rcases hja with hj | ha
      · exact dvd_mul_of_dvd_left (seven_pow_dvd_scaleDiv7Pow_of_two_mul (Nat.succ_pos j) hj _) _
      · rcases seven_pow_dvd_scaleDiv7Pow_of_two_mul (Nat.succ_pos a) ha
          (PowerSeries.coeff a (hRow j)) with ⟨x, hx⟩
        change (7 : ℤ_[7]) ^ N ∣ scaleDiv7Pow (j + 1) (Nat.succ_pos j) (scaleDiv7Pow (a + 1) (Nat.succ_pos a) _) * _
        rw [hx, scaleDiv7Pow_mul_left]
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hLHS : PadicInt.toZModPow N (intPS (PowerSeries.mk fun j => intPS (hRow j) m) m) =
        ∑ p ∈ Finset.range M ×ˢ Finset.range M, PadicInt.toZModPow N (T p) := by
      rw [intPS, ← (summable_intPS_term _ m).sum_add_tsum_nat_add (M + 1), map_add, map_sum]
      have htail1 : (7 : ℤ_[7]) ^ N ∣ ∑' n : ℕ,
          intPSCoeff (PowerSeries.mk fun j => intPS (hRow j) m) (n + (M + 1)) * m ^ (n + (M + 1)) := by
        rw [← norm_le_seven_neg_pow_iff_dvd]
        refine norm_tsum_le_of_forall_norm_le (by positivity)
          ((summable_nat_add_iff (M + 1)).mpr (summable_intPS_term _ m)) fun n => ?_
        rw [norm_le_seven_neg_pow_iff_dvd]
        have hadd : n + (M + 1) = (n + M) + 1 := by omega
        rw [hadd]
        exact dvd_mul_of_dvd_left
          (seven_pow_dvd_scaleDiv7Pow_of_two_mul (Nat.succ_pos (n + M)) (by omega) _) _
      rw [(toZModPow_eq_zero_iff_dvd_seven_pow N _).mpr htail1, add_zero,
        Finset.sum_range_succ', intPSCoeff_zero, zero_mul, map_zero, add_zero]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [intPSCoeff, PowerSeries.coeff_mk]
      rw [intPS, ← (summable_intPS_term (hRow j) m).sum_add_tsum_nat_add (M + 1),
        scaleDiv7Pow_add, add_mul, map_add]
      have htail2 : (7 : ℤ_[7]) ^ N ∣
          scaleDiv7Pow (j + 1) (Nat.succ_pos j)
            (∑' a : ℕ, intPSCoeff (hRow j) (a + (M + 1)) * m ^ (a + (M + 1))) * m ^ (j + 1) := by
        have hinner : (7 : ℤ_[7]) ^ N ∣
            ∑' a : ℕ, intPSCoeff (hRow j) (a + (M + 1)) * m ^ (a + (M + 1)) := by
          rw [← norm_le_seven_neg_pow_iff_dvd]
          refine norm_tsum_le_of_forall_norm_le (by positivity)
            ((summable_nat_add_iff (M + 1)).mpr (summable_intPS_term (hRow j) m)) fun a => ?_
          rw [norm_le_seven_neg_pow_iff_dvd]
          have hadd : a + (M + 1) = (a + M) + 1 := by omega
          rw [hadd]
          exact dvd_mul_of_dvd_left
            (seven_pow_dvd_scaleDiv7Pow_of_two_mul (Nat.succ_pos (a + M)) (by omega) _) _
        rcases hinner with ⟨x, hx⟩
        rw [hx, scaleDiv7Pow_mul_left]
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      rw [(toZModPow_eq_zero_iff_dvd_seven_pow N _).mpr htail2, add_zero,
        Finset.sum_range_succ', intPSCoeff_zero, zero_mul, add_zero]
      have hsc_sum : ∀ (S : Finset ℕ) (g : ℕ → ℤ_[7]),
          scaleDiv7Pow (j + 1) (Nat.succ_pos j) (∑ a ∈ S, g a) =
            ∑ a ∈ S, scaleDiv7Pow (j + 1) (Nat.succ_pos j) (g a) := fun S g => by
        induction S using Finset.cons_induction with
        | empty => simp [scaleDiv7Pow_zero]
        | cons a S ha ih => rw [Finset.sum_cons, Finset.sum_cons, scaleDiv7Pow_add, ih]
      rw [hsc_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1; dsimp only [T]
      rw [mul_comm (intPSCoeff (hRow j) (a + 1)) (m ^ (a + 1)), scaleDiv7Pow_mul_left,
        show j + a + 2 = (a + 1) + (j + 1) by omega, pow_add]
      ring
    have hRHS : PadicInt.toZModPow N (∑' n : ℕ, c n * m ^ n) =
        ∑ p ∈ Finset.range M ×ˢ Finset.range M, PadicInt.toZModPow N (T p) := by
      rw [← (summable_compBidiff_term Q₁ Q₂ hne s hs m).sum_add_tsum_nat_add (2 * M + 1),
        map_add, map_sum]
      have htailR : (7 : ℤ_[7]) ^ N ∣ ∑' n : ℕ, c (n + (2 * M + 1)) * m ^ (n + (2 * M + 1)) := by
        rw [← norm_le_seven_neg_pow_iff_dvd]
        refine norm_tsum_le_of_forall_norm_le (by positivity)
          ((summable_nat_add_iff (2 * M + 1)).mpr (summable_compBidiff_term Q₁ Q₂ hne s hs m)) fun n => ?_
        rw [norm_le_seven_neg_pow_iff_dvd]
        refine dvd_mul_of_dvd_left ?_ _
        dsimp only [c]; unfold compBidiffCoeff
        simp only [show ¬ n + (2 * M + 1) < 2 by omega, ↓reduceIte]
        refine Finset.dvd_sum fun j hj => ?_
        have hjlt : j < n + (2 * M + 1) - 1 := Finset.mem_range.mp hj
        by_cases hjN : 2 * N ≤ j + 1
        · exact seven_pow_dvd_scaleDiv7Pow_of_two_mul (Nat.succ_pos j) hjN _
        · have hqN : 2 * N ≤ n + (2 * M + 1) - 1 - j := by omega
          cases hq : n + (2 * M + 1) - 1 - j with
          | zero => rw [hq] at hqN; omega
          | succ a =>
            rw [hq] at hqN
            rcases seven_pow_dvd_scaleDiv7Pow_of_two_mul (Nat.succ_pos a) hqN
              (PowerSeries.coeff a (hRow j)) with ⟨x, hx⟩
            change (7 : ℤ_[7]) ^ N ∣ scaleDiv7Pow (j + 1) (Nat.succ_pos j)
              (scaleDiv7Pow (a + 1) (Nat.succ_pos a) _)
            rw [hx, scaleDiv7Pow_mul_left]
            exact dvd_mul_right _ _
      rw [(toZModPow_eq_zero_iff_dvd_seven_pow N _).mpr htailR, add_zero]
      have hsum_n : ∑ n ∈ Finset.range (2 * M + 1), PadicInt.toZModPow N (c n * m ^ n) =
          ∑ n ∈ (Finset.range (2 * M + 1)).filter (fun n => 2 ≤ n),
            ∑ j ∈ Finset.range (n - 1), PadicInt.toZModPow N (T (j, n - 2 - j)) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * M + 1)) (fun n => 2 ≤ n)]
        have h0 : ∑ n ∈ (Finset.range (2 * M + 1)).filter (fun n => ¬ 2 ≤ n),
            PadicInt.toZModPow N (c n * m ^ n) = 0 :=
          Finset.sum_eq_zero fun n hn => by
            have hlt : n < 2 := by have := (Finset.mem_filter.mp hn).2; omega
            simp [c, compBidiffCoeff, hlt]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn2 : 2 ≤ n := (Finset.mem_filter.mp hn).2
        simp only [c, compBidiffCoeff, not_lt_of_ge hn2, ↓reduceIte, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < n - 1 := Finset.mem_range.mp hj
        congr 1; dsimp only [T, hRow]
        rw [show n - 2 - j + 1 = n - 1 - j by omega, show j + (n - 2 - j) + 2 = n by omega]
      rw [hsum_n]
      let Sbig : Finset (ℕ × ℕ) :=
        ((Finset.range (2 * M + 1)).filter (fun n => 2 ≤ n)).biUnion fun n =>
          (Finset.range (n - 1)).image fun j => (j, n - 2 - j)
      have hSbig_eq : ∑ n ∈ (Finset.range (2 * M + 1)).filter (fun n => 2 ≤ n),
            ∑ j ∈ Finset.range (n - 1), PadicInt.toZModPow N (T (j, n - 2 - j)) =
          ∑ p ∈ Sbig, PadicInt.toZModPow N (T p) := by
        symm
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_image (fun x _ y _ hxy => congrArg Prod.fst hxy)]
        · intro n1 hn1 n2 hn2 hne12
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          rw [Finset.mem_image] at hp1 hp2
          rcases hp1 with ⟨j1, hj1, rfl⟩
          rcases hp2 with ⟨j2, hj2, heq⟩
          have h1 : j2 = j1 := congrArg Prod.fst heq
          have h2 : n2 - 2 - j2 = n1 - 2 - j1 := congrArg Prod.snd heq
          have := (Finset.mem_filter.mp hn1).2
          have := (Finset.mem_filter.mp hn2).2
          have := Finset.mem_range.mp hj1
          have := Finset.mem_range.mp hj2
          omega
      rw [hSbig_eq]
      have hsub : Finset.range M ×ˢ Finset.range M ⊆ Sbig := by
        intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rw [Finset.mem_range] at hp1 hp2
        simp only [Sbig, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        refine ⟨p.1 + p.2 + 2, ⟨by omega, by omega⟩, p.1, by omega, ?_⟩
        exact Prod.ext rfl (by omega)
      symm
      refine Finset.sum_subset hsub fun p hpS hpnot => ?_
      simp only [Sbig, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
        Finset.mem_image] at hpS
      rcases hpS with ⟨n, ⟨_, _⟩, j, _, rfl⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or] at hpnot
      have hge : 2 * N ≤ j + 1 ∨ 2 * N ≤ (n - 2 - j) + 1 := by omega
      exact (toZModPow_eq_zero_iff_dvd_seven_pow N _).mpr (hT_zero_of_ge j (n - 2 - j) hge)
    rw [hLHS, hRHS]
  · intro m
    rw [pairThirdKindAll_eq_doubleIntBidiff, toZModPow3_doubleIntBidiff]
    unfold ModBiv4.evalDoubleInt3
    have h49_7 : (49 : ZMod (7 ^ 3)) * 7 = 0 := by decide
    have hcast53 : ZMod.castHom (show 7 ^ 3 ∣ 7 ^ 5 by decide) (ZMod (7 ^ 3)) (toModSer5 sTilde).c0 =
        PadicInt.toZModPow 3 (PowerSeries.constantCoeff sTilde) := by
      change ZMod.castHom (show 7 ^ 3 ∣ 7 ^ 5 by decide) (ZMod (7 ^ 3))
        (PadicInt.toZModPow 5 (PowerSeries.coeff 0 sTilde)) = _
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      exact congrArg (fun φ : ℤ_[7] →+* ZMod (7 ^ 3) => φ (PowerSeries.constantCoeff sTilde))
        (PadicInt.zmod_cast_comp_toZModPow (p := 7) 3 5 (by omega))
    have hd7 : (7 : ℤ_[7]) ∣ (evalPS (7 * m) (dvd_mul_right 7 m) sTilde - PowerSeries.constantCoeff sTilde) := by
      rw [← toZMod_eq_zero_iff_dvd_seven, map_sub, toZMod_evalPS, sub_self]
    rcases hd7 with ⟨q, hq⟩
    have hev : PadicInt.toZModPow 3 (evalPS (7 * m) (dvd_mul_right 7 m) sTilde) =
        PadicInt.toZModPow 3 (PowerSeries.constantCoeff sTilde) + 7 * PadicInt.toZModPow 3 q := by
      have h1 : evalPS (7 * m) (dvd_mul_right 7 m) sTilde = PowerSeries.constantCoeff sTilde + 7 * q := by
        linear_combination hq
      rw [h1, map_add, map_mul, map_ofNat]
    rw [hcast53, map_mul, hev]
    simp only [map_zero, sub_zero]
    linear_combination
      (ZMod.castHom (show 7 ^ 3 ∣ 7 ^ 5 by decide) (ZMod (7 ^ 3)) (toModBiv4 (bidiffBivPS Q₁ Q₂ hne)).r0.c0 *
        PadicInt.toZModPow 3 m * PadicInt.toZModPow 3 q * PadicInt.toZModPow 3 m) * h49_7

/-- Exact mod-`7^5` formula for the composed bidifferential pairing. -/
theorem toZModPow5_pairThirdKindAll_compPS (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁)
    (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) (m : ℤ_[7]) :
    let sTilde := divXPowPS 1 s (coeff_lt_one_eq_zero hs)
    let mm := PadicInt.toZModPow 5 m
    PadicInt.toZModPow 5
        (pairThirdKindAll Q₁ (m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) 0 Q₂ hne m 0) =
      ModBiv4.evalDoubleInt5 (toModBiv4 (bidiffBivPS Q₁ Q₂ hne))
        (mm * evalModSer5AtSevenMul (toModSer5 sTilde) mm) 0 mm 0 := by
  intro sTilde mm
  rw [pairThirdKindAll_eq_doubleIntBidiff, toZModPow5_doubleIntBidiff, map_mul, map_zero,
    toZModPow5_evalPS_seven_mul]

/-! ## Section 4: Power-Series Hensel Root Lifting (`henselRootPS`) -/

/-- General bivariate evaluation of `F : V d (PowerSeries R)` along `(xPS, yPS, zPS)` composed with `s`. -/
noncomputable def evalV_BivGen {R : Type*} [CommRing R] (d : ℕ) (F : Stage2.V d (PowerSeries R))
    (xPS yPS zPS s : PowerSeries R) : PowerSeries R :=
  Stage2.evalV d F (compPSGen xPS s) (compPSGen yPS s) (compPSGen zPS s)

/-- Bivariate evaluation of `F : V d (PowerSeries ℤ_[7])` along disk `R` composed with `s`. -/
noncomputable def evalV_BivPS (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) : PowerSeries ℤ_[7] :=
  Stage2.evalV d F
    (compPS (diskSpec R).xPS s hs) (compPS (diskSpec R).yPS s hs) (compPS (diskSpec R).zPS s hs)

/-- Truncated `ModSer5` bivariate evaluation of `F5 : V d ModSer5` along disk `R` composed with `s5`. -/
def evalV_BivModSer5 (d : ℕ) (F5 : Stage2.V d ModSer5) (R : Disk11) (s5 : ModSer5) : ModSer5 :=
  Stage2.evalV d F5
    (ModSer5.comp (diskX5 R) s5) (ModSer5.comp (diskY5 R) s5) (ModSer5.comp (diskZ5 R) s5)

theorem toModSer5_evalV_BivPS (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    toModSer5 (evalV_BivPS d F R s hs) =
      evalV_BivModSer5 d (Stage2.mapV d toModSer5 F) R (toModSer5 s) := by
  unfold evalV_BivPS evalV_BivModSer5
  rw [Stage2.mapV_evalV d toModSer5, toModSer5_compPS, toModSer5_compPS, toModSer5_compPS]
  rcases toModSer5_coords R with ⟨hx, hy, hz⟩
  rw [hx, hy, hz]

/-- Quadratic-and-higher-power invariance: if `s1(0) = s2(0) = 0` and `s1, s2` agree below degree `n`,
then `s1^j` and `s2^j` agree THROUGH degree `n` for EVERY `j ≥ 2`! -/
private theorem coeff_pow_eq_of_agree_lt_ge_two {R : Type*} [CommRing R] {s1 s2 : PowerSeries R}
    (hs1 : PowerSeries.constantCoeff s1 = 0) (hs2 : PowerSeries.constantCoeff s2 = 0)
    {n : ℕ} (hagree : ∀ k < n, PowerSeries.coeff k s1 = PowerSeries.coeff k s2) :
    ∀ j : ℕ, 2 ≤ j → ∀ m ≤ n, PowerSeries.coeff m (s1 ^ j) = PowerSeries.coeff m (s2 ^ j) := by
  intro j hj
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction r with
  | zero =>
    intro m hm
    rw [add_zero, sq, sq, coeff_mul_range, coeff_mul_range]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    by_cases h1 : a = 0
    · rw [h1, PowerSeries.coeff_zero_eq_constantCoeff, hs1, hs2, zero_mul, zero_mul]
    · by_cases h2 : m - a = 0
      · rw [h2, PowerSeries.coeff_zero_eq_constantCoeff, hs1, hs2, mul_zero, mul_zero]
      · rw [hagree a (by omega), hagree (m - a) (by omega)]
  | succ r ih =>
    intro m hm
    rw [show 2 + (r + 1) = (2 + r) + 1 by omega, pow_succ, pow_succ,
      coeff_mul_range, coeff_mul_range]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    by_cases h1 : a = 0
    · rw [h1, coeff_pow_zero_of_lt hs1 (by omega), coeff_pow_zero_of_lt hs2 (by omega),
        zero_mul, zero_mul]
    · rw [ih a (by omega), hagree (m - a) (by omega)]

/-- Linearization of `compPSGen M s` at degree `n ≥ 1` when `s1(0) = s2(0) = 0`. -/
private theorem coeff_compPSGen_sub_of_agree_lt {R : Type*} [CommRing R] (M : PowerSeries R)
    {s1 s2 : PowerSeries R}
    (hs1 : PowerSeries.constantCoeff s1 = 0) (hs2 : PowerSeries.constantCoeff s2 = 0)
    {n : ℕ} (hn : 1 ≤ n)
    (hagree : ∀ k < n, PowerSeries.coeff k s1 = PowerSeries.coeff k s2) :
    (∀ m < n, PowerSeries.coeff m (compPSGen M s1) = PowerSeries.coeff m (compPSGen M s2)) ∧
    PowerSeries.coeff n (compPSGen M s1) - PowerSeries.coeff n (compPSGen M s2) =
      PowerSeries.coeff 1 M * (PowerSeries.coeff n s1 - PowerSeries.coeff n s2) := by
  constructor
  · intro m hm
    rw [coeff_compPSGen, coeff_compPSGen]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    match k with
    | 0 => rfl
    | 1 => simpa only [pow_one] using hagree m hm
    | k + 2 => exact coeff_pow_eq_of_agree_lt_ge_two hs1 hs2 hagree (k + 2) (by omega) m (le_of_lt hm)
  · rw [coeff_compPSGen, coeff_compPSGen, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single 1]
    · rw [pow_one, pow_one, ← mul_sub]
    · intro k _ hk1
      match k with
      | 0 => simp
      | 1 => exact absurd rfl hk1
      | k + 2 =>
        rw [coeff_pow_eq_of_agree_lt_ge_two hs1 hs2 hagree (k + 2) (by omega) n le_rfl, sub_self]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Exact degree-`n` linearization of `evalV_BivGen` over ANY commutative ring `R`. -/
private theorem coeff_evalV_BivGen_sub {R : Type*} [CommRing R] (d : ℕ)
    (F : Stage2.V d (PowerSeries R)) (xPS yPS zPS : PowerSeries R)
    {s1 s2 : PowerSeries R}
    (hs1 : PowerSeries.constantCoeff s1 = 0) (hs2 : PowerSeries.constantCoeff s2 = 0)
    {n : ℕ} (hn : 1 ≤ n)
    (hagree : ∀ k < n, PowerSeries.coeff k s1 = PowerSeries.coeff k s2) :
    PowerSeries.coeff n (evalV_BivGen d F xPS yPS zPS s1) -
      PowerSeries.coeff n (evalV_BivGen d F xPS yPS zPS s2) =
    PowerSeries.coeff 1
        (Stage2.evalV d (Stage2.mapV d PowerSeries.C (Stage2.mapV d PowerSeries.constantCoeff F)) xPS yPS zPS) *
      (PowerSeries.coeff n s1 - PowerSeries.coeff n s2) := by
  let monPS : Stage2.ReducedMon d → PowerSeries R := fun e =>
    xPS ^ e.1.1 * yPS ^ e.1.2.1 * zPS ^ e.1.2.2
  have hev_eq : ∀ (s : PowerSeries R) (hs : PowerSeries.constantCoeff s = 0),
      evalV_BivGen d F xPS yPS zPS s = ∑ e : Stage2.ReducedMon d, F e * compPSGen (monPS e) s := by
    intro s hs
    unfold evalV_BivGen Stage2.evalV
    refine Finset.sum_congr rfl fun e _ => ?_
    have hcomp : compPSGen (monPS e) s =
        compPSGen xPS s ^ e.1.1 * compPSGen yPS s ^ e.1.2.1 * compPSGen zPS s ^ e.1.2.2 := by
      change compPSHomGen s hs (xPS ^ e.1.1 * yPS ^ e.1.2.1 * zPS ^ e.1.2.2) = _
      simp only [map_mul, map_pow]; rfl
    rw [hcomp]; ring
  rw [hev_eq s1 hs1, hev_eq s2 hs2, map_sum, map_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ e : Stage2.ReducedMon d,
      PowerSeries.coeff n (F e * compPSGen (monPS e) s1) -
        PowerSeries.coeff n (F e * compPSGen (monPS e) s2) =
      PowerSeries.coeff 0 (F e) * PowerSeries.coeff 1 (monPS e) *
        (PowerSeries.coeff n s1 - PowerSeries.coeff n s2) := fun e => by
    have hc := coeff_compPSGen_sub_of_agree_lt (monPS e) hs1 hs2 hn hagree
    have hm := (coeff_mul_sub_of_agree_lt (C := F e) hc.1).2
    rw [mul_comm (F e), mul_comm (F e), hm, hc.2]; ring
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  unfold Stage2.evalV Stage2.mapV
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hrew : PowerSeries.C (PowerSeries.constantCoeff (F e)) *
      xPS ^ e.1.1 * yPS ^ e.1.2.1 * zPS ^ e.1.2.2 =
      PowerSeries.C (PowerSeries.constantCoeff (F e)) * monPS e := by
    dsimp only [monPS]; ring
  rw [hrew, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff]

/-- Recursive degree-by-degree Hensel coefficients for `henselRootPS`. -/
noncomputable def henselRootPSCoeff (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1
      (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R)) ≠ 0) : ℕ → ℤ_[7] :=
  let inv1 := invOfToZModNeZero
    (PowerSeries.coeff 1 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R)) h1
  WellFounded.fix Nat.lt_wfRel.wf fun n ih =>
    match n with
    | 0 => 0
    | k + 1 =>
      -inv1 * PowerSeries.coeff (k + 1)
        (evalV_BivGen d F (diskSpec R).xPS (diskSpec R).yPS (diskSpec R).zPS
          (PowerSeries.mk fun j => if hj : j < k + 1 then ih j hj else 0))

private theorem henselRootPSCoeff_zero (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1
      (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R)) ≠ 0) :
    henselRootPSCoeff d F R h1 0 = 0 := by
  unfold henselRootPSCoeff
  rw [WellFounded.fix_eq]

private theorem henselRootPSCoeff_succ (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1
      (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R)) ≠ 0) (k : ℕ) :
    henselRootPSCoeff d F R h1 (k + 1) =
      -invOfToZModNeZero
        (PowerSeries.coeff 1 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R)) h1 *
      PowerSeries.coeff (k + 1)
        (evalV_BivGen d F (diskSpec R).xPS (diskSpec R).yPS (diskSpec R).zPS
          (PowerSeries.mk fun j => if j < k + 1 then henselRootPSCoeff d F R h1 j else 0)) := by
  conv_lhs => unfold henselRootPSCoeff; rw [WellFounded.fix_eq]
  rfl

/-- Unique formal power series root `s(T) ∈ T ℤ_[7][[T]]` solving `evalV_BivPS d F R s = 0`. -/
noncomputable def henselRootPS (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (_h0 : PowerSeries.constantCoeff (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R) = 0)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1
      (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R)) ≠ 0) : PowerSeries ℤ_[7] :=
  PowerSeries.mk (henselRootPSCoeff d F R h1)

theorem constantCoeff_henselRootPS (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (h0 : PowerSeries.constantCoeff (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R) = 0)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1
      (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R)) ≠ 0) :
    PowerSeries.constantCoeff (henselRootPS d F R h0 h1) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, henselRootPS, PowerSeries.coeff_mk]
  exact henselRootPSCoeff_zero d F R h1

/-- Quotient `sTilde = s / X ∈ ℤ_[7][[T]]` of `henselRootPS`. -/
noncomputable def henselRootPSTilde (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (h0 : PowerSeries.constantCoeff (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R) = 0)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1
      (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R)) ≠ 0) : PowerSeries ℤ_[7] :=
  divXPowPS 1 (henselRootPS d F R h0 h1) (coeff_lt_one_eq_zero (constantCoeff_henselRootPS d F R h0 h1))

/-- Exact formal power-series vanishing `evalV_BivPS d F R (henselRootPS ...) = 0`. -/
theorem evalV_BivPS_henselRootPS (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (h0 : PowerSeries.constantCoeff (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R) = 0)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1
      (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R)) ≠ 0) :
    evalV_BivPS d F R (henselRootPS d F R h0 h1) (constantCoeff_henselRootPS d F R h0 h1) = 0 := by
  let s := henselRootPS d F R h0 h1
  have hs : PowerSeries.constantCoeff s = 0 := constantCoeff_henselRootPS d F R h0 h1
  apply PowerSeries.ext; intro n
  rw [map_zero]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    have hcc : ∀ g : PowerSeries ℤ_[7],
        PowerSeries.constantCoeff (compPS g s hs) = PowerSeries.constantCoeff g := fun g => by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, compPS, coeff_compPSGen, Finset.sum_range_one,
        pow_zero, PowerSeries.coeff_one]
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    have hcc_eval : PowerSeries.constantCoeff (evalV_BivPS d F R s hs) =
        PowerSeries.constantCoeff (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R) := by
      simp only [evalV_BivPS, evalV_PS, Stage2.evalV, Stage2.mapV, map_sum, map_mul, map_pow,
        PowerSeries.constantCoeff_C, hcc]
    rw [hcc_eval]; exact h0
  | succ k =>
    let sPrev : PowerSeries ℤ_[7] :=
      PowerSeries.mk fun j => if j < k + 1 then henselRootPSCoeff d F R h1 j else 0
    have hsPrev : PowerSeries.constantCoeff sPrev = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
      simp [Nat.succ_pos k, henselRootPSCoeff_zero]
    have hagree : ∀ j < k + 1, PowerSeries.coeff j s = PowerSeries.coeff j sPrev := fun j hj => by
      dsimp only [s, henselRootPS, sPrev]
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      simp only [hj, ↓reduceIte]
    have hlin := coeff_evalV_BivGen_sub d F (diskSpec R).xPS (diskSpec R).yPS (diskSpec R).zPS
      hs hsPrev (Nat.succ_pos k) hagree
    have hprev_k : PowerSeries.coeff (k + 1) sPrev = 0 := by simp [sPrev]
    have hs_k : PowerSeries.coeff (k + 1) s =
        -invOfToZModNeZero
          (PowerSeries.coeff 1 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R)) h1 *
        PowerSeries.coeff (k + 1) (evalV_BivPS d F R sPrev hsPrev) := by
      dsimp only [s, henselRootPS]
      rw [PowerSeries.coeff_mk]
      exact henselRootPSCoeff_succ d F R h1 k
    rw [hprev_k, sub_zero, hs_k] at hlin
    have hmul := mul_invOfToZModNeZero
      (PowerSeries.coeff 1 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R)) h1
    set c1 := PowerSeries.coeff 1 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R)
    set inv1 := invOfToZModNeZero c1 h1
    set qv := PowerSeries.coeff (k + 1) (evalV_BivPS d F R sPrev hsPrev)
    change PowerSeries.coeff (k + 1) (evalV_BivPS d F R s hs) - qv = c1 * (-inv1 * qv) at hlin
    linear_combination hlin - qv * hmul

/-- Pointwise vanishing of `F(7m)` at the lifted disk point `diskParam R (m * sTilde(7m))`. -/
theorem evalV_henselRootPS (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (h0 : PowerSeries.constantCoeff (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R) = 0)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1
      (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R)) ≠ 0)
    (m : ℤ_[7]) :
    let mR := m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSTilde d F R h0 h1)
    Stage2.evalV d (Stage2.mapV d (evalPS (7 * m) (dvd_mul_right 7 m)) F)
      (diskParam R mR).1 (diskParam R mR).2.1 (diskParam R mR).2.2 = 0 := by
  intro mR
  have h := congrArg (evalPS (7 * m) (dvd_mul_right 7 m)) (evalV_BivPS_henselRootPS d F R h0 h1)
  rw [map_zero, evalV_BivPS, Stage2.mapV_evalV,
    evalPS_seven_mul_compPS, evalPS_seven_mul_compPS, evalPS_seven_mul_compPS] at h
  exact h

/-- Pointwise uniqueness on disk `R`: `mR = m * sTilde(7m)` is the unique root of `F(7m)` in `R`. -/
theorem henselRootPS_unique (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (h0 : PowerSeries.constantCoeff (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R) = 0)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1
      (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R)) ≠ 0)
    (m m' : ℤ_[7])
    (hm' : Stage2.evalV d (Stage2.mapV d (evalPS (7 * m) (dvd_mul_right 7 m)) F)
      (diskParam R m').1 (diskParam R m').2.1 (diskParam R m').2.2 = 0) :
    m' = m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSTilde d F R h0 h1) := by
  let Fm := Stage2.mapV d (evalPS (7 * m) (dvd_mul_right 7 m)) F
  let F0 := Stage2.mapV d PowerSeries.constantCoeff F
  have hred : Stage2.mapV d PadicInt.toZMod Fm = Stage2.mapV d PadicInt.toZMod F0 := by
    ext e; simp [Fm, F0, Stage2.mapV, toZMod_evalPS]
  have hf_red : PowerSeries.map PadicInt.toZMod (evalV_PS d Fm R) =
      PowerSeries.map PadicInt.toZMod (evalV_PS d F0 R) := by
    unfold evalV_PS
    rw [Stage2.mapV_evalV d (PowerSeries.map PadicInt.toZMod),
      Stage2.mapV_evalV d (PowerSeries.map PadicInt.toZMod)]
    congr 1; ext e
    have he := congrFun hred e
    simp only [Stage2.mapV] at he ⊢
    rw [PowerSeries.map_C, PowerSeries.map_C, he]
  have hf0 : (7 : ℤ_[7]) ∣ PowerSeries.coeff 0 (evalV_PS d Fm R) := by
    rw [← toZMod_eq_zero_iff_dvd_seven, PowerSeries.coeff_zero_eq_constantCoeff]
    have hc := congrArg (PowerSeries.coeff 0) hf_red
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
      h0, map_zero] at hc
    exact hc
  have hf1 : PadicInt.toZMod (PowerSeries.coeff 1 (evalV_PS d Fm R)) ≠ 0 := by
    have hc := congrArg (PowerSeries.coeff 1) hf_red
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hc
    rw [hc]; exact h1
  have huniq := powerSeries_hensel_unique_root (evalV_PS d Fm R) hf0 hf1
  exact huniq.unique (by rw [evalPS_evalV_PS]; exact hm')
    (by rw [evalPS_evalV_PS]; exact evalV_henselRootPS d F R h0 h1 m)

/-- Mod-`7^5` uniqueness characterization of `toModSer5 (henselRootPS d F R h0 h1)`. -/
theorem toModSer5_henselRootPS_eq (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (h0 : PowerSeries.constantCoeff (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R) = 0)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1
      (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R)) ≠ 0)
    (s5 : ModSer5) (hs5_0 : s5.c0 = 0)
    (hs5_eq : evalV_BivModSer5 d (Stage2.mapV d toModSer5 F) R s5 = 0) :
    toModSer5 (henselRootPS d F R h0 h1) = s5 := by
  set a := toModSer5 (henselRootPS d F R h0 h1)
  have ha0 : a.c0 = 0 := by
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 (henselRootPS d F R h0 h1)) = 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_henselRootPS, map_zero]
  have ha_eq : evalV_BivModSer5 d (Stage2.mapV d toModSer5 F) R a = 0 := by
    rw [← toModSer5_evalV_BivPS d F R (henselRootPS d F R h0 h1)
      (constantCoeff_henselRootPS d F R h0 h1), evalV_BivPS_henselRootPS, map_zero]
  let liftPS (s : ModSer5) : PowerSeries (ZMod (7 ^ 5)) :=
    PowerSeries.mk fun n => match n with
      | 0 => s.c0 | 1 => s.c1 | 2 => s.c2 | 3 => s.c3 | 4 => s.c4 | _ => 0
  let proj5 : PowerSeries (ZMod (7 ^ 5)) →+* ModSer5 :=
    { toFun := fun f => ⟨PowerSeries.coeff 0 f, PowerSeries.coeff 1 f, PowerSeries.coeff 2 f,
        PowerSeries.coeff 3 f, PowerSeries.coeff 4 f⟩
      map_one' := by apply ModSer5.ext <;> simp [PowerSeries.coeff_one]
      map_mul' := fun f g => by
        have hm : ∀ n, PowerSeries.coeff n (f * g) =
            ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g := fun n => by
          rw [PowerSeries.coeff_mul]
          exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n
        apply ModSer5.ext <;> simp [hm, Finset.sum_range_succ]
      map_zero' := by apply ModSer5.ext <;> simp
      map_add' := fun f g => by apply ModSer5.ext <;> simp }
  have hproj_lift : ∀ s : ModSer5, proj5 (liftPS s) = s := fun s => by
    apply ModSer5.ext <;> simp [proj5, liftPS]
  have hproj_comp : ∀ (u v : ModSer5), v.c0 = 0 →
      proj5 (compPSGen (liftPS u) (liftPS v)) = ModSer5.comp u v := by
    intro u v hv0
    have hv_cc : PowerSeries.constantCoeff (liftPS v) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [liftPS, hv0]
    have hpow : ∀ k : ℕ, proj5 ((liftPS v) ^ k) = v ^ k := fun k => by
      rw [map_pow, hproj_lift]
    have hc : ∀ n < 5, PowerSeries.coeff n (compPSGen (liftPS u) (liftPS v)) =
        ∑ k ∈ Finset.range 5,
          PowerSeries.coeff k (liftPS u) * PowerSeries.coeff n ((liftPS v) ^ k) := fun n hn =>
      coeff_compPSGen_eq_range (liftPS u) hv_cc hn
    apply ModSer5.ext
    · change PowerSeries.coeff 0 (compPSGen (liftPS u) (liftPS v)) = _
      rw [hc 0 (by omega)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        ModSer5.comp, ModSer5.sum_c0, ModSer5.mul_c0, ModSer5.ofConst_c0]
      have p2 : PowerSeries.coeff 0 ((liftPS v) ^ 2) = (v ^ 2).c0 := congrArg ModSer5.c0 (hpow 2)
      have p3 : PowerSeries.coeff 0 ((liftPS v) ^ 3) = (v ^ 3).c0 := congrArg ModSer5.c0 (hpow 3)
      have p4 : PowerSeries.coeff 0 ((liftPS v) ^ 4) = (v ^ 4).c0 := congrArg ModSer5.c0 (hpow 4)
      rw [p2, p3, p4]; simp [liftPS, PowerSeries.coeff_one]
    · change PowerSeries.coeff 1 (compPSGen (liftPS u) (liftPS v)) = _
      rw [hc 1 (by omega)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        ModSer5.comp, ModSer5.sum_c1, ModSer5.mul_c1, ModSer5.ofConst_c0, ModSer5.ofConst_c1,
        zero_mul, add_zero, zero_add]
      have p2 : PowerSeries.coeff 1 ((liftPS v) ^ 2) = (v ^ 2).c1 := congrArg ModSer5.c1 (hpow 2)
      have p3 : PowerSeries.coeff 1 ((liftPS v) ^ 3) = (v ^ 3).c1 := congrArg ModSer5.c1 (hpow 3)
      have p4 : PowerSeries.coeff 1 ((liftPS v) ^ 4) = (v ^ 4).c1 := congrArg ModSer5.c1 (hpow 4)
      rw [p2, p3, p4]; simp [liftPS, PowerSeries.coeff_one]
    · change PowerSeries.coeff 2 (compPSGen (liftPS u) (liftPS v)) = _
      rw [hc 2 (by omega)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        ModSer5.comp, ModSer5.sum_c2, ModSer5.mul_c2, ModSer5.ofConst_c0, ModSer5.ofConst_c1,
        ModSer5.ofConst_c2, zero_mul, add_zero, zero_add]
      have p2 : PowerSeries.coeff 2 ((liftPS v) ^ 2) = (v ^ 2).c2 := congrArg ModSer5.c2 (hpow 2)
      have p3 : PowerSeries.coeff 2 ((liftPS v) ^ 3) = (v ^ 3).c2 := congrArg ModSer5.c2 (hpow 3)
      have p4 : PowerSeries.coeff 2 ((liftPS v) ^ 4) = (v ^ 4).c2 := congrArg ModSer5.c2 (hpow 4)
      rw [p2, p3, p4]; simp [liftPS, PowerSeries.coeff_one]
    · change PowerSeries.coeff 3 (compPSGen (liftPS u) (liftPS v)) = _
      rw [hc 3 (by omega)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        ModSer5.comp, ModSer5.sum_c3, ModSer5.mul_c3, ModSer5.ofConst_c0, ModSer5.ofConst_c1,
        ModSer5.ofConst_c2, ModSer5.ofConst_c3, zero_mul, add_zero, zero_add]
      have p2 : PowerSeries.coeff 3 ((liftPS v) ^ 2) = (v ^ 2).c3 := congrArg ModSer5.c3 (hpow 2)
      have p3 : PowerSeries.coeff 3 ((liftPS v) ^ 3) = (v ^ 3).c3 := congrArg ModSer5.c3 (hpow 3)
      have p4 : PowerSeries.coeff 3 ((liftPS v) ^ 4) = (v ^ 4).c3 := congrArg ModSer5.c3 (hpow 4)
      rw [p2, p3, p4]; simp [liftPS, PowerSeries.coeff_one]
    · change PowerSeries.coeff 4 (compPSGen (liftPS u) (liftPS v)) = _
      rw [hc 4 (by omega)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        ModSer5.comp, ModSer5.sum_c4, ModSer5.mul_c4, ModSer5.ofConst_c0, ModSer5.ofConst_c1,
        ModSer5.ofConst_c2, ModSer5.ofConst_c3, ModSer5.ofConst_c4, zero_mul, add_zero, zero_add]
      have p2 : PowerSeries.coeff 4 ((liftPS v) ^ 2) = (v ^ 2).c4 := congrArg ModSer5.c4 (hpow 2)
      have p3 : PowerSeries.coeff 4 ((liftPS v) ^ 3) = (v ^ 3).c4 := congrArg ModSer5.c4 (hpow 3)
      have p4 : PowerSeries.coeff 4 ((liftPS v) ^ 4) = (v ^ 4).c4 := congrArg ModSer5.c4 (hpow 4)
      rw [p2, p3, p4]; simp [liftPS, PowerSeries.coeff_one]
  let FL : Stage2.V d (PowerSeries (ZMod (7 ^ 5))) := fun e => liftPS (toModSer5 (F e))
  have hproj_biv : ∀ v : ModSer5, v.c0 = 0 →
      proj5 (evalV_BivGen d FL (liftPS (diskX5 R)) (liftPS (diskY5 R)) (liftPS (diskZ5 R)) (liftPS v)) =
        evalV_BivModSer5 d (Stage2.mapV d toModSer5 F) R v := fun v hv0 => by
    unfold evalV_BivGen evalV_BivModSer5
    rw [Stage2.mapV_evalV d proj5, hproj_comp _ _ hv0, hproj_comp _ _ hv0, hproj_comp _ _ hv0]
    congr 1; funext e; exact hproj_lift (toModSer5 (F e))
  have hc1_eq : PowerSeries.coeff 1
      (Stage2.evalV d (Stage2.mapV d PowerSeries.C (Stage2.mapV d PowerSeries.constantCoeff FL))
        (liftPS (diskX5 R)) (liftPS (diskY5 R)) (liftPS (diskZ5 R))) =
      PadicInt.toZModPow 5 (PowerSeries.coeff 1
        (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R)) := by
    have hproj1 : proj5 (Stage2.evalV d (Stage2.mapV d PowerSeries.C (Stage2.mapV d PowerSeries.constantCoeff FL))
        (liftPS (diskX5 R)) (liftPS (diskY5 R)) (liftPS (diskZ5 R))) =
        toModSer5 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R) := by
      rw [Stage2.mapV_evalV d proj5, hproj_lift, hproj_lift, hproj_lift]
      unfold evalV_PS
      rw [Stage2.mapV_evalV d toModSer5]
      rcases toModSer5_coords R with ⟨hx, hy, hz⟩
      rw [hx, hy, hz]
      congr 1; funext e
      simp only [Stage2.mapV, FL, toModSer5_C]
      apply ModSer5.ext <;> simp [proj5, liftPS, toModSer5, ModSer5.ofConst]
    exact congrArg ModSer5.c1 hproj1
  have hc1_unit : IsUnit (PadicInt.toZModPow 5 (PowerSeries.coeff 1
      (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))) := by
    refine ⟨⟨PadicInt.toZModPow 5 _, PadicInt.toZModPow 5 (invOfToZModNeZero _ h1), ?_, ?_⟩, rfl⟩
    · rw [← map_mul, mul_invOfToZModNeZero, map_one]
    · rw [← map_mul, invOfToZModNeZero_mul, map_one]
  have hstep : ∀ n : ℕ, 1 ≤ n → n ≤ 4 →
      (∀ k < n, PowerSeries.coeff k (liftPS a) = PowerSeries.coeff k (liftPS s5)) →
      PowerSeries.coeff n (liftPS a) = PowerSeries.coeff n (liftPS s5) := by
    intro n hn hn4 hagree
    have hlin := coeff_evalV_BivGen_sub d FL (liftPS (diskX5 R)) (liftPS (diskY5 R)) (liftPS (diskZ5 R))
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [liftPS, ha0])
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [liftPS, hs5_0])
      hn hagree
    have hproj_a : proj5 (evalV_BivGen d FL (liftPS (diskX5 R)) (liftPS (diskY5 R)) (liftPS (diskZ5 R)) (liftPS a)) = 0 := by
      rw [hproj_biv a ha0, ha_eq]
    have hproj_s5 : proj5 (evalV_BivGen d FL (liftPS (diskX5 R)) (liftPS (diskY5 R)) (liftPS (diskZ5 R)) (liftPS s5)) = 0 := by
      rw [hproj_biv s5 hs5_0, hs5_eq]
    have hzero_coeff : ∀ P : PowerSeries (ZMod (7 ^ 5)), proj5 P = 0 → PowerSeries.coeff n P = 0 := by
      intro P hP
      have c1 := congrArg ModSer5.c1 hP
      have c2 := congrArg ModSer5.c2 hP
      have c3 := congrArg ModSer5.c3 hP
      have c4 := congrArg ModSer5.c4 hP
      interval_cases n <;> assumption
    rw [hzero_coeff _ hproj_a, hzero_coeff _ hproj_s5, sub_self, hc1_eq] at hlin
    exact sub_eq_zero.mp (hc1_unit.mul_right_eq_zero.mp hlin.symm)
  have e0 : PowerSeries.coeff 0 (liftPS a) = PowerSeries.coeff 0 (liftPS s5) := by
    simp [liftPS, ha0, hs5_0]
  have e1 : PowerSeries.coeff 1 (liftPS a) = PowerSeries.coeff 1 (liftPS s5) :=
    hstep 1 le_rfl (by omega) fun k hk => by interval_cases k; exact e0
  have e2 : PowerSeries.coeff 2 (liftPS a) = PowerSeries.coeff 2 (liftPS s5) :=
    hstep 2 (by omega) (by omega) fun k hk => by interval_cases k; exact e0; exact e1
  have e3 : PowerSeries.coeff 3 (liftPS a) = PowerSeries.coeff 3 (liftPS s5) :=
    hstep 3 (by omega) (by omega) fun k hk => by interval_cases k; exact e0; exact e1; exact e2
  have e4 : PowerSeries.coeff 4 (liftPS a) = PowerSeries.coeff 4 (liftPS s5) :=
    hstep 4 (by omega) (by omega) fun k hk => by interval_cases k; exact e0; exact e1; exact e2; exact e3
  exact ModSer5.ext (ha0.trans hs5_0.symm)
    (by simpa [liftPS] using e1) (by simpa [liftPS] using e2)
    (by simpa [liftPS] using e3) (by simpa [liftPS] using e4)

/-- Existence and uniqueness of the `ModSer5` truncation of `henselRootPS`. -/
theorem existsUnique_modSer5_henselRootPS (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (h0 : PowerSeries.constantCoeff (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R) = 0)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1
      (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R)) ≠ 0) :
    ∃! s5 : ModSer5, s5.c0 = 0 ∧ evalV_BivModSer5 d (Stage2.mapV d toModSer5 F) R s5 = 0 := by
  refine ⟨toModSer5 (henselRootPS d F R h0 h1), ⟨?_, ?_⟩, fun s5 ⟨hs0, hseq⟩ =>
    (toModSer5_henselRootPS_eq d F R h0 h1 s5 hs0 hseq).symm⟩
  · change PadicInt.toZModPow 5 (PowerSeries.coeff 0 (henselRootPS d F R h0 h1)) = 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_henselRootPS, map_zero]
  · rw [← toModSer5_evalV_BivPS d F R (henselRootPS d F R h0 h1)
      (constantCoeff_henselRootPS d F R h0 h1), evalV_BivPS_henselRootPS, map_zero]

/-! ## Section 5: Self-Cancelling `V_3` Moving Family Theorem (`v3_moving_family`) -/

/-- The moving cubic family `f_A(T) = q_0 + ∑ r, α_r(T) • b_r ∈ V 3 (PowerSeries ℤ_[7])`. -/
noncomputable def v3MovingFamily {k : ℕ} (q0 : Stage2.V 3 ℤ_[7])
    (b : Fin k → Stage2.V 3 ℤ_[7]) (α : Fin k → PowerSeries ℤ_[7]) :
    Stage2.V 3 (PowerSeries ℤ_[7]) :=
  Stage2.mapV 3 PowerSeries.C q0 + ∑ r : Fin k, α r • Stage2.mapV 3 PowerSeries.C (b r)

private theorem mapV_sum {R S : Type*} [CommRing R] [CommRing S] {ι : Type*}
    (d : ℕ) (φ : R →+* S) (s : Finset ι) (f : ι → Stage2.V d R) :
    Stage2.mapV d φ (∑ i ∈ s, f i) = ∑ i ∈ s, Stage2.mapV d φ (f i) := by
  ext m
  simp [Stage2.mapV, map_sum]

theorem v3MovingFamily_constantCoeff {k : ℕ} (q0 : Stage2.V 3 ℤ_[7])
    (b : Fin k → Stage2.V 3 ℤ_[7]) (α : Fin k → PowerSeries ℤ_[7])
    (hα : ∀ r : Fin k, PowerSeries.constantCoeff (α r) = 0) :
    Stage2.mapV 3 PowerSeries.constantCoeff (v3MovingFamily q0 b α) = q0 := by
  ext e
  simp [v3MovingFamily, Stage2.mapV, map_add, map_sum, hα]

theorem v3MovingFamily_evalPS {k : ℕ} (q0 : Stage2.V 3 ℤ_[7])
    (b : Fin k → Stage2.V 3 ℤ_[7]) (α : Fin k → PowerSeries ℤ_[7]) (m : ℤ_[7]) :
    Stage2.mapV 3 (evalPS (7 * m) (dvd_mul_right 7 m)) (v3MovingFamily q0 b α) =
      q0 + ∑ r : Fin k, evalPS (7 * m) (dvd_mul_right 7 m) (α r) • b r := by
  ext e
  simp [v3MovingFamily, Stage2.mapV, map_add, map_sum, evalPS_C]

private lemma mulV_add_left {d1 d2 : ℕ} {R : Type*} [CommRing R]
    (u1 u2 : Stage2.V d1 R) (v : Stage2.V d2 R) :
    Stage2.mulV d1 d2 (u1 + u2) v = Stage2.mulV d1 d2 u1 v + Stage2.mulV d1 d2 u2 v := by
  rw [map_add, LinearMap.add_apply]

private lemma mulV_smul_left {d1 d2 : ℕ} {R : Type*} [CommRing R]
    (c : R) (u : Stage2.V d1 R) (v : Stage2.V d2 R) :
    Stage2.mulV d1 d2 (c • u) v = c • Stage2.mulV d1 d2 u v := by
  rw [map_smul, LinearMap.smul_apply]

private lemma mulV_sum_left {d1 d2 : ℕ} {R : Type*} [CommRing R] {ι : Type*}
    (S : Finset ι) (u : ι → Stage2.V d1 R) (v : Stage2.V d2 R) :
    Stage2.mulV d1 d2 (∑ i ∈ S, u i) v = ∑ i ∈ S, Stage2.mulV d1 d2 (u i) v := by
  rw [map_sum, LinearMap.sum_apply]

private lemma mulV_add_right {d1 d2 : ℕ} {R : Type*} [CommRing R]
    (u : Stage2.V d1 R) (v1 v2 : Stage2.V d2 R) :
    Stage2.mulV d1 d2 u (v1 + v2) = Stage2.mulV d1 d2 u v1 + Stage2.mulV d1 d2 u v2 :=
  map_add (Stage2.mulV d1 d2 u) v1 v2

private lemma mulV_smul_right {d1 d2 : ℕ} {R : Type*} [CommRing R]
    (u : Stage2.V d1 R) (c : R) (v : Stage2.V d2 R) :
    Stage2.mulV d1 d2 u (c • v) = c • Stage2.mulV d1 d2 u v :=
  map_smul (Stage2.mulV d1 d2 u) c v

private lemma mulV_sum_right {d1 d2 : ℕ} {R : Type*} [CommRing R] {ι : Type*}
    (u : Stage2.V d1 R) (S : Finset ι) (v : ι → Stage2.V d2 R) :
    Stage2.mulV d1 d2 u (∑ i ∈ S, v i) = ∑ i ∈ S, Stage2.mulV d1 d2 u (v i) :=
  map_sum (Stage2.mulV d1 d2 u) v S

private lemma mulV_add_sum_smul {d1 d2 k : ℕ} {R : Type*} [CommRing R]
    {q0 : Stage2.V d1 R} {w1 : Stage2.V d2 R}
    {b : Fin k → Stage2.V d1 R} {c : Fin k → Stage2.V d2 R}
    (hrel : ∀ r : Fin k, Stage2.mulV d1 d2 (b r) w1 = Stage2.mulV d1 d2 q0 (c r))
    (a : Fin k → R) :
    Stage2.mulV d1 d2 (q0 + ∑ r : Fin k, a r • b r) w1 =
      Stage2.mulV d1 d2 q0 (w1 + ∑ r : Fin k, a r • c r) := by
  rw [mulV_add_left, mulV_sum_left, mulV_add_right, mulV_sum_right]
  exact congrArg (Stage2.mulV d1 d2 q0 w1 + ·)
    (Finset.sum_congr rfl fun r _ => by rw [mulV_smul_left, hrel r, mulV_smul_right])

theorem v3MovingFamily_mulV {k : ℕ} (q0 w1 : Stage2.V 3 ℤ_[7])
    (b c : Fin k → Stage2.V 3 ℤ_[7])
    (hrel : ∀ r : Fin k, Stage2.mulV 3 3 (b r) w1 = Stage2.mulV 3 3 q0 (c r))
    (α : Fin k → PowerSeries ℤ_[7]) (m : ℤ_[7]) :
    let fAm := Stage2.mapV 3 (evalPS (7 * m) (dvd_mul_right 7 m)) (v3MovingFamily q0 b α)
    Stage2.mulV 3 3 fAm w1 =
      Stage2.mulV 3 3 q0 (w1 + ∑ r : Fin k, evalPS (7 * m) (dvd_mul_right 7 m) (α r) • c r) := by
  intro fAm
  rw [show fAm = q0 + ∑ r : Fin k, evalPS (7 * m) (dvd_mul_right 7 m) (α r) • b r from
    v3MovingFamily_evalPS q0 b α m]
  exact mulV_add_sum_smul hrel _

theorem v3MovingFamily_toZMod {k : ℕ} (q0 : Stage2.V 3 ℤ_[7])
    (b : Fin k → Stage2.V 3 ℤ_[7]) (α : Fin k → PowerSeries ℤ_[7])
    (hα : ∀ r : Fin k, PowerSeries.constantCoeff (α r) = 0) (m : ℤ_[7]) :
    Stage2.mapV 3 PadicInt.toZMod
      (Stage2.mapV 3 (evalPS (7 * m) (dvd_mul_right 7 m)) (v3MovingFamily q0 b α)) =
    Stage2.mapV 3 PadicInt.toZMod q0 := by
  rw [v3MovingFamily_evalPS, Stage2.mapV_add, mapV_sum]
  have h0 : ∑ r : Fin k, Stage2.mapV 3 PadicInt.toZMod
      (evalPS (7 * m) (dvd_mul_right 7 m) (α r) • b r) = 0 :=
    Finset.sum_eq_zero fun r _ => by
      rw [Stage2.mapV_smul, toZMod_evalPS, hα r, map_zero, zero_smul]
  rw [h0, add_zero]

/-- Deduce `b ∈ homSpace 3 R_eff` from `b * w1 = q0 * c`, `q0 ∈ homSpace 3 R_eff`,
and `divHom 3 w1` disjoint from `R_eff.support`. -/
theorem mem_homSpace_of_mulV_disjoint {q0 w1 b c : Stage2.V 3 ℤ_[7]}
    (hrel : Stage2.mulV 3 3 b w1 = Stage2.mulV 3 3 q0 c)
    {R_eff : Stage2.Div ℚ_[7]}
    (hq0_ne : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) q0 ≠ 0)
    (hw1_ne : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) w1 ≠ 0)
    (hq0_R : R_eff ≤ Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) q0) hq0_ne)
    (hw1_disj : ∀ v ∈ R_eff.support,
      Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) w1) hw1_ne v = 0) :
    Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) b ∈ Stage2.homSpace 3 R_eff := by
  let φQ := algebraMap ℤ_[7] ℚ_[7]
  intro hb_ne v
  by_cases hv : v ∈ R_eff.support
  · have hmulQ : Stage2.mulV 3 3 (Stage2.mapV 3 φQ b) (Stage2.mapV 3 φQ w1) =
        Stage2.mulV 3 3 (Stage2.mapV 3 φQ q0) (Stage2.mapV 3 φQ c) := by
      rw [← Stage2.mapV_mulV, ← Stage2.mapV_mulV, hrel]
    have hbw_ne : Stage2.mulV 3 3 (Stage2.mapV 3 φQ b) (Stage2.mapV 3 φQ w1) ≠ 0 :=
      Stage2.mulV_ne_zero hb_ne hw1_ne
    have hc_ne : Stage2.mapV 3 φQ c ≠ 0 := fun hc0 => by
      rw [hc0, map_zero] at hmulQ; exact hbw_ne hmulQ
    have hdiv_eq :
        Stage2.divHom 3 (Stage2.mapV 3 φQ b) hb_ne + Stage2.divHom 3 (Stage2.mapV 3 φQ w1) hw1_ne =
        Stage2.divHom 3 (Stage2.mapV 3 φQ q0) hq0_ne + Stage2.divHom 3 (Stage2.mapV 3 φQ c) hc_ne := by
      have h1 := Stage2.divHom_mulV 3 3 (Stage2.mapV 3 φQ b) (Stage2.mapV 3 φQ w1) hb_ne hw1_ne hbw_ne
      have h2 := Stage2.divHom_mulV 3 3 (Stage2.mapV 3 φQ q0) (Stage2.mapV 3 φQ c) hq0_ne hc_ne (hmulQ ▸ hbw_ne)
      rw [← h1, ← h2]; congr 1
    have hv_eq := congrFun (congrArg DFunLike.coe hdiv_eq) v
    simp only [Finsupp.add_apply] at hv_eq
    have hw0 := hw1_disj v hv
    have hc_nn : 0 ≤ Stage2.divHom 3 (Stage2.mapV 3 φQ c) hc_ne v :=
      Stage2.divHom_nonneg 3 _ hc_ne v
    have hq_ge : R_eff v ≤ Stage2.divHom 3 (Stage2.mapV 3 φQ q0) hq0_ne v := hq0_R v
    dsimp only [φQ] at hv_eq hc_nn hq_ge ⊢
    omega
  · rw [Finsupp.notMem_support_iff.mp hv]
    exact Stage2.divHom_nonneg 3 _ hb_ne v

private theorem mapV_Q7_ne_zero_of_toZMod_ne_zero {d : ℕ} {g : Stage2.V d ℤ_[7]}
    (hg7 : Stage2.mapV d PadicInt.toZMod g ≠ 0) :
    Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g ≠ 0 := by
  intro h0
  apply hg7
  ext e
  have he := congrFun h0 e
  simp only [Stage2.mapV, Pi.zero_apply] at he ⊢
  rw [PadicInt.coe_eq_zero.mp he, map_zero]

/-- **Self-Cancelling `V_3` Moving Family Theorem**:
For `fA = q0 + ∑ α_r b_r` with `b_r * w1 = q0 * c_r`, `g0 ∈ span(q0, b)`, `α_r(0) = 0`,
and `R_eff` dividing `q0` and each `b_r`, every specialization `fAm = fA(7m)` satisfies:
- exact self-cancelling product `fAm * w1 = q0 * (w1 + ∑ α_r(7m) c_r)`,
- mod-7 constancy `fAm ≡ q0 (mod 7)`,
- `R_eff ≤ divHom 3 fAm`, `R_eff ≤ divHom 3 g0`, and exact cancellation
  `divFuncRaw (fAm / g0) = (divHom 3 fAm - R_eff) - (divHom 3 g0 - R_eff)`,
- simple moving Hensel roots `mB j = m * sTilde_j(7m)` on any 3 disks `B3 j` where `q0`
  vanishes simply, with `divHom 3 fAm (ptPlace (diskParamPt (B3 j) (mB j))) = 1`. -/
theorem v3_moving_family {k : ℕ} (q0 w1 g0 : Stage2.V 3 ℤ_[7])
    (b c : Fin k → Stage2.V 3 ℤ_[7])
    (hrel : ∀ r : Fin k, Stage2.mulV 3 3 (b r) w1 = Stage2.mulV 3 3 q0 (c r))
    (cg0 : ℤ_[7]) (cg : Fin k → ℤ_[7])
    (hg0 : g0 = cg0 • q0 + ∑ r : Fin k, cg r • b r)
    (α : Fin k → PowerSeries ℤ_[7]) (hα : ∀ r : Fin k, PowerSeries.constantCoeff (α r) = 0)
    (hq0_mod7 : Stage2.mapV 3 PadicInt.toZMod q0 ≠ 0)
    (hg0_ne : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) g0 ≠ 0)
    (R_eff : Stage2.Div ℚ_[7])
    (hq0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) q0 ∈ Stage2.homSpace 3 R_eff)
    (hb_R : ∀ r : Fin k, Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (b r) ∈ Stage2.homSpace 3 R_eff)
    (B3 : Fin 3 → Disk11)
    (hB3_van : ∀ j : Fin 3, PowerSeries.constantCoeff (evalV_PS 3 q0 (B3 j)) = 0)
    (hB3_simp : ∀ j : Fin 3, PadicInt.toZMod (PowerSeries.coeff 1 (evalV_PS 3 q0 (B3 j))) ≠ 0) :
    let fA := v3MovingFamily q0 b α
    let h0' : ∀ j : Fin 3,
      PowerSeries.constantCoeff (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA) (B3 j)) = 0 :=
      fun j => by rw [v3MovingFamily_constantCoeff q0 b α hα]; exact hB3_van j
    let h1' : ∀ j : Fin 3,
      PadicInt.toZMod (PowerSeries.coeff 1
        (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA) (B3 j))) ≠ 0 :=
      fun j => by rw [v3MovingFamily_constantCoeff q0 b α hα]; exact hB3_simp j
    let s : Fin 3 → PowerSeries ℤ_[7] := fun j => henselRootPS 3 fA (B3 j) (h0' j) (h1' j)
    let sTilde : Fin 3 → PowerSeries ℤ_[7] := fun j => henselRootPSTilde 3 fA (B3 j) (h0' j) (h1' j)
    (∀ j : Fin 3, PowerSeries.constantCoeff (s j) = 0 ∧ s j = PowerSeries.X * sTilde j) ∧
    (∀ m : ℤ_[7],
      let fAm := Stage2.mapV 3 (evalPS (7 * m) (dvd_mul_right 7 m)) fA
      let fAmQ := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) fAm
      let g0Q := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) g0
      Stage2.mulV 3 3 fAm w1 =
        Stage2.mulV 3 3 q0 (w1 + ∑ r : Fin k, evalPS (7 * m) (dvd_mul_right 7 m) (α r) • c r) ∧
      Stage2.mapV 3 PadicInt.toZMod fAm = Stage2.mapV 3 PadicInt.toZMod q0 ∧
      ∃ hfAmQ : fAmQ ≠ 0,
        R_eff ≤ Stage2.divHom 3 fAmQ hfAmQ ∧
        R_eff ≤ Stage2.divHom 3 g0Q hg0_ne ∧
        Stage2.divFuncRaw
            (Stage2.toFuncFieldUnit 3 fAmQ hfAmQ / Stage2.toFuncFieldUnit 3 g0Q hg0_ne) =
          (Stage2.divHom 3 fAmQ hfAmQ - R_eff) - (Stage2.divHom 3 g0Q hg0_ne - R_eff) ∧
        ∀ j : Fin 3,
          let mB := m * evalPS (7 * m) (dvd_mul_right 7 m) (sTilde j)
          Stage2.evalV 3 fAm (diskParam (B3 j) mB).1 (diskParam (B3 j) mB).2.1 (diskParam (B3 j) mB).2.2 = 0 ∧
          (∀ m' : ℤ_[7],
            Stage2.evalV 3 fAm (diskParam (B3 j) m').1 (diskParam (B3 j) m').2.1 (diskParam (B3 j) m').2.2 = 0 →
            m' = mB) ∧
          Stage2.divHom 3 fAmQ hfAmQ (Stage2.ptPlace (diskParamPt (B3 j) mB)) = 1) := by
  intro fA h0' h1' s sTilde
  let φQ := algebraMap ℤ_[7] ℚ_[7]
  have hg0_R : Stage2.mapV 3 φQ g0 ∈ Stage2.homSpace 3 R_eff := by
    rw [hg0, Stage2.mapV_add, Stage2.mapV_smul, mapV_sum]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ hq0_R) (Submodule.sum_mem _ fun r _ => ?_)
    rw [Stage2.mapV_smul]; exact Submodule.smul_mem _ _ (hb_R r)
  refine ⟨fun j => ⟨constantCoeff_henselRootPS 3 fA (B3 j) (h0' j) (h1' j),
    by simpa [sTilde, henselRootPSTilde, pow_one] using
      (eq_X_pow_mul_divXPowPS 1 (s j)
        (coeff_lt_one_eq_zero (constantCoeff_henselRootPS 3 fA (B3 j) (h0' j) (h1' j))))⟩, ?_⟩
  intro m
  let fAm := Stage2.mapV 3 (evalPS (7 * m) (dvd_mul_right 7 m)) fA
  let fAmQ := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) fAm
  let g0Q := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) g0
  have hmod7 : Stage2.mapV 3 PadicInt.toZMod fAm = Stage2.mapV 3 PadicInt.toZMod q0 :=
    v3MovingFamily_toZMod q0 b α hα m
  have hfAmQ : fAmQ ≠ 0 := mapV_Q7_ne_zero_of_toZMod_ne_zero (by rw [hmod7]; exact hq0_mod7)
  have hfAm_R : fAmQ ∈ Stage2.homSpace 3 R_eff := by
    change Stage2.mapV 3 φQ fAm ∈ Stage2.homSpace 3 R_eff
    rw [show fAm = q0 + ∑ r : Fin k, evalPS (7 * m) (dvd_mul_right 7 m) (α r) • b r from
      v3MovingFamily_evalPS q0 b α m, Stage2.mapV_add, mapV_sum]
    refine Submodule.add_mem _ hq0_R (Submodule.sum_mem _ fun r _ => ?_)
    rw [Stage2.mapV_smul]; exact Submodule.smul_mem _ _ (hb_R r)
  refine ⟨v3MovingFamily_mulV q0 w1 b c hrel α m, hmod7, hfAmQ, hfAm_R hfAmQ, hg0_R hg0_ne, ?_, ?_⟩
  · have hr := Stage2.divHomRatio_val 3 fAmQ g0Q hfAmQ hg0_ne
    change Stage2.divFuncRaw (Stage2.toFuncFieldUnit 3 fAmQ hfAmQ / Stage2.toFuncFieldUnit 3 g0Q hg0_ne) = _ at hr
    rw [hr]; abel
  · intro j
    let mB := m * evalPS (7 * m) (dvd_mul_right 7 m) (sTilde j)
    have hvan : Stage2.evalV 3 fAm (diskParam (B3 j) mB).1 (diskParam (B3 j) mB).2.1 (diskParam (B3 j) mB).2.2 = 0 :=
      evalV_henselRootPS 3 fA (B3 j) (h0' j) (h1' j) m
    have huniq : ∀ m' : ℤ_[7],
        Stage2.evalV 3 fAm (diskParam (B3 j) m').1 (diskParam (B3 j) m').2.1 (diskParam (B3 j) m').2.2 = 0 →
        m' = mB :=
      fun m' hm' => henselRootPS_unique 3 fA (B3 j) (h0' j) (h1' j) m m' hm'
    refine ⟨hvan, huniq, ?_⟩
    have hpos : 0 < Stage2.divHom 3 fAmQ hfAmQ (Stage2.ptPlace (diskParamPt (B3 j) mB)) := by
      rw [diskParamPt, Stage2.divHom_ptPlace_pos_iff]
      have h := congrArg (algebraMap ℤ_[7] ℚ_[7]) hvan
      rw [map_zero, Stage2.mapV_evalV] at h
      exact h
    by_contra hne1
    have hge2 : (1 : ℤ) < Stage2.divHom 3 fAmQ hfAmQ (Stage2.ptPlace (diskParamPt (B3 j) mB)) := by
      change Stage2.divHom 3 fAmQ hfAmQ (Stage2.ptPlace (diskParamPt (B3 j) mB)) ≠ 1 at hne1
      omega
    have hc1_0 := coeff_shiftPS_evalV_PS_zero_of_lt_divHom 3 fAm hfAmQ (B3 j) mB hge2
    have hmod_c1 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS mB (evalV_PS 3 fAm (B3 j)))) =
        PadicInt.toZMod (PowerSeries.coeff 1 (evalV_PS 3 q0 (B3 j))) := by
      have hs1 := congrArg (PowerSeries.coeff 1) (toZMod_shiftPS mB (evalV_PS 3 fAm (B3 j)))
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hs1
      rw [hs1]
      have hf_red : PowerSeries.map PadicInt.toZMod (evalV_PS 3 fAm (B3 j)) =
          PowerSeries.map PadicInt.toZMod (evalV_PS 3 q0 (B3 j)) := by
        unfold evalV_PS
        rw [Stage2.mapV_evalV 3 (PowerSeries.map PadicInt.toZMod),
          Stage2.mapV_evalV 3 (PowerSeries.map PadicInt.toZMod)]
        congr 1; ext e
        have he := congrFun hmod7 e
        simp only [Stage2.mapV] at he ⊢
        rw [PowerSeries.map_C, PowerSeries.map_C, he]
      have h1 := congrArg (PowerSeries.coeff 1) hf_red
      rwa [PowerSeries.coeff_map, PowerSeries.coeff_map] at h1
    rw [hc1_0, map_zero] at hmod_c1
    exact hB3_simp j hmod_c1.symm

/-- Disjoint-`w1` specialization of `v3_moving_family`, deducing `R_eff ≤ divHom 3 (b r)`
automatically from `b r * w1 = q0 * c r` and `divHom 3 w1` disjoint from `R_eff.support`. -/
theorem v3_moving_family_of_disjoint {k : ℕ} (q0 w1 g0 : Stage2.V 3 ℤ_[7])
    (b c : Fin k → Stage2.V 3 ℤ_[7])
    (hrel : ∀ r : Fin k, Stage2.mulV 3 3 (b r) w1 = Stage2.mulV 3 3 q0 (c r))
    (cg0 : ℤ_[7]) (cg : Fin k → ℤ_[7])
    (hg0 : g0 = cg0 • q0 + ∑ r : Fin k, cg r • b r)
    (α : Fin k → PowerSeries ℤ_[7]) (hα : ∀ r : Fin k, PowerSeries.constantCoeff (α r) = 0)
    (hq0_mod7 : Stage2.mapV 3 PadicInt.toZMod q0 ≠ 0)
    (hw1_ne : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) w1 ≠ 0)
    (hg0_ne : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) g0 ≠ 0)
    (R_eff : Stage2.Div ℚ_[7])
    (hq0_R : R_eff ≤ Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) q0)
      (mapV_Q7_ne_zero_of_toZMod_ne_zero hq0_mod7))
    (hw1_disj : ∀ v ∈ R_eff.support,
      Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) w1) hw1_ne v = 0)
    (B3 : Fin 3 → Disk11)
    (hB3_van : ∀ j : Fin 3, PowerSeries.constantCoeff (evalV_PS 3 q0 (B3 j)) = 0)
    (hB3_simp : ∀ j : Fin 3, PadicInt.toZMod (PowerSeries.coeff 1 (evalV_PS 3 q0 (B3 j))) ≠ 0) :
    let fA := v3MovingFamily q0 b α
    let h0' : ∀ j : Fin 3,
      PowerSeries.constantCoeff (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA) (B3 j)) = 0 :=
      fun j => by rw [v3MovingFamily_constantCoeff q0 b α hα]; exact hB3_van j
    let h1' : ∀ j : Fin 3,
      PadicInt.toZMod (PowerSeries.coeff 1
        (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA) (B3 j))) ≠ 0 :=
      fun j => by rw [v3MovingFamily_constantCoeff q0 b α hα]; exact hB3_simp j
    let s : Fin 3 → PowerSeries ℤ_[7] := fun j => henselRootPS 3 fA (B3 j) (h0' j) (h1' j)
    let sTilde : Fin 3 → PowerSeries ℤ_[7] := fun j => henselRootPSTilde 3 fA (B3 j) (h0' j) (h1' j)
    (∀ j : Fin 3, PowerSeries.constantCoeff (s j) = 0 ∧ s j = PowerSeries.X * sTilde j) ∧
    (∀ m : ℤ_[7],
      let fAm := Stage2.mapV 3 (evalPS (7 * m) (dvd_mul_right 7 m)) fA
      let fAmQ := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) fAm
      let g0Q := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) g0
      Stage2.mulV 3 3 fAm w1 =
        Stage2.mulV 3 3 q0 (w1 + ∑ r : Fin k, evalPS (7 * m) (dvd_mul_right 7 m) (α r) • c r) ∧
      Stage2.mapV 3 PadicInt.toZMod fAm = Stage2.mapV 3 PadicInt.toZMod q0 ∧
      ∃ hfAmQ : fAmQ ≠ 0,
        R_eff ≤ Stage2.divHom 3 fAmQ hfAmQ ∧
        R_eff ≤ Stage2.divHom 3 g0Q hg0_ne ∧
        Stage2.divFuncRaw
            (Stage2.toFuncFieldUnit 3 fAmQ hfAmQ / Stage2.toFuncFieldUnit 3 g0Q hg0_ne) =
          (Stage2.divHom 3 fAmQ hfAmQ - R_eff) - (Stage2.divHom 3 g0Q hg0_ne - R_eff) ∧
        ∀ j : Fin 3,
          let mB := m * evalPS (7 * m) (dvd_mul_right 7 m) (sTilde j)
          Stage2.evalV 3 fAm (diskParam (B3 j) mB).1 (diskParam (B3 j) mB).2.1 (diskParam (B3 j) mB).2.2 = 0 ∧
          (∀ m' : ℤ_[7],
            Stage2.evalV 3 fAm (diskParam (B3 j) m').1 (diskParam (B3 j) m').2.1 (diskParam (B3 j) m').2.2 = 0 →
            m' = mB) ∧
          Stage2.divHom 3 fAmQ hfAmQ (Stage2.ptPlace (diskParamPt (B3 j) mB)) = 1) :=
  v3_moving_family q0 w1 g0 b c hrel cg0 cg hg0 α hα hq0_mod7 hg0_ne R_eff
    (fun _ => hq0_R)
    (fun r => mem_homSpace_of_mulV_disjoint (hrel r) (mapV_Q7_ne_zero_of_toZMod_ne_zero hq0_mod7)
      hw1_ne hq0_R hw1_disj)
    B3 hB3_van hB3_simp

end BdmtvSplitCartan13.Stage4
