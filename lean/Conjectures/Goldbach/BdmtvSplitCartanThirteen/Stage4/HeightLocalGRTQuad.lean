import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.Divisors
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.FiniteFields
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskSeries
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.PadicIntegrals
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindDiff
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalBaseChange
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalShift
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalDecomp
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalGRTLau
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalGRTInf

-- SPDX-License-Identifier: Apache-2.0

section MergedPart0

/-!
# Stage 4 Local Height GRT: `qInfY` Algebra and Rational Global Residue Theorem

1. `qInfY(y) = Q(-y - 1, y, 1)` algebra, Bézout coprimality, and `AInfQ7.trace` residue identity.
2. Laurent expansions `ratFuncExpandAt`, `ratFuncExpandQInf`, and global fraction-decomposition residue
   theorem `ratFunc_global_residue_zero`.
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical

/-! ## Section 1: `qInfY(y)` Algebra and `AInfQ7.trace` Formula -/

/-- The quartic `qInfY(y) = Q(-y - 1, y, 1) = -2*y^4 - 4*y^3 - 8*y^2 - 15*y - 4` over `ℚ_[7]`. -/
noncomputable def qInfY : Polynomial ℚ_[7] :=
  Polynomial.C (-2) * Polynomial.X ^ 4 + Polynomial.C (-4) * Polynomial.X ^ 3 +
  Polynomial.C (-8) * Polynomial.X ^ 2 + Polynomial.C (-15) * Polynomial.X + Polynomial.C (-4)

theorem qInfY_coeff (n : ℕ) :
    qInfY.coeff n =
      match n with
      | 0 => -4
      | 1 => -15
      | 2 => -8
      | 3 => -4
      | 4 => -2
      | _ => 0 := by
  unfold qInfY
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  match n with
  | 0 | 1 | 2 | 3 | 4 => norm_num
  | n + 5 => simp

theorem qInfY_natDegree : qInfY.natDegree = 4 := by
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [qInfY_coeff]
    match n with
    | 0 | 1 | 2 | 3 | 4 => omega
    | _ + 5 => rfl
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [qInfY_coeff]; norm_num

theorem qInfY_ne_zero : qInfY ≠ 0 := by
  intro h0
  have h4 := congrArg (fun p : Polynomial ℚ_[7] => p.coeff 4) h0
  rw [qInfY_coeff, Polynomial.coeff_zero] at h4; norm_num at h4

theorem qInfY_leadingCoeff : qInfY.leadingCoeff = -2 := by
  rw [Polynomial.leadingCoeff, qInfY_natDegree, qInfY_coeff]; rfl

/-- `qInfY` has no roots in `ℚ_[7]` (checked mod 7 on `ℤ_[7]` and via leading term `-2` outside `ℤ_[7]`). -/
theorem qInfY_eval_ne_zero (y0 : ℚ_[7]) : qInfY.eval y0 ≠ 0 := by
  have heval : qInfY.eval y0 = -2 * y0 ^ 4 - 4 * y0 ^ 3 - 8 * y0 ^ 2 - 15 * y0 - 4 := by
    simp [qInfY]; ring
  rw [heval]
  by_cases hle : ‖y0‖ ≤ 1
  · let yZ : ℤ_[7] := ⟨y0, hle⟩
    intro h0
    have hz : (-2 * yZ ^ 4 - 4 * yZ ^ 3 - 8 * yZ ^ 2 - 15 * yZ - 4 : ℤ_[7]) = 0 := by
      apply PadicInt.coe_inj.mp
      push_cast [yZ]
      exact h0
    have hm := congrArg PadicInt.toZMod hz
    simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero] at hm
    have hall : ∀ r : ZMod 7, -2 * r ^ 4 - 4 * r ^ 3 - 8 * r ^ 2 - 15 * r - 4 ≠ 0 := by decide
    exact hall (PadicInt.toZMod yZ) hm
  · push Not at hle
    have hy0_ne : y0 ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hle; linarith
    have hinv_lt : ‖y0⁻¹‖ < 1 := by
      rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hle
    let wZ : ℤ_[7] := ⟨y0⁻¹, le_of_lt hinv_lt⟩
    have hw0 : PadicInt.toZMod wZ = 0 := by
      by_contra hne
      have h1 := congrArg norm (mul_invOfToZModNeZero wZ hne)
      rw [norm_mul, norm_one] at h1
      have hu_le : ‖invOfToZModNeZero wZ hne‖ ≤ 1 := PadicInt.norm_le_one _
      have hw_lt : ‖wZ‖ < 1 := hinv_lt
      nlinarith [norm_nonneg (invOfToZModNeZero wZ hne), norm_nonneg wZ]
    intro h0
    have hdiv : (-2 * y0 ^ 4 - 4 * y0 ^ 3 - 8 * y0 ^ 2 - 15 * y0 - 4) * y0⁻¹ ^ 4 = 0 := by
      rw [h0, zero_mul]
    have hrew : (-2 * y0 ^ 4 - 4 * y0 ^ 3 - 8 * y0 ^ 2 - 15 * y0 - 4) * y0⁻¹ ^ 4 =
        -2 - 4 * y0⁻¹ - 8 * (y0⁻¹) ^ 2 - 15 * (y0⁻¹) ^ 3 - 4 * (y0⁻¹) ^ 4 := by
      field_simp [hy0_ne]
    rw [hrew] at hdiv
    have hz : (-2 - 4 * wZ - 8 * wZ ^ 2 - 15 * wZ ^ 3 - 4 * wZ ^ 4 : ℤ_[7]) = 0 := by
      apply PadicInt.coe_inj.mp
      push_cast [wZ]
      exact hdiv
    have hm := congrArg PadicInt.toZMod hz
    simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero, hw0,
      zero_pow (by omega : 2 ≠ 0), zero_pow (by omega : 3 ≠ 0), zero_pow (by omega : 4 ≠ 0),
      mul_zero, sub_zero] at hm
    exact (by decide : (-2 : ZMod 7) ≠ 0) hm

theorem isCoprime_qInfY_X_sub_C (y0 : ℚ_[7]) :
    IsCoprime qInfY (Polynomial.X - Polynomial.C y0) := by
  have hne : qInfY.eval y0 ≠ 0 := qInfY_eval_ne_zero y0
  refine ⟨Polynomial.C (qInfY.eval y0)⁻¹,
    -(Polynomial.C (qInfY.eval y0)⁻¹ * (qInfY /ₘ (Polynomial.X - Polynomial.C y0))), ?_⟩
  have hdiv := Polynomial.modByMonic_add_div qInfY (Polynomial.X - Polynomial.C y0)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv
  have h1 : Polynomial.C (qInfY.eval y0) =
      qInfY - (Polynomial.X - Polynomial.C y0) * (qInfY /ₘ (Polynomial.X - Polynomial.C y0)) := by
    linear_combination hdiv
  calc Polynomial.C (qInfY.eval y0)⁻¹ * qInfY +
        -(Polynomial.C (qInfY.eval y0)⁻¹ * (qInfY /ₘ (Polynomial.X - Polynomial.C y0))) *
          (Polynomial.X - Polynomial.C y0)
      = Polynomial.C (qInfY.eval y0)⁻¹ *
          (qInfY - (Polynomial.X - Polynomial.C y0) * (qInfY /ₘ (Polynomial.X - Polynomial.C y0))) := by ring
    _ = Polynomial.C (qInfY.eval y0)⁻¹ * Polynomial.C (qInfY.eval y0) := by rw [← h1]
    _ = Polynomial.C ((qInfY.eval y0)⁻¹ * qInfY.eval y0) := (map_mul Polynomial.C _ _).symm
    _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]

/-- Explicit Bézout witness for `IsCoprime qInfY qInfY'`. -/
noncomputable def qInfY_uBez : Polynomial ℚ_[7] :=
  Polynomial.C (29728 / 330747) * Polynomial.X ^ 2 +
  Polynomial.C (32608 / 330747) * Polynomial.X + Polynomial.C (20184 / 110249)

noncomputable def qInfY_vBez : Polynomial ℚ_[7] :=
  Polynomial.C (-7432 / 330747) * Polynomial.X ^ 3 +
  Polynomial.C (-3956 / 110249) * Polynomial.X ^ 2 +
  Polynomial.C (-28504 / 330747) * Polynomial.X + Polynomial.C (-38197 / 330747)

theorem qInfY_deriv_eq :
    Polynomial.derivative qInfY =
      Polynomial.C (-8) * Polynomial.X ^ 3 + Polynomial.C (-12) * Polynomial.X ^ 2 +
      Polynomial.C (-16) * Polynomial.X + Polynomial.C (-15) := by
  unfold qInfY
  simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
    Polynomial.derivative_X, Polynomial.derivative_C, Nat.cast_ofNat]
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one]
  match n with
  | 0 | 1 | 2 | 3 => norm_num
  | n + 4 => simp

theorem qInfY_bezout : qInfY_uBez * qInfY + qInfY_vBez * Polynomial.derivative qInfY = 1 := by
  have h330 : (330747 : ℚ_[7]) ≠ 0 := by norm_num
  have hmul : Polynomial.C (330747 : ℚ_[7]) * (qInfY_uBez * qInfY + qInfY_vBez * Polynomial.derivative qInfY) =
      Polynomial.C (330747 : ℚ_[7]) * 1 := by
    rw [qInfY_deriv_eq, mul_one]
    unfold qInfY_uBez qInfY_vBez qInfY
    have hC1 : Polynomial.C (330747 : ℚ_[7]) * Polynomial.C (29728 / 330747 : ℚ_[7]) = 29728 := by
      rw [← map_mul]; norm_num; exact map_ofNat Polynomial.C 29728
    have hC2 : Polynomial.C (330747 : ℚ_[7]) * Polynomial.C (32608 / 330747 : ℚ_[7]) = 32608 := by
      rw [← map_mul]; norm_num; exact map_ofNat Polynomial.C 32608
    have hC3 : Polynomial.C (330747 : ℚ_[7]) * Polynomial.C (20184 / 110249 : ℚ_[7]) = 60552 := by
      rw [← map_mul]; norm_num; exact map_ofNat Polynomial.C 60552
    have hC4 : Polynomial.C (330747 : ℚ_[7]) * Polynomial.C (-7432 / 330747 : ℚ_[7]) = -7432 := by
      rw [← map_mul]; norm_num; exact map_ofNat Polynomial.C 7432
    have hC5 : Polynomial.C (330747 : ℚ_[7]) * Polynomial.C (-3956 / 110249 : ℚ_[7]) = -11868 := by
      rw [← map_mul]; norm_num; exact map_ofNat Polynomial.C 11868
    have hC6 : Polynomial.C (330747 : ℚ_[7]) * Polynomial.C (-28504 / 330747 : ℚ_[7]) = -28504 := by
      rw [← map_mul]; norm_num; exact map_ofNat Polynomial.C 28504
    have hC7 : Polynomial.C (330747 : ℚ_[7]) * Polynomial.C (-38197 / 330747 : ℚ_[7]) = -38197 := by
      rw [← map_mul]; norm_num; exact map_ofNat Polynomial.C 38197
    simp only [map_neg, map_ofNat] at hC1 hC2 hC3 hC4 hC5 hC6 hC7 ⊢
    have hU : (330747 : Polynomial ℚ_[7]) *
        (Polynomial.C (29728 / 330747) * Polynomial.X ^ 2 +
         Polynomial.C (32608 / 330747) * Polynomial.X + Polynomial.C (20184 / 110249)) =
        29728 * Polynomial.X ^ 2 + 32608 * Polynomial.X + 60552 := by
      simp only [mul_add, ← mul_assoc, hC1, hC2, hC3]
    have hV : (330747 : Polynomial ℚ_[7]) *
        (Polynomial.C (-7432 / 330747) * Polynomial.X ^ 3 +
         Polynomial.C (-3956 / 110249) * Polynomial.X ^ 2 +
         Polynomial.C (-28504 / 330747) * Polynomial.X + Polynomial.C (-38197 / 330747)) =
        -7432 * Polynomial.X ^ 3 + -11868 * Polynomial.X ^ 2 + -28504 * Polynomial.X + -38197 := by
      simp only [mul_add, ← mul_assoc, hC4, hC5, hC6, hC7]
    rw [mul_add, ← mul_assoc, hU, ← mul_assoc, hV]
    ring
  have hCinv : Polynomial.C (330747 : ℚ_[7])⁻¹ * Polynomial.C (330747 : ℚ_[7]) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ h330, map_one]
  have h1 := congrArg (Polynomial.C (330747 : ℚ_[7])⁻¹ * ·) hmul
  rw [← mul_assoc, ← mul_assoc, hCinv, one_mul, one_mul] at h1
  exact h1

theorem isCoprime_qInfY_deriv : IsCoprime qInfY (Polynomial.derivative qInfY) :=
  ⟨qInfY_uBez, qInfY_vBez, qInfY_bezout⟩

/-- The root `yInf0 = (-1 - α)⁻¹` of `qInfY` in `AInfQ7`, and the inverse of `qInfY'(yInf0)`. -/
noncomputable def yInf0 : AInfQ7 := ⟨-7 / 2, -5, -3 / 2, 2⟩
noncomputable def xInf0 : AInfQ7 := ⟨5 / 2, 5, 3 / 2, -2⟩
noncomputable def invQInfYp0 : AInfQ7 := ⟨23861 / 330747, 19462 / 330747, 1160 / 330747, -9536 / 330747⟩

theorem yInf0_mul_z0 : yInf0 * (-1 - AInfQ7.alpha) = 1 := by
  apply AInfQ7.ext <;>
    simp [yInf0, AInfQ7.alpha, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3] <;>
    norm_num

theorem xInf0_add_yInf0_add_one : xInf0 + yInf0 + 1 = 0 := by
  apply AInfQ7.ext <;> simp [xInf0, yInf0] <;> norm_num

theorem xInf0_eq_alpha_mul_yInf0 : xInf0 = AInfQ7.alpha * yInf0 := by
  apply AInfQ7.ext <;>
    simp [xInf0, yInf0, AInfQ7.alpha, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3] <;>
    norm_num

theorem yInf0_sub_ofQ7_ne_zero (y0 : ℚ_[7]) : yInf0 - AInfQ7.ofQ7 y0 ≠ 0 := by
  intro h0
  have h1 := congrArg AInfQ7.c1 h0
  simp [yInf0, AInfQ7.ofQ7] at h1

theorem eval_qInfY_yInf0 : qInfY.eval₂ ofQ7AInfHom yInf0 = 0 := by
  have hof : ∀ q : ℚ_[7], ofQ7AInfHom q = AInfQ7.ofQ7 q := fun _ => rfl
  unfold qInfY
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, hof]
  apply AInfQ7.ext <;>
    simp [AInfQ7.ofQ7, yInf0, pow_succ, pow_zero,
      AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3] <;>
    norm_num

theorem invQInfYp0_mul :
    (Polynomial.derivative qInfY).eval₂ ofQ7AInfHom yInf0 * invQInfYp0 = 1 := by
  have hof : ∀ q : ℚ_[7], ofQ7AInfHom q = AInfQ7.ofQ7 q := fun _ => rfl
  rw [qInfY_deriv_eq]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, hof]
  apply AInfQ7.ext <;>
    simp [AInfQ7.ofQ7, yInf0, invQInfYp0, pow_succ, pow_zero,
      AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3] <;>
    norm_num

/-- Exact Euler trace formula on `AInfQ7`: `trace(A(yInf0) / qInfY'(yInf0)) = -(1/2) * A.coeff 3`
for every polynomial `A` of degree `< 4`. -/
theorem trace_eval_div_qInfYp (A : Polynomial ℚ_[7]) (hdeg : A.natDegree < 4) :
    AInfQ7.trace (A.eval₂ ofQ7AInfHom yInf0 * invQInfYp0) = -(1 / 2 : ℚ_[7]) * A.coeff 3 := by
  have hA : A = Polynomial.C (A.coeff 0) + Polynomial.C (A.coeff 1) * Polynomial.X +
      Polynomial.C (A.coeff 2) * Polynomial.X ^ 2 + Polynomial.C (A.coeff 3) * Polynomial.X ^ 3 := by
    ext n
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    match n with
    | 0 | 1 | 2 | 3 => simp
    | n + 4 =>
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        show 1 ≠ n + 4 by omega, show n + 4 ≠ 2 by omega, show n + 4 ≠ 3 by omega,
        mul_zero, add_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have ht0 : AInfQ7.trace invQInfYp0 = 0 := by
    simp [AInfQ7.trace, invQInfYp0]; norm_num
  have ht1 : AInfQ7.trace (yInf0 * invQInfYp0) = 0 := by
    simp [AInfQ7.trace, yInf0, invQInfYp0, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
    norm_num
  have ht2 : AInfQ7.trace (yInf0 ^ 2 * invQInfYp0) = 0 := by
    simp [AInfQ7.trace, yInf0, invQInfYp0, sq, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
    norm_num
  have ht3 : AInfQ7.trace (yInf0 ^ 3 * invQInfYp0) = -(1 / 2 : ℚ_[7]) := by
    simp [AInfQ7.trace, yInf0, invQInfYp0, pow_succ, pow_zero,
      AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
    norm_num
  have hof_mul : ∀ (q : ℚ_[7]) (z : AInfQ7), AInfQ7.ofQ7 q * z = AInfQ7.scale q z := fun q z => by
    apply AInfQ7.ext <;>
      simp [AInfQ7.ofQ7, AInfQ7.scale, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
  conv_lhs => rw [hA]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, add_mul, mul_assoc]
  change AInfQ7.trace (AInfQ7.ofQ7 (A.coeff 0) * invQInfYp0 +
      AInfQ7.ofQ7 (A.coeff 1) * (yInf0 * invQInfYp0) +
      AInfQ7.ofQ7 (A.coeff 2) * (yInf0 ^ 2 * invQInfYp0) +
      AInfQ7.ofQ7 (A.coeff 3) * (yInf0 ^ 3 * invQInfYp0)) = _
  simp only [hof_mul, AInfQ7.trace_add, AInfQ7.trace_scale, ht0, ht1, ht2, ht3]
  ring

/-- Polynomial identity `Q(x, y, 1) - qInfY(y) = (x + y + 1) * (x^2 - x*y^2 - x*y - 4*x + 2*y^3 + 2*y^2 + 7*y + 5)`. -/
theorem qfPoly_sub_qInfY_factor {R : Type*} [CommRing R] (x y : R) :
    qfPoly x y 1 - (-2 * y ^ 4 - 4 * y ^ 3 - 8 * y ^ 2 - 15 * y - 4) =
      (x + y + 1) * (x ^ 2 - x * y ^ 2 - x * y - 4 * x + 2 * y ^ 3 + 2 * y ^ 2 + 7 * y + 5) := by
  unfold qfPoly; ring

theorem qInfY_in_affRing_eq :
    AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) qInfY =
      -(Stage2.affX ℚ_[7] + Stage2.affY ℚ_[7] + 1) *
        ((Stage2.affX ℚ_[7]) ^ 2 - Stage2.affX ℚ_[7] * (Stage2.affY ℚ_[7]) ^ 2 -
          Stage2.affX ℚ_[7] * Stage2.affY ℚ_[7] - 4 * Stage2.affX ℚ_[7] +
          2 * (Stage2.affY ℚ_[7]) ^ 3 + 2 * (Stage2.affY ℚ_[7]) ^ 2 +
          7 * Stage2.affY ℚ_[7] + 5) := by
  have h1 := qfPoly_sub_qInfY_factor (Stage2.affX ℚ_[7]) (Stage2.affY ℚ_[7])
  rw [Stage2.qfPoly_affX_affY ℚ_[7], zero_sub] at h1
  have hq : AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) qInfY =
      -2 * (Stage2.affY ℚ_[7]) ^ 4 - 4 * (Stage2.affY ℚ_[7]) ^ 3 - 8 * (Stage2.affY ℚ_[7]) ^ 2 -
      15 * Stage2.affY ℚ_[7] - 4 := by
    unfold qInfY
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat]
    have hX : AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) Polynomial.X = Stage2.affY ℚ_[7] := rfl
    simp only [hX]; ring
  rw [hq]
  linear_combination -h1

/-! ## Section 2: Laurent Expansions and Global Partial-Fraction Residue Theorem -/

private lemma laurentDeriv_single_eq {K : Type*} [Field K] (k : ℤ) (a : K) :
    laurentDeriv (HahnSeries.single k a) = HahnSeries.single (k - 1) ((k : K) * a) := by
  ext n
  change ((n + 1 : ℤ) : K) * (HahnSeries.single k a).coeff (n + 1) = (HahnSeries.single (k - 1) ((k : K) * a)).coeff n
  simp only [HahnSeries.coeff_single]
  by_cases h : n = k - 1
  · subst h; simp only [sub_add_cancel, ↓reduceIte]
  · have h2 : n + 1 ≠ k := by omega
    simp only [h, h2, ↓reduceIte, mul_zero]

private lemma polyExpandAt_injective (y0 : ℚ_[7]) :
    Function.Injective
      (Polynomial.eval₂RingHom (HahnSeries.C (Γ := ℤ)) (HahnSeries.C y0 + HahnSeries.single (1 : ℤ) 1)) := by
  let yL : LaurentSeries ℚ_[7] := HahnSeries.C y0 + HahnSeries.single (1 : ℤ) 1
  have hy_not_const : ∀ c : ℚ_[7], yL ≠ HahnSeries.C c := fun c hc => by
    have h1 := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff 1) hc
    simp [yL, HahnSeries.C_apply] at h1
  rw [injective_iff_map_eq_zero]
  intro p hp; by_contra hne
  exact laurent_trans_of_not_const yL hy_not_const p hne hp

/-- Laurent expansion `RatFunc ℚ_[7] →+* LaurentSeries ℚ_[7]` at a finite point `y0 ∈ ℚ_[7]`
(`Y ↦ y0 + T`). -/
noncomputable def ratFuncExpandAt (y0 : ℚ_[7]) : RatFunc ℚ_[7] →+* LaurentSeries ℚ_[7] :=
  IsFractionRing.lift (polyExpandAt_injective y0)

theorem ratFuncExpandAt_algebraMap (y0 : ℚ_[7]) (p : Polynomial ℚ_[7]) :
    ratFuncExpandAt y0 (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) p) =
      Polynomial.eval₂ (HahnSeries.C (Γ := ℤ)) (HahnSeries.C y0 + HahnSeries.single (1 : ℤ) 1) p :=
  IsFractionRing.lift_algebraMap (polyExpandAt_injective y0) p

theorem ratFuncExpandAt_X (y0 : ℚ_[7]) :
    ratFuncExpandAt y0 (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Polynomial.X) =
      HahnSeries.C y0 + HahnSeries.single (1 : ℤ) 1 := by
  rw [ratFuncExpandAt_algebraMap, Polynomial.eval₂_X]

theorem ratFuncExpandAt_C (y0 c : ℚ_[7]) :
    ratFuncExpandAt y0 (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C c)) =
      HahnSeries.C c := by
  rw [ratFuncExpandAt_algebraMap, Polynomial.eval₂_C]

theorem ratFuncExpandAt_poly_eq_ofPS (y0 : ℚ_[7]) (p : Polynomial ℚ_[7]) :
    ratFuncExpandAt y0 (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) p) =
      HahnSeries.ofPowerSeries ℤ ℚ_[7]
        (Polynomial.eval₂ PowerSeries.C (PowerSeries.C y0 + PowerSeries.X) p) := by
  rw [ratFuncExpandAt_algebraMap, Polynomial.hom_eval₂]
  have hc : (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp PowerSeries.C = HahnSeries.C (Γ := ℤ) :=
    RingHom.ext fun c => ofPS_C c
  rw [hc, map_add, ofPS_C, HahnSeries.ofPowerSeries_X]

theorem ratFuncExpandAt_laurentDeriv (y0 : ℚ_[7]) (p : Polynomial ℚ_[7]) :
    laurentDeriv (ratFuncExpandAt y0 (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) p)) =
      ratFuncExpandAt y0 (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.derivative p)) := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 => rw [map_add, map_add, map_add, map_add, map_add, laurentDeriv_add, ih1, ih2]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    simp only [map_mul, map_pow, map_natCast, ratFuncExpandAt_C, ratFuncExpandAt_X,
      laurentDeriv_mul, laurentDeriv_C, zero_mul, zero_add, laurentDeriv_pow,
      laurentDeriv_add, laurentDeriv_single_eq, Int.cast_one, sub_self,
      HahnSeries.single_zero_one, mul_one]

private lemma polyExpandQInf_injective :
    Function.Injective
      (Polynomial.eval₂RingHom ((HahnSeries.C (Γ := ℤ)).comp ofQ7AInfHom)
        (HahnSeries.C yInf0 + HahnSeries.single (1 : ℤ) 1)) := by
  let yL : LaurentSeries AInfQ7 := HahnSeries.C yInf0 + HahnSeries.single (1 : ℤ) 1
  have hy_not_const : ∀ c : AInfQ7, yL ≠ HahnSeries.C c := fun c hc => by
    have h1 := congrArg (fun s : LaurentSeries AInfQ7 => s.coeff 1) hc
    simp [yL, HahnSeries.C_apply] at h1
  rw [injective_iff_map_eq_zero]
  intro p hp; by_contra hne
  have hmap : p.map ofQ7AInfHom ≠ 0 := by
    intro h0; apply hne; ext k
    have hk := congrArg (fun q : Polynomial AInfQ7 => q.coeff k) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
    exact congrArg AInfQ7.c0 hk
  have hpe : Polynomial.eval₂ (HahnSeries.C (Γ := ℤ)) yL (p.map ofQ7AInfHom) = 0 := by
    rw [Polynomial.eval₂_map]; exact hp
  exact laurent_trans_of_not_const yL hy_not_const (p.map ofQ7AInfHom) hmap hpe

/-- Laurent expansion `RatFunc ℚ_[7] →+* LaurentSeries AInfQ7` at `qInfY(y) = 0` (`Y ↦ yInf0 + T`). -/
noncomputable def ratFuncExpandQInf : RatFunc ℚ_[7] →+* LaurentSeries AInfQ7 :=
  IsFractionRing.lift polyExpandQInf_injective

theorem ratFuncExpandQInf_algebraMap (p : Polynomial ℚ_[7]) :
    ratFuncExpandQInf (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) p) =
      Polynomial.eval₂ ((HahnSeries.C (Γ := ℤ)).comp ofQ7AInfHom)
        (HahnSeries.C yInf0 + HahnSeries.single (1 : ℤ) 1) p :=
  IsFractionRing.lift_algebraMap polyExpandQInf_injective p

theorem ratFuncExpandQInf_X :
    ratFuncExpandQInf (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Polynomial.X) =
      HahnSeries.C yInf0 + HahnSeries.single (1 : ℤ) 1 := by
  rw [ratFuncExpandQInf_algebraMap, Polynomial.eval₂_X]

theorem ratFuncExpandQInf_C (c : ℚ_[7]) :
    ratFuncExpandQInf (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C c)) =
      HahnSeries.C (AInfQ7.ofQ7 c) := by
  rw [ratFuncExpandQInf_algebraMap, Polynomial.eval₂_C]; rfl

theorem ratFuncExpandQInf_poly_eq_ofPS (p : Polynomial ℚ_[7]) :
    ratFuncExpandQInf (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) p) =
      HahnSeries.ofPowerSeries ℤ AInfQ7
        (Polynomial.eval₂ (PowerSeries.C.comp ofQ7AInfHom) (PowerSeries.C yInf0 + PowerSeries.X) p) := by
  rw [ratFuncExpandQInf_algebraMap, Polynomial.hom_eval₂]
  have hc : (HahnSeries.ofPowerSeries ℤ AInfQ7).comp (PowerSeries.C.comp ofQ7AInfHom) =
      (HahnSeries.C (Γ := ℤ)).comp ofQ7AInfHom :=
    RingHom.ext fun c => ofPS_C (ofQ7AInfHom c)
  rw [hc, map_add, ofPS_C, HahnSeries.ofPowerSeries_X]

theorem ratFuncExpandQInf_laurentDeriv (p : Polynomial ℚ_[7]) :
    laurentDeriv (ratFuncExpandQInf (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) p)) =
      ratFuncExpandQInf (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.derivative p)) := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 => rw [map_add, map_add, map_add, map_add, map_add, laurentDeriv_add, ih1, ih2]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    simp only [map_mul, map_pow, map_natCast, ratFuncExpandQInf_C, ratFuncExpandQInf_X,
      laurentDeriv_mul, laurentDeriv_C, zero_mul, zero_add, laurentDeriv_pow,
      laurentDeriv_add, laurentDeriv_single_eq, Int.cast_one, sub_self,
      HahnSeries.single_zero_one, mul_one]

/-- On `ratFuncToLaurent` (`Y ↦ t⁻¹`), `d/dy(p)` satisfies `laurentDeriv (p(t⁻¹)) = -t⁻² * p'(t⁻¹)`. -/
theorem ratFuncToLaurent_laurentDeriv (p : Polynomial ℚ_[7]) :
    laurentDeriv (Stage2.ratFuncToLaurent ℚ_[7] (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) p)) =
      -(HahnSeries.single (-2 : ℤ) 1) *
        Stage2.ratFuncToLaurent ℚ_[7] (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.derivative p)) := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 =>
    rw [map_add, map_add, map_add, map_add, map_add, laurentDeriv_add, ih1, ih2]; ring
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    have hC : ∀ c : ℚ_[7], Stage2.ratFuncToLaurent ℚ_[7]
        (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C c)) = HahnSeries.C c := fun c => by
      rw [Stage2.ratFuncToLaurent_algebraMap]; simp [Stage2.polyToLaurentInfty]
    have hX : Stage2.ratFuncToLaurent ℚ_[7]
        (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Polynomial.X) = HahnSeries.single (-1 : ℤ) 1 := by
      rw [Stage2.ratFuncToLaurent_algebraMap]; simp [Stage2.polyToLaurentInfty, Stage2.laurentTInv]
    simp only [map_mul, map_pow, map_natCast, hC, hX,
      laurentDeriv_mul, laurentDeriv_C, zero_mul, zero_add, laurentDeriv_pow, laurentDeriv_single_eq]
    have h1 : HahnSeries.single (-1 - 1 : ℤ) (((-1 : ℤ) : ℚ_[7]) * 1) = -HahnSeries.single (-2 : ℤ) 1 := by
      ext k; simp only [HahnSeries.coeff_neg, HahnSeries.coeff_single, show (-1 - 1 : ℤ) = -2 by omega]
      split_ifs <;> norm_num
    rw [h1]; ring

/-- Quotient-rule derivative in `RatFunc ℚ_[7]` has vanishing residue at infinity, at `qInfY = 0`,
and at every finite `y0 ∈ ℚ_[7]`. -/
private lemma rf_quot_deriv_residues (p q : Polynomial ℚ_[7]) (hq : q ≠ 0) :
    let R : RatFunc ℚ_[7] :=
      (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.derivative p * q - p * Polynomial.derivative q)) /
      (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) q) ^ 2
    (Stage2.ratFuncToLaurent ℚ_[7] R).coeff 1 = 0 ∧
    (ratFuncExpandQInf R).coeff (-1) = 0 ∧
    ∀ y0 : ℚ_[7], (ratFuncExpandAt y0 R).coeff (-1) = 0 := by
  intro R
  have hq_rf : algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) q ≠ 0 := fun h0 =>
    hq ((IsFractionRing.injective (Polynomial ℚ_[7]) (RatFunc ℚ_[7])) (h0.trans (map_zero _).symm))
  refine ⟨?_, ?_, ?_⟩
  · have hqL : Stage2.ratFuncToLaurent ℚ_[7] (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) q) ≠ 0 :=
      fun h0 => hq_rf ((Stage2.ratFuncToLaurent ℚ_[7]).injective (h0.trans (map_zero _).symm))
    have hder : laurentDeriv (Stage2.ratFuncToLaurent ℚ_[7]
          (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) p /
           algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) q)) =
        -(HahnSeries.single (-2 : ℤ) 1) * Stage2.ratFuncToLaurent ℚ_[7] R := by
      dsimp only [R]
      simp only [map_div₀, map_sub, map_mul, map_pow,
        laurentDeriv_div _ hqL, ratFuncToLaurent_laurentDeriv]
      ring
    let s2 : LaurentSeries ℚ_[7] := HahnSeries.single (2 : ℤ) 1
    let sm2 : LaurentSeries ℚ_[7] := HahnSeries.single (-2 : ℤ) 1
    have hinv2 : (-s2) * (-sm2) = 1 := by
      calc (-s2) * (-sm2) = s2 * sm2 := by ring
        _ = 1 := by dsimp only [s2, sm2]; rw [HahnSeries.single_mul_single]; simp [HahnSeries.single_zero_one]
    have hR_eq : Stage2.ratFuncToLaurent ℚ_[7] R =
        -(s2 * laurentDeriv (Stage2.ratFuncToLaurent ℚ_[7]
            (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) p /
             algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) q))) := by
      calc Stage2.ratFuncToLaurent ℚ_[7] R
          = (-s2) * (-sm2) * Stage2.ratFuncToLaurent ℚ_[7] R := by rw [hinv2, one_mul]
        _ = (-s2) * ((-sm2) * Stage2.ratFuncToLaurent ℚ_[7] R) := mul_assoc _ _ _
        _ = (-s2) * laurentDeriv (Stage2.ratFuncToLaurent ℚ_[7]
              (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) p /
               algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) q)) := by rw [hder]
        _ = _ := by ring
    rw [hR_eq, HahnSeries.coeff_neg]; dsimp only [s2]
    rw [HahnSeries.coeff_single_mul, one_mul,
      show (1 : ℤ) - 2 = -1 by omega, laurentDeriv_coeff_neg_one, neg_zero]
  · have hqL : ratFuncExpandQInf (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) q) ≠ 0 :=
      fun h0 => hq_rf (ratFuncExpandQInf.injective (h0.trans (map_zero _).symm))
    have hR_eq : ratFuncExpandQInf R =
        laurentDeriv (ratFuncExpandQInf
          (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) p /
           algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) q)) := by
      dsimp only [R]
      simp only [map_div₀, map_sub, map_mul, map_pow,
        laurentDeriv_div _ hqL, ratFuncExpandQInf_laurentDeriv]
    rw [hR_eq, laurentDeriv_coeff_neg_one]
  · intro y0
    have hqL : ratFuncExpandAt y0 (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) q) ≠ 0 :=
      fun h0 => hq_rf ((ratFuncExpandAt y0).injective (h0.trans (map_zero _).symm))
    have hR_eq : ratFuncExpandAt y0 R =
        laurentDeriv (ratFuncExpandAt y0
          (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) p /
           algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) q)) := by
      dsimp only [R]
      simp only [map_div₀, map_sub, map_mul, map_pow,
        laurentDeriv_div _ hqL, ratFuncExpandAt_laurentDeriv]
    rw [hR_eq, laurentDeriv_coeff_neg_one]

/-- Global residue sum of a `RatFunc ℚ_[7]` over `S_y`, `qInfY`, and `∞`. -/
noncomputable def ratGlobalResSum (S_y : Finset ℚ_[7]) (R : RatFunc ℚ_[7]) : ℚ_[7] :=
  (Stage2.ratFuncToLaurent ℚ_[7] R).coeff 1 -
  AInfQ7.trace ((ratFuncExpandQInf R).coeff (-1)) -
  ∑ y0 ∈ S_y, (ratFuncExpandAt y0 R).coeff (-1)

theorem ratGlobalResSum_add (S_y : Finset ℚ_[7]) (R1 R2 : RatFunc ℚ_[7]) :
    ratGlobalResSum S_y (R1 + R2) = ratGlobalResSum S_y R1 + ratGlobalResSum S_y R2 := by
  simp only [ratGlobalResSum, map_add, HahnSeries.coeff_add, AInfQ7.trace_add, Finset.sum_add_distrib]
  ring

theorem ratGlobalResSum_zero (S_y : Finset ℚ_[7]) : ratGlobalResSum S_y 0 = 0 := by
  simp [ratGlobalResSum, AInfQ7.trace_zero]

theorem ratGlobalResSum_poly (S_y : Finset ℚ_[7]) (P : Polynomial ℚ_[7]) :
    ratGlobalResSum S_y (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) P) = 0 := by
  unfold ratGlobalResSum
  have hinf : (Stage2.ratFuncToLaurent ℚ_[7] (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) P)).coeff 1 = 0 := by
    rw [Stage2.ratFuncToLaurent_algebraMap, Stage2.polyToLaurentInfty_coeff]; simp
  have hq : (ratFuncExpandQInf (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) P)).coeff (-1) = 0 := by
    rw [ratFuncExpandQInf_poly_eq_ofPS]; exact ofPS_coeff_neg _ (by omega)
  have hfin : ∀ y0 ∈ S_y, (ratFuncExpandAt y0 (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) P)).coeff (-1) = 0 :=
    fun y0 _ => by rw [ratFuncExpandAt_poly_eq_ofPS]; exact ofPS_coeff_neg _ (by omega)
  rw [hinf, hq, AInfQ7.trace_zero, Finset.sum_eq_zero hfin]; ring

private lemma ratGlobalResSum_single_linear (S_y : Finset ℚ_[7]) (y0 : ℚ_[7]) (hy0 : y0 ∈ S_y)
    (P : Polynomial ℚ_[7]) (M : ℕ) :
    ratGlobalResSum S_y
      (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) P /
        algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) ((Polynomial.X - Polynomial.C y0) ^ M)) = 0 := by
  induction M generalizing P with
  | zero => simp only [pow_zero, map_one, div_one]; exact ratGlobalResSum_poly S_y P
  | succ k ih =>
    let Q := P /ₘ (Polynomial.X - Polynomial.C y0)
    let c := P.eval y0
    have hP : P = Polynomial.C c + (Polynomial.X - Polynomial.C y0) * Q := by
      have hdiv := Polynomial.modByMonic_add_div P (Polynomial.X - Polynomial.C y0)
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv
      exact hdiv.symm
    have hlin_ne : algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.X - Polynomial.C y0) ≠ 0 :=
      fun h0 => (Polynomial.monic_X_sub_C y0).ne_zero
        ((IsFractionRing.injective (Polynomial ℚ_[7]) (RatFunc ℚ_[7])) (h0.trans (map_zero _).symm))
    have hsplit : algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) P /
          algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) ((Polynomial.X - Polynomial.C y0) ^ (k + 1)) =
        algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C c) /
          algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) ((Polynomial.X - Polynomial.C y0) ^ (k + 1)) +
        algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Q /
          algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) ((Polynomial.X - Polynomial.C y0) ^ k) := by
      conv_lhs => rw [hP]
      simp only [map_add, map_mul, map_pow, pow_succ]
      field_simp [hlin_ne]
    rw [hsplit, ratGlobalResSum_add, ih Q, add_zero]
    cases k with
    | zero =>
      rw [pow_one]
      unfold ratGlobalResSum
      have hinf : (Stage2.ratFuncToLaurent ℚ_[7]
            (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C c) /
             algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.X - Polynomial.C y0))).coeff 1 = c := by
        rw [map_div₀, Stage2.ratFuncToLaurent_algebraMap, Stage2.ratFuncToLaurent_algebraMap]
        have hnum : Stage2.polyToLaurentInfty ℚ_[7] (Polynomial.C c) = HahnSeries.C c := by
          simp [Stage2.polyToLaurentInfty]
        have hden : Stage2.polyToLaurentInfty ℚ_[7] (Polynomial.X - Polynomial.C y0) =
            HahnSeries.single (-1 : ℤ) 1 *
              HahnSeries.ofPowerSeries ℤ ℚ_[7] (1 - PowerSeries.C y0 * PowerSeries.X) := by
          have hL : Stage2.polyToLaurentInfty ℚ_[7] (Polynomial.X - Polynomial.C y0) =
              HahnSeries.single (-1 : ℤ) 1 - HahnSeries.C y0 := by
            rw [map_sub]; simp [Stage2.polyToLaurentInfty, Stage2.laurentTInv]
          rw [hL, map_sub, map_one (HahnSeries.ofPowerSeries ℤ ℚ_[7]), map_mul, ofPS_C,
            HahnSeries.ofPowerSeries_X, mul_sub, mul_one,
            mul_left_comm (HahnSeries.single (-1 : ℤ) 1) (HahnSeries.C y0),
            HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one, mul_one]
        rw [hnum, hden]
        have hu : IsUnit (1 - PowerSeries.C y0 * PowerSeries.X : PowerSeries ℚ_[7]) := by
          rw [PowerSeries.isUnit_iff_constantCoeff]; simp
        let uInv : PowerSeries ℚ_[7] := hu.unit⁻¹.1
        have hu_mul : (1 - PowerSeries.C y0 * PowerSeries.X) * uInv = 1 := hu.mul_val_inv
        have huInv0 : PowerSeries.coeff 0 uInv = 1 := by
          have h0 := congrArg (PowerSeries.coeff 0) hu_mul
          rw [ps_coeff_mul_eq_sum] at h0; simpa [PowerSeries.coeff_one] using h0
        have hdiv_eq : HahnSeries.C c / (HahnSeries.single (-1 : ℤ) 1 *
              HahnSeries.ofPowerSeries ℤ ℚ_[7] (1 - PowerSeries.C y0 * PowerSeries.X)) =
            HahnSeries.single (1 : ℤ) 1 * HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.C c * uInv) := by
          have hs_ne : HahnSeries.single (-1 : ℤ) (1 : ℚ_[7]) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
          have huL_mul : HahnSeries.ofPowerSeries ℤ ℚ_[7] (1 - PowerSeries.C y0 * PowerSeries.X) *
              HahnSeries.ofPowerSeries ℤ ℚ_[7] uInv = 1 := by rw [← map_mul, hu_mul, map_one]
          have huL_ne : HahnSeries.ofPowerSeries ℤ ℚ_[7] (1 - PowerSeries.C y0 * PowerSeries.X) ≠ 0 :=
            fun h0 => by rw [h0, zero_mul] at huL_mul; exact zero_ne_one huL_mul
          rw [div_eq_iff (mul_ne_zero hs_ne huL_ne), map_mul, ofPS_C]
          calc HahnSeries.C c
              = HahnSeries.C c * (HahnSeries.single (1 : ℤ) 1 * HahnSeries.single (-1 : ℤ) 1) *
                  (HahnSeries.ofPowerSeries ℤ ℚ_[7] (1 - PowerSeries.C y0 * PowerSeries.X) *
                    HahnSeries.ofPowerSeries ℤ ℚ_[7] uInv) := by
                rw [HahnSeries.single_mul_single, huL_mul]; simp [HahnSeries.single_zero_one]
            _ = _ := by ring
        rw [hdiv_eq, HahnSeries.coeff_single_mul, one_mul, sub_self, ofPS_coeff_zero,
          PowerSeries.coeff_C_mul, huInv0, mul_one]
      have hq : (ratFuncExpandQInf
            (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C c) /
             algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.X - Polynomial.C y0))).coeff (-1) = 0 := by
        rw [map_div₀, ratFuncExpandQInf_C, ratFuncExpandQInf_poly_eq_ofPS]
        let f : PowerSeries AInfQ7 := Polynomial.eval₂ (PowerSeries.C.comp ofQ7AInfHom)
          (PowerSeries.C yInf0 + PowerSeries.X) (Polynomial.X - Polynomial.C y0)
        have hf0 : PowerSeries.constantCoeff f ≠ 0 := by
          simp only [f, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C,
            RingHom.comp_apply, map_sub, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
          exact yInf0_sub_ofQ7_ne_zero y0
        have hu : IsUnit f := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hf0)
        have hdiv : HahnSeries.C (AInfQ7.ofQ7 c) / HahnSeries.ofPowerSeries ℤ AInfQ7 f =
            HahnSeries.ofPowerSeries ℤ AInfQ7 (PowerSeries.C (AInfQ7.ofQ7 c) * hu.unit⁻¹.1) := by
          have hmul : HahnSeries.ofPowerSeries ℤ AInfQ7 f * HahnSeries.ofPowerSeries ℤ AInfQ7 hu.unit⁻¹.1 = 1 := by
            rw [← map_mul, hu.mul_val_inv, map_one]
          have hf_ne : HahnSeries.ofPowerSeries ℤ AInfQ7 f ≠ 0 := fun h0 => by
            rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
          rw [div_eq_iff hf_ne, map_mul, ofPS_C, mul_assoc, mul_comm (HahnSeries.ofPowerSeries ℤ AInfQ7 hu.unit⁻¹.1),
            hmul, mul_one]
        rw [hdiv]; exact ofPS_coeff_neg _ (by omega)
      have hfin : ∑ y1 ∈ S_y, (ratFuncExpandAt y1
            (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C c) /
             algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.X - Polynomial.C y0))).coeff (-1) = c := by
        rw [Finset.sum_eq_single y0]
        · rw [map_div₀, ratFuncExpandAt_C]
          simp only [map_sub, ratFuncExpandAt_X, ratFuncExpandAt_C, add_sub_cancel_left]
          have hinv : HahnSeries.C c / HahnSeries.single (1 : ℤ) (1 : ℚ_[7]) =
              HahnSeries.single (-1 : ℤ) c := by
            rw [div_eq_iff (HahnSeries.single_ne_zero one_ne_zero), HahnSeries.single_mul_single,
              neg_add_cancel, mul_one, HahnSeries.C_apply]
          rw [hinv, HahnSeries.coeff_single_same]
        · intro y1 _ hy1
          rw [map_div₀, ratFuncExpandAt_C, ratFuncExpandAt_poly_eq_ofPS]
          let f : PowerSeries ℚ_[7] := Polynomial.eval₂ PowerSeries.C (PowerSeries.C y1 + PowerSeries.X)
            (Polynomial.X - Polynomial.C y0)
          have hf0 : PowerSeries.constantCoeff f ≠ 0 := by
            simp only [f, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C,
              map_sub, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
            exact sub_ne_zero.mpr hy1
          have hu : IsUnit f := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hf0)
          have hdiv : HahnSeries.C c / HahnSeries.ofPowerSeries ℤ ℚ_[7] f =
              HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.C c * hu.unit⁻¹.1) := by
            have hmul : HahnSeries.ofPowerSeries ℤ ℚ_[7] f * HahnSeries.ofPowerSeries ℤ ℚ_[7] hu.unit⁻¹.1 = 1 := by
              rw [← map_mul, hu.mul_val_inv, map_one]
            have hf_ne : HahnSeries.ofPowerSeries ℤ ℚ_[7] f ≠ 0 := fun h0 => by
              rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
            rw [div_eq_iff hf_ne, map_mul, ofPS_C, mul_assoc, mul_comm (HahnSeries.ofPowerSeries ℤ ℚ_[7] hu.unit⁻¹.1),
              hmul, mul_one]
          rw [hdiv]; exact ofPS_coeff_neg _ (by omega)
        · intro h; exact absurd hy0 h
      rw [hinf, hq, AInfQ7.trace_zero, hfin]; ring
    | succ m =>
      let q : Polynomial ℚ_[7] := (Polynomial.X - Polynomial.C y0) ^ (m + 1)
      let p : Polynomial ℚ_[7] := Polynomial.C (-c / ((m + 1 : ℕ) : ℚ_[7]))
      have hq_ne : q ≠ 0 := pow_ne_zero _ (Polynomial.monic_X_sub_C y0).ne_zero
      have hder_eq : algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C c) /
            algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) ((Polynomial.X - Polynomial.C y0) ^ (m + 1 + 1)) =
          algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.derivative p * q - p * Polynomial.derivative q) /
            (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) q) ^ 2 := by
        have hdp : Polynomial.derivative p = 0 := Polynomial.derivative_C
        have hdq : Polynomial.derivative q =
            Polynomial.C ((m + 1 : ℕ) : ℚ_[7]) * (Polynomial.X - Polynomial.C y0) ^ m := by
          dsimp only [q]
          rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
            Polynomial.derivative_C, sub_zero, mul_one, Nat.add_sub_cancel, map_natCast]
        rw [hdp, zero_mul, zero_sub, hdq]
        have hm1 : ((m + 1 : ℕ) : ℚ_[7]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hnum : -(p * (Polynomial.C ((m + 1 : ℕ) : ℚ_[7]) * (Polynomial.X - Polynomial.C y0) ^ m)) =
            Polynomial.C c * (Polynomial.X - Polynomial.C y0) ^ m := by
          dsimp only [p]
          rw [← mul_assoc, ← Polynomial.C_mul, neg_div, neg_mul, div_mul_cancel₀ _ hm1, map_neg, neg_mul, neg_neg]
        rw [hnum]
        dsimp only [q]
        simp only [map_mul, map_pow]
        field_simp [hlin_ne]
        ring
      rw [hder_eq]
      rcases rf_quot_deriv_residues p q hq_ne with ⟨h1, h2, h3⟩
      unfold ratGlobalResSum
      rw [h1, h2, AInfQ7.trace_zero, Finset.sum_eq_zero fun y1 _ => h3 y1]; ring

private lemma ratGlobalResSum_qInfY_pow (S_y : Finset ℚ_[7]) (P : Polynomial ℚ_[7]) (M : ℕ) :
    ratGlobalResSum S_y
      (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) P /
        algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (qInfY ^ M)) = 0 := by
  induction M generalizing P with
  | zero => simp only [pow_zero, map_one, div_one]; exact ratGlobalResSum_poly S_y P
  | succ k ih =>
    have hq_rf : algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) qInfY ≠ 0 := fun h0 =>
      qInfY_ne_zero ((IsFractionRing.injective (Polynomial ℚ_[7]) (RatFunc ℚ_[7])) (h0.trans (map_zero _).symm))
    cases k with
    | zero =>
      rw [pow_one]
      let A := P % qInfY
      let Q := P / qInfY
      have hP : P = qInfY * Q + A := (EuclideanDomain.div_add_mod P qInfY).symm
      have hsplit : algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) P /
            algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) qInfY =
          algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Q +
          algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) A /
            algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) qInfY := by
        conv_lhs => rw [hP]
        simp only [map_add, map_mul]; field_simp [hq_rf]
      rw [hsplit, ratGlobalResSum_add, ratGlobalResSum_poly, zero_add]
      have hdegA : A.natDegree < 4 := by
        by_cases hA0 : A = 0
        · simp [hA0]
        · have hlt := Polynomial.degree_mod_lt P qInfY_ne_zero
          rw [Polynomial.degree_eq_natDegree hA0, Polynomial.degree_eq_natDegree qInfY_ne_zero,
            qInfY_natDegree] at hlt
          exact WithBot.coe_lt_coe.mp hlt
      unfold ratGlobalResSum
      have hfin : ∀ y0 ∈ S_y, (ratFuncExpandAt y0
            (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) A /
             algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) qInfY)).coeff (-1) = 0 := fun y0 _ => by
        rw [map_div₀, ratFuncExpandAt_poly_eq_ofPS, ratFuncExpandAt_poly_eq_ofPS]
        let f : PowerSeries ℚ_[7] := Polynomial.eval₂ PowerSeries.C (PowerSeries.C y0 + PowerSeries.X) qInfY
        have hf0 : PowerSeries.constantCoeff f ≠ 0 := by
          have h1 : PowerSeries.constantCoeff f = qInfY.eval y0 := by
            rw [Polynomial.hom_eval₂]
            simp only [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
            change Polynomial.eval₂ (RingHom.id ℚ_[7]) y0 qInfY = qInfY.eval y0
            exact Polynomial.eval₂_id
          rw [h1]; exact qInfY_eval_ne_zero y0
        have hu : IsUnit f := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hf0)
        have hdiv : HahnSeries.ofPowerSeries ℤ ℚ_[7]
              (Polynomial.eval₂ PowerSeries.C (PowerSeries.C y0 + PowerSeries.X) A) /
            HahnSeries.ofPowerSeries ℤ ℚ_[7] f =
            HahnSeries.ofPowerSeries ℤ ℚ_[7]
              (Polynomial.eval₂ PowerSeries.C (PowerSeries.C y0 + PowerSeries.X) A * hu.unit⁻¹.1) := by
          have hmul : HahnSeries.ofPowerSeries ℤ ℚ_[7] f * HahnSeries.ofPowerSeries ℤ ℚ_[7] hu.unit⁻¹.1 = 1 := by
            rw [← map_mul, hu.mul_val_inv, map_one]
          have hf_ne : HahnSeries.ofPowerSeries ℤ ℚ_[7] f ≠ 0 := fun h0 => by
            rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
          rw [div_eq_iff hf_ne, map_mul, mul_assoc, mul_comm (HahnSeries.ofPowerSeries ℤ ℚ_[7] hu.unit⁻¹.1),
            hmul, mul_one]
        rw [hdiv]; exact ofPS_coeff_neg _ (by omega)
      have hinf : (Stage2.ratFuncToLaurent ℚ_[7]
            (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) A /
             algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) qInfY)).coeff 1 = -(1 / 2 : ℚ_[7]) * A.coeff 3 := by
        rw [map_div₀, Stage2.ratFuncToLaurent_algebraMap, Stage2.ratFuncToLaurent_algebraMap]
        let qPS : PowerSeries ℚ_[7] :=
          PowerSeries.C (-2) + PowerSeries.C (-4) * PowerSeries.X + PowerSeries.C (-8) * PowerSeries.X ^ 2 +
          PowerSeries.C (-15) * PowerSeries.X ^ 3 + PowerSeries.C (-4) * PowerSeries.X ^ 4
        let aPS : PowerSeries ℚ_[7] :=
          PowerSeries.C (A.coeff 3) + PowerSeries.C (A.coeff 2) * PowerSeries.X +
          PowerSeries.C (A.coeff 1) * PowerSeries.X ^ 2 + PowerSeries.C (A.coeff 0) * PowerSeries.X ^ 3
        have hA_eq : A = Polynomial.C (A.coeff 0) + Polynomial.C (A.coeff 1) * Polynomial.X +
            Polynomial.C (A.coeff 2) * Polynomial.X ^ 2 + Polynomial.C (A.coeff 3) * Polynomial.X ^ 3 := by
          ext n
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C]
          match n with
          | 0 | 1 | 2 | 3 => simp
          | n + 4 =>
            simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
              show 1 ≠ n + 4 by omega, show n + 4 ≠ 2 by omega, show n + 4 ≠ 3 by omega,
              mul_zero, add_zero]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hpC : ∀ c : ℚ_[7], Stage2.polyToLaurentInfty ℚ_[7] (Polynomial.C c) = HahnSeries.C c := fun c => by
          simp [Stage2.polyToLaurentInfty]
        have hpX : Stage2.polyToLaurentInfty ℚ_[7] Polynomial.X = HahnSeries.single (-1 : ℤ) 1 := by
          simp [Stage2.polyToLaurentInfty, Stage2.laurentTInv]
        have hsm : ∀ (a b : ℤ) (c : ℚ_[7]),
            HahnSeries.single a (1 : ℚ_[7]) * (HahnSeries.C c * HahnSeries.single b 1) =
              HahnSeries.C c * HahnSeries.single (a + b) 1 := fun a b c => by
          rw [mul_left_comm, HahnSeries.single_mul_single, mul_one]
        have hqL : Stage2.polyToLaurentInfty ℚ_[7] qInfY =
            HahnSeries.single (-4 : ℤ) 1 * HahnSeries.ofPowerSeries ℤ ℚ_[7] qPS := by
          unfold qInfY qPS
          simp only [map_add, map_mul, map_pow, hpC, hpX, ofPS_C, HahnSeries.ofPowerSeries_X,
            HahnSeries.single_pow, mul_add, hsm, one_pow, nsmul_eq_mul, mul_one]
          norm_num only; rw [HahnSeries.single_zero_one]; ring
        have haL : Stage2.polyToLaurentInfty ℚ_[7] A =
            HahnSeries.single (-3 : ℤ) 1 * HahnSeries.ofPowerSeries ℤ ℚ_[7] aPS := by
          conv_lhs => rw [hA_eq]
          unfold aPS
          simp only [map_add, map_mul, map_pow, hpC, hpX, ofPS_C, HahnSeries.ofPowerSeries_X,
            HahnSeries.single_pow, mul_add, hsm, one_pow, nsmul_eq_mul, mul_one]
          norm_num only; rw [HahnSeries.single_zero_one]; ring
        have hqPS0 : PowerSeries.constantCoeff qPS = -2 := by simp [qPS]
        have hqU : IsUnit qPS := by
          rw [PowerSeries.isUnit_iff_constantCoeff, hqPS0, isUnit_iff_ne_zero]; norm_num
        let qInv : PowerSeries ℚ_[7] := hqU.unit⁻¹.1
        have hqInv_mul : qPS * qInv = 1 := hqU.mul_val_inv
        have hqInv0 : PowerSeries.coeff 0 qInv = -(1 / 2 : ℚ_[7]) := by
          have h0 := congrArg PowerSeries.constantCoeff hqInv_mul
          rw [map_mul, map_one, hqPS0, ← PowerSeries.coeff_zero_eq_constantCoeff] at h0
          linear_combination -(1 / 2 : ℚ_[7]) * h0
        have hdiv : Stage2.polyToLaurentInfty ℚ_[7] A / Stage2.polyToLaurentInfty ℚ_[7] qInfY =
            HahnSeries.single (1 : ℤ) 1 * HahnSeries.ofPowerSeries ℤ ℚ_[7] (aPS * qInv) := by
          rw [haL, hqL]
          have hqL_mul : HahnSeries.ofPowerSeries ℤ ℚ_[7] qPS * HahnSeries.ofPowerSeries ℤ ℚ_[7] qInv = 1 := by
            rw [← map_mul, hqInv_mul, map_one]
          have hqL_ne : HahnSeries.ofPowerSeries ℤ ℚ_[7] qPS ≠ 0 := fun h0 => by
            rw [h0, zero_mul] at hqL_mul; exact zero_ne_one hqL_mul
          have hs_ne : HahnSeries.single (-4 : ℤ) (1 : ℚ_[7]) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
          rw [div_eq_iff (mul_ne_zero hs_ne hqL_ne), map_mul]
          calc HahnSeries.single (-3 : ℤ) 1 * HahnSeries.ofPowerSeries ℤ ℚ_[7] aPS
              = (HahnSeries.single (1 : ℤ) 1 * HahnSeries.single (-4 : ℤ) 1) *
                  HahnSeries.ofPowerSeries ℤ ℚ_[7] aPS *
                  (HahnSeries.ofPowerSeries ℤ ℚ_[7] qPS * HahnSeries.ofPowerSeries ℤ ℚ_[7] qInv) := by
                rw [HahnSeries.single_mul_single, hqL_mul]; simp
            _ = _ := by ring
        have haPS0 : PowerSeries.constantCoeff aPS = A.coeff 3 := by simp [aPS]
        rw [hdiv, HahnSeries.coeff_single_mul, one_mul, sub_self, ofPS_coeff_zero,
          PowerSeries.coeff_zero_eq_constantCoeff, map_mul, haPS0,
          ← PowerSeries.coeff_zero_eq_constantCoeff, hqInv0]
        ring
      have hqres : AInfQ7.trace ((ratFuncExpandQInf
            (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) A /
             algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) qInfY)).coeff (-1)) =
          -(1 / 2 : ℚ_[7]) * A.coeff 3 := by
        rw [map_div₀, ratFuncExpandQInf_poly_eq_ofPS, ratFuncExpandQInf_poly_eq_ofPS]
        let qP : PowerSeries AInfQ7 := Polynomial.eval₂ (PowerSeries.C.comp ofQ7AInfHom)
          (PowerSeries.C yInf0 + PowerSeries.X) qInfY
        let aP : PowerSeries AInfQ7 := Polynomial.eval₂ (PowerSeries.C.comp ofQ7AInfHom)
          (PowerSeries.C yInf0 + PowerSeries.X) A
        have hconst_comp : PowerSeries.constantCoeff.comp (PowerSeries.C.comp ofQ7AInfHom) = ofQ7AInfHom :=
          RingHom.ext fun c => by simp
        have hqP0 : PowerSeries.coeff 0 qP = 0 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.hom_eval₂, hconst_comp]
          simp only [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
          exact eval_qInfY_yInf0
        have hqP1 : PowerSeries.coeff 1 qP = (Polynomial.derivative qInfY).eval₂ ofQ7AInfHom yInf0 := by
          have hd := congrArg (PowerSeries.coeff 0) (show psDeriv qP =
              Polynomial.eval₂ (PowerSeries.C.comp ofQ7AInfHom) (PowerSeries.C yInf0 + PowerSeries.X)
                (Polynomial.derivative qInfY) by
            apply ofPS_injective
            rw [← laurentDeriv_ofPS, ← ratFuncExpandQInf_poly_eq_ofPS,
              ratFuncExpandQInf_laurentDeriv, ratFuncExpandQInf_poly_eq_ofPS])
          rw [coeff_psDeriv, Nat.cast_one, one_mul, PowerSeries.coeff_zero_eq_constantCoeff,
            Polynomial.hom_eval₂, hconst_comp] at hd
          simpa only [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero] using hd
        let q1 : PowerSeries AInfQ7 := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) qP
        have hqP_eq : qP = PowerSeries.X * q1 := by
          apply PowerSeries.ext; intro n
          cases n with
          | zero => simp [hqP0]
          | succ m => simp [q1, PowerSeries.coeff_succ_X_mul]
        have hq1_0 : PowerSeries.constantCoeff q1 = (Polynomial.derivative qInfY).eval₂ ofQ7AInfHom yInf0 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [q1, hqP1]
        have hq1_u : IsUnit q1 := by
          rw [PowerSeries.isUnit_iff_constantCoeff, hq1_0, isUnit_iff_ne_zero]
          intro h0; have := invQInfYp0_mul; rw [h0, zero_mul] at this; exact zero_ne_one this
        let q1Inv : PowerSeries AInfQ7 := hq1_u.unit⁻¹.1
        have hq1Inv_mul : q1 * q1Inv = 1 := hq1_u.mul_val_inv
        have hq1Inv0 : PowerSeries.coeff 0 q1Inv = invQInfYp0 := by
          have h0 := congrArg PowerSeries.constantCoeff hq1Inv_mul
          rw [map_mul, map_one, hq1_0, ← PowerSeries.coeff_zero_eq_constantCoeff] at h0
          calc PowerSeries.coeff 0 q1Inv
              = 1 * PowerSeries.coeff 0 q1Inv := (one_mul _).symm
            _ = (invQInfYp0 * (Polynomial.derivative qInfY).eval₂ ofQ7AInfHom yInf0) *
                  PowerSeries.coeff 0 q1Inv := by rw [mul_comm invQInfYp0, invQInfYp0_mul]
            _ = invQInfYp0 * ((Polynomial.derivative qInfY).eval₂ ofQ7AInfHom yInf0 *
                  PowerSeries.coeff 0 q1Inv) := mul_assoc _ _ _
            _ = invQInfYp0 := by rw [h0, mul_one]
        have hdiv : HahnSeries.ofPowerSeries ℤ AInfQ7 aP / HahnSeries.ofPowerSeries ℤ AInfQ7 qP =
            HahnSeries.single (-1 : ℤ) 1 * HahnSeries.ofPowerSeries ℤ AInfQ7 (aP * q1Inv) := by
          rw [hqP_eq, map_mul, HahnSeries.ofPowerSeries_X]
          have hq1L_mul : HahnSeries.ofPowerSeries ℤ AInfQ7 q1 * HahnSeries.ofPowerSeries ℤ AInfQ7 q1Inv = 1 := by
            rw [← map_mul, hq1Inv_mul, map_one]
          have hq1L_ne : HahnSeries.ofPowerSeries ℤ AInfQ7 q1 ≠ 0 := fun h0 => by
            rw [h0, zero_mul] at hq1L_mul; exact zero_ne_one hq1L_mul
          have hs_ne : HahnSeries.single (1 : ℤ) (1 : AInfQ7) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
          rw [div_eq_iff (mul_ne_zero hs_ne hq1L_ne), map_mul]
          calc HahnSeries.ofPowerSeries ℤ AInfQ7 aP
              = (HahnSeries.single (-1 : ℤ) 1 * HahnSeries.single (1 : ℤ) 1) *
                  HahnSeries.ofPowerSeries ℤ AInfQ7 aP *
                  (HahnSeries.ofPowerSeries ℤ AInfQ7 q1 * HahnSeries.ofPowerSeries ℤ AInfQ7 q1Inv) := by
                rw [HahnSeries.single_mul_single, hq1L_mul]; simp [HahnSeries.single_zero_one]
            _ = _ := by ring
        have haP0 : PowerSeries.constantCoeff aP = A.eval₂ ofQ7AInfHom yInf0 := by
          rw [Polynomial.hom_eval₂, hconst_comp]
          simp only [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
        rw [hdiv, HahnSeries.coeff_single_mul, one_mul, sub_self, ofPS_coeff_zero,
          PowerSeries.coeff_zero_eq_constantCoeff, map_mul, haP0,
          ← PowerSeries.coeff_zero_eq_constantCoeff, hq1Inv0]
        exact trace_eval_div_qInfYp A hdegA
      rw [hinf, hqres, Finset.sum_eq_zero hfin]; ring
    | succ m =>
      let Q1 : Polynomial ℚ_[7] := P * qInfY_uBez
      let Q2 : Polynomial ℚ_[7] := P * qInfY_vBez
      have hP_bez : P = Q1 * qInfY + Q2 * Polynomial.derivative qInfY := by
        have h := congrArg (P * ·) qInfY_bezout
        rw [mul_one, mul_add] at h
        simpa [Q1, Q2, mul_assoc] using h.symm
      let q : Polynomial ℚ_[7] := qInfY ^ (m + 1)
      let p : Polynomial ℚ_[7] := Polynomial.C (-((m + 1 : ℕ) : ℚ_[7])⁻¹) * Q2
      have hq_ne : q ≠ 0 := pow_ne_zero _ qInfY_ne_zero
      have hm1 : ((m + 1 : ℕ) : ℚ_[7]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      let P' : Polynomial ℚ_[7] := Q1 + Polynomial.C (((m + 1 : ℕ) : ℚ_[7])⁻¹) * Polynomial.derivative Q2
      have hsplit : algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) P /
            algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (qInfY ^ (m + 1 + 1)) =
          algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.derivative p * q - p * Polynomial.derivative q) /
            (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) q) ^ 2 +
          algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) P' /
            algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (qInfY ^ (m + 1)) := by
        have hdp : Polynomial.derivative p = Polynomial.C (-((m + 1 : ℕ) : ℚ_[7])⁻¹) * Polynomial.derivative Q2 :=
          Polynomial.derivative_C_mul _ _
        have hdq : Polynomial.derivative q =
            Polynomial.C ((m + 1 : ℕ) : ℚ_[7]) * qInfY ^ m * Polynomial.derivative qInfY := by
          dsimp only [q]
          rw [Polynomial.derivative_pow, Nat.add_sub_cancel, map_natCast]
        rw [hdp, hdq]
        have hnum_poly : (Polynomial.C (-((m + 1 : ℕ) : ℚ_[7])⁻¹) * Polynomial.derivative Q2) * (qInfY ^ (m + 1)) -
            (Polynomial.C (-((m + 1 : ℕ) : ℚ_[7])⁻¹) * Q2) *
              (Polynomial.C ((m + 1 : ℕ) : ℚ_[7]) * qInfY ^ m * Polynomial.derivative qInfY) +
            P' * qInfY ^ (m + 1) = P * qInfY ^ m := by
          have hcm : Polynomial.C (-((m + 1 : ℕ) : ℚ_[7])⁻¹) * Polynomial.C ((m + 1 : ℕ) : ℚ_[7]) = -1 := by
            rw [← Polynomial.C_mul, neg_mul, inv_mul_cancel₀ hm1, map_neg, map_one]
          have hcm2 : Polynomial.C (-((m + 1 : ℕ) : ℚ_[7])⁻¹) + Polynomial.C (((m + 1 : ℕ) : ℚ_[7])⁻¹) = 0 := by
            rw [← map_add, neg_add_cancel, map_zero]
          dsimp only [P']
          calc (Polynomial.C (-((m + 1 : ℕ) : ℚ_[7])⁻¹) * Polynomial.derivative Q2) * qInfY ^ (m + 1) -
                (Polynomial.C (-((m + 1 : ℕ) : ℚ_[7])⁻¹) * Q2) *
                  (Polynomial.C ((m + 1 : ℕ) : ℚ_[7]) * qInfY ^ m * Polynomial.derivative qInfY) +
                (Q1 + Polynomial.C (((m + 1 : ℕ) : ℚ_[7])⁻¹) * Polynomial.derivative Q2) * qInfY ^ (m + 1)
              = (Polynomial.C (-((m + 1 : ℕ) : ℚ_[7])⁻¹) + Polynomial.C (((m + 1 : ℕ) : ℚ_[7])⁻¹)) *
                  Polynomial.derivative Q2 * qInfY ^ (m + 1) -
                (Polynomial.C (-((m + 1 : ℕ) : ℚ_[7])⁻¹) * Polynomial.C ((m + 1 : ℕ) : ℚ_[7])) *
                  Q2 * Polynomial.derivative qInfY * qInfY ^ m +
                Q1 * qInfY * qInfY ^ m := by rw [pow_succ]; ring
            _ = (Q1 * qInfY + Q2 * Polynomial.derivative qInfY) * qInfY ^ m := by
                rw [hcm, hcm2]; ring
            _ = P * qInfY ^ m := by rw [← hP_bez]
        have hmap := congrArg (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7])) hnum_poly
        dsimp only [q, p]
        simp only [map_add, map_sub, map_mul, map_pow] at hmap ⊢
        field_simp [hq_rf]
        set x := algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) qInfY
        have hx1 : x ^ (m + 1) = x ^ m * x := pow_succ x m
        have hx2 : x ^ (m + 1 + 1) = x ^ m * x ^ 2 := by rw [pow_succ, pow_succ]; ring
        rw [hx1] at hmap ⊢
        rw [hx2, one_div]
        linear_combination -(x ^ m * x ^ 2 * hmap)
      rw [hsplit, ratGlobalResSum_add, ih P', add_zero]
      rcases rf_quot_deriv_residues p q hq_ne with ⟨h1, h2, h3⟩
      unfold ratGlobalResSum
      rw [h1, h2, AInfQ7.trace_zero, Finset.sum_eq_zero fun y1 _ => h3 y1]; ring

/-- **Global Partial-Fraction Residue Theorem on `RatFunc ℚ_[7]`**:
For any rational function `R` whose denominator divides `qInfY ^ M_inf * ∏ y0 ∈ S_y, (X - C y0)^M`,
`(ratFuncToLaurent R).coeff 1 - AInfQ7.trace ((ratFuncExpandQInf R).coeff (-1)) - ∑ y0 ∈ S_y, (ratFuncExpandAt y0 R).coeff (-1) = 0`. -/
theorem ratFunc_global_residue_zero (S_y : Finset ℚ_[7]) (M_inf M : ℕ) (R : RatFunc ℚ_[7])
    (hden : ∃ P : Polynomial ℚ_[7],
      R = algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) P /
          (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (qInfY ^ M_inf) *
           ∏ y0 ∈ S_y, algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) ((Polynomial.X - Polynomial.C y0) ^ M))) :
    (Stage2.ratFuncToLaurent ℚ_[7] R).coeff 1 -
      AInfQ7.trace ((ratFuncExpandQInf R).coeff (-1)) -
      ∑ y0 ∈ S_y, (ratFuncExpandAt y0 R).coeff (-1) = 0 := by
  change ratGlobalResSum S_y R = 0
  rcases hden with ⟨P, rfl⟩
  let D_fin : Polynomial ℚ_[7] := ∏ y0 ∈ S_y, (Polynomial.X - Polynomial.C y0) ^ M
  have hcop_inf : IsCoprime (qInfY ^ M_inf) D_fin :=
    IsCoprime.pow_left (IsCoprime.prod_right fun y0 _ =>
      IsCoprime.pow_right (isCoprime_qInfY_X_sub_C y0))
  rcases hcop_inf with ⟨u, v, huv⟩
  have hq_ne : algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (qInfY ^ M_inf) ≠ 0 := fun h0 =>
    pow_ne_zero M_inf qInfY_ne_zero
      ((IsFractionRing.injective (Polynomial ℚ_[7]) (RatFunc ℚ_[7])) (h0.trans (map_zero _).symm))
  have hD_ne : algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) D_fin ≠ 0 := fun h0 =>
    (Finset.prod_ne_zero_iff.mpr fun y0 _ => pow_ne_zero M (Polynomial.monic_X_sub_C y0).ne_zero)
      ((IsFractionRing.injective (Polynomial ℚ_[7]) (RatFunc ℚ_[7])) (h0.trans (map_zero _).symm))
  have hsplit1 : algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) P /
        (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (qInfY ^ M_inf) *
         ∏ y0 ∈ S_y, algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) ((Polynomial.X - Polynomial.C y0) ^ M)) =
      algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (P * v) /
        algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (qInfY ^ M_inf) +
      algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (P * u) /
        algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) D_fin := by
    have hprod : (∏ y0 ∈ S_y, algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) ((Polynomial.X - Polynomial.C y0) ^ M)) =
        algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) D_fin :=
      (map_prod (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7])) _ _).symm
    rw [hprod]
    have hmap := congrArg (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7])) huv
    simp only [map_add, map_mul, map_one] at hmap ⊢
    field_simp [hq_ne, hD_ne]
    linear_combination (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) P) * hmap.symm
  rw [hsplit1, ratGlobalResSum_add, ratGlobalResSum_qInfY_pow, zero_add]
  suffices hfin_ind : ∀ (T : Finset ℚ_[7]), T ⊆ S_y → ∀ (Q : Polynomial ℚ_[7]),
      ratGlobalResSum S_y
        (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Q /
          algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (∏ y0 ∈ T, (Polynomial.X - Polynomial.C y0) ^ M)) = 0 by
    exact hfin_ind S_y Finset.Subset.rfl (P * u)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ Q; simp only [Finset.prod_empty, map_one, div_one]; exact ratGlobalResSum_poly S_y Q
  | insert y0 T' hy0 ih =>
    intro hsub Q
    rw [Finset.prod_insert hy0]
    have hcop_y : IsCoprime ((Polynomial.X - Polynomial.C y0) ^ M)
        (∏ y1 ∈ T', (Polynomial.X - Polynomial.C y1) ^ M) := by
      refine IsCoprime.pow_left (IsCoprime.prod_right fun y1 hy1 => IsCoprime.pow_right ?_)
      have hne : y0 ≠ y1 := fun h => hy0 (h ▸ hy1)
      refine ⟨Polynomial.C (y1 - y0)⁻¹, Polynomial.C (-(y1 - y0)⁻¹), ?_⟩
      calc Polynomial.C (y1 - y0)⁻¹ * (Polynomial.X - Polynomial.C y0) +
            Polynomial.C (-(y1 - y0)⁻¹) * (Polynomial.X - Polynomial.C y1)
          = Polynomial.C (y1 - y0)⁻¹ * Polynomial.C (y1 - y0) := by
            rw [map_neg, map_sub]; ring
        _ = Polynomial.C ((y1 - y0)⁻¹ * (y1 - y0)) := (map_mul Polynomial.C _ _).symm
        _ = 1 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm), map_one]
    rcases hcop_y with ⟨a, b, hab⟩
    have hy0_ne : algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) ((Polynomial.X - Polynomial.C y0) ^ M) ≠ 0 :=
      fun h0 => pow_ne_zero M (Polynomial.monic_X_sub_C y0).ne_zero
        ((IsFractionRing.injective (Polynomial ℚ_[7]) (RatFunc ℚ_[7])) (h0.trans (map_zero _).symm))
    have hT_ne : algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7])
        (∏ y1 ∈ T', (Polynomial.X - Polynomial.C y1) ^ M) ≠ 0 :=
      fun h0 => (Finset.prod_ne_zero_iff.mpr fun y1 _ =>
        pow_ne_zero M (Polynomial.monic_X_sub_C y1).ne_zero)
        ((IsFractionRing.injective (Polynomial ℚ_[7]) (RatFunc ℚ_[7])) (h0.trans (map_zero _).symm))
    have hsplit2 : algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Q /
          algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7])
            ((Polynomial.X - Polynomial.C y0) ^ M * ∏ y1 ∈ T', (Polynomial.X - Polynomial.C y1) ^ M) =
        algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Q * b) /
          algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) ((Polynomial.X - Polynomial.C y0) ^ M) +
        algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Q * a) /
          algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (∏ y1 ∈ T', (Polynomial.X - Polynomial.C y1) ^ M) := by
      have hmap := congrArg (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7])) hab
      simp only [map_add, map_mul, map_one] at hmap ⊢
      field_simp [hy0_ne, hT_ne]
      linear_combination (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Q) * hmap.symm
    rw [hsplit2, ratGlobalResSum_add,
      ratGlobalResSum_single_linear S_y y0 (hsub (Finset.mem_insert_self y0 T')) (Q * b) M,
      zero_add]
    exact ih (Finset.Subset.trans (Finset.subset_insert y0 T') hsub) (Q * a)

end BdmtvSplitCartan13.Stage4

end MergedPart0

section MergedPart1

/-!
# Stage 4 Local Height GRT: `QuadAlg`, Cubic Trace Splitting, and `L1 = 0` Fiber Matching

1. Explicit 2-component algebra `QuadAlg R b c` (`R[X]/(X^2 + b X + c)`), degree-2 Euler trace
   formula `QuadAlg.euler_trace_div_deriv`, and cubic splitting trace identities
   `trace_cubic_split_three_linear` and `trace_cubic_split_linear_quad`.
2. `L1 = 0` fiber trace matching (`infL1_res_trace_omega` and `infL1_res_trace_eta`).
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical

/-! ## Section 1: Explicit 2-Component Algebra `QuadAlg` and Cubic Trace Splitting -/

/-- Explicit quadratic algebra `R[X] / (X^2 + b * X + c)` with coordinates `(r0, r1)` (`r0 + r1 * X`). -/
structure QuadAlg (R : Type*) (b c : R) where
  r0 : R
  r1 : R

namespace QuadAlg

theorem ext {R : Type*} {b c : R} {x y : QuadAlg R b c}
    (h0 : x.r0 = y.r0) (h1 : x.r1 = y.r1) : x = y := by
  cases x; cases y; congr

section CommRing

variable {R : Type*} [CommRing R] {b c : R}

instance : Zero (QuadAlg R b c) := ⟨⟨0, 0⟩⟩
instance : One (QuadAlg R b c) := ⟨⟨1, 0⟩⟩
instance : Add (QuadAlg R b c) := ⟨fun x y => ⟨x.r0 + y.r0, x.r1 + y.r1⟩⟩
instance : Neg (QuadAlg R b c) := ⟨fun x => ⟨-x.r0, -x.r1⟩⟩
instance : Sub (QuadAlg R b c) := ⟨fun x y => ⟨x.r0 - y.r0, x.r1 - y.r1⟩⟩
instance : Mul (QuadAlg R b c) :=
  ⟨fun x y => ⟨x.r0 * y.r0 - c * x.r1 * y.r1, x.r0 * y.r1 + x.r1 * y.r0 - b * x.r1 * y.r1⟩⟩

@[simp] lemma zero_r0 : (0 : QuadAlg R b c).r0 = 0 := rfl
@[simp] lemma zero_r1 : (0 : QuadAlg R b c).r1 = 0 := rfl
@[simp] lemma one_r0 : (1 : QuadAlg R b c).r0 = 1 := rfl
@[simp] lemma one_r1 : (1 : QuadAlg R b c).r1 = 0 := rfl
@[simp] lemma add_r0 (x y : QuadAlg R b c) : (x + y).r0 = x.r0 + y.r0 := rfl
@[simp] lemma add_r1 (x y : QuadAlg R b c) : (x + y).r1 = x.r1 + y.r1 := rfl
@[simp] lemma neg_r0 (x : QuadAlg R b c) : (-x).r0 = -x.r0 := rfl
@[simp] lemma neg_r1 (x : QuadAlg R b c) : (-x).r1 = -x.r1 := rfl
@[simp] lemma sub_r0 (x y : QuadAlg R b c) : (x - y).r0 = x.r0 - y.r0 := rfl
@[simp] lemma sub_r1 (x y : QuadAlg R b c) : (x - y).r1 = x.r1 - y.r1 := rfl
@[simp] lemma mul_r0 (x y : QuadAlg R b c) : (x * y).r0 = x.r0 * y.r0 - c * x.r1 * y.r1 := rfl
@[simp] lemma mul_r1 (x y : QuadAlg R b c) :
    (x * y).r1 = x.r0 * y.r1 + x.r1 * y.r0 - b * x.r1 * y.r1 := rfl

instance : CommRing (QuadAlg R b c) :=
  { zero_add := fun x => by apply QuadAlg.ext <;> simp, add_zero := fun x => by apply QuadAlg.ext <;> simp,
    nsmul := nsmulRec, add_assoc := fun x y z => by apply QuadAlg.ext <;> simp [add_assoc],
    zsmul := zsmulRec, neg_add_cancel := fun x => by apply QuadAlg.ext <;> simp,
    zero_mul := fun x => by apply QuadAlg.ext <;> simp, add_comm := fun x y => by apply QuadAlg.ext <;> simp [add_comm],
    left_distrib := fun x y z => by apply QuadAlg.ext <;> simp <;> ring,
    right_distrib := fun x y z => by apply QuadAlg.ext <;> simp <;> ring,
    mul_zero := fun x => by apply QuadAlg.ext <;> simp,
    mul_assoc := fun x y z => by apply QuadAlg.ext <;> simp <;> ring,
    one_mul := fun x => by apply QuadAlg.ext <;> simp,
    mul_one := fun x => by apply QuadAlg.ext <;> simp,
    mul_comm := fun x y => by apply QuadAlg.ext <;> simp <;> ring,
    sub_eq_add_neg := fun x y => by apply QuadAlg.ext <;> simp [sub_eq_add_neg] }

@[simp] lemma natCast_r0 (n : ℕ) : (n : QuadAlg R b c).r0 = n := by
  induction n with
  | zero => simp
  | succ k ih => simp [ih]

@[simp] lemma natCast_r1 (n : ℕ) : (n : QuadAlg R b c).r1 = 0 := by
  induction n with
  | zero => simp
  | succ k ih => simp [ih]

@[simp] lemma ofNat_r0 (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : QuadAlg R b c).r0 = OfNat.ofNat n := natCast_r0 n

@[simp] lemma ofNat_r1 (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : QuadAlg R b c).r1 = 0 := natCast_r1 n

def ofScalar : R →+* QuadAlg R b c where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' _ _ := by apply QuadAlg.ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by apply QuadAlg.ext <;> simp

def root : QuadAlg R b c := ⟨0, 1⟩

theorem root_sq : (root : QuadAlg R b c) ^ 2 + ofScalar b * root + ofScalar c = 0 := by
  apply QuadAlg.ext <;> simp [root, ofScalar, sq]

def trace (z : QuadAlg R b c) : R := 2 * z.r0 - b * z.r1

def norm (z : QuadAlg R b c) : R := z.r0 ^ 2 - b * z.r0 * z.r1 + c * z.r1 ^ 2

def conj (z : QuadAlg R b c) : QuadAlg R b c := ⟨z.r0 - b * z.r1, -z.r1⟩

theorem mul_conj (z : QuadAlg R b c) : z * conj z = ofScalar (norm z) := by
  apply QuadAlg.ext <;> simp [conj, norm, ofScalar] <;> ring

theorem isUnit_of_isUnit_norm (z : QuadAlg R b c) (hN : IsUnit (norm z)) : IsUnit z := by
  rcases hN with ⟨u, hu⟩
  refine isUnit_iff_exists_inv.mpr ⟨ofScalar u⁻¹.1 * conj z, ?_⟩
  rw [mul_comm (ofScalar u⁻¹.1), ← mul_assoc, mul_conj, ← map_mul, ← hu, Units.mul_inv, map_one]

/-- Ring homomorphism induced by a ring map `f : R →+* S` on `QuadAlg`. -/
def map {S : Type*} [CommRing S] (f : R →+* S) :
    QuadAlg R b c →+* QuadAlg S (f b) (f c) where
  toFun z := ⟨f z.r0, f z.r1⟩
  map_one' := by apply QuadAlg.ext <;> simp
  map_mul' x y := by apply QuadAlg.ext <;> simp [map_sub, map_add, map_mul]
  map_zero' := by apply QuadAlg.ext <;> simp
  map_add' x y := by apply QuadAlg.ext <;> simp

theorem map_trace {S : Type*} [CommRing S] (f : R →+* S) (z : QuadAlg R b c) :
    (map f z).trace = f z.trace := by
  simp [map, trace, map_sub, map_mul, map_ofNat]

/-- Evaluation homomorphism `QuadAlg R b c →+* R` at a root `α` of `X^2 + b * X + c = 0`. -/
def evalAt (α : R) (hα : α ^ 2 + b * α + c = 0) : QuadAlg R b c →+* R where
  toFun z := z.r0 + z.r1 * α
  map_one' := by simp
  map_mul' x y := by
    change (x.r0 * y.r0 - c * x.r1 * y.r1) + (x.r0 * y.r1 + x.r1 * y.r0 - b * x.r1 * y.r1) * α =
      (x.r0 + x.r1 * α) * (y.r0 + y.r1 * α)
    linear_combination -(x.r1 * y.r1) * hα
  map_zero' := by simp
  map_add' x y := by simp; ring

theorem evalAt_add_evalAt (α1 α2 : R) (h1 : α1 ^ 2 + b * α1 + c = 0)
    (h2 : α2 ^ 2 + b * α2 + c = 0) (hsum : α1 + α2 = -b) (z : QuadAlg R b c) :
    evalAt α1 h1 z + evalAt α2 h2 z = z.trace := by
  simp only [evalAt, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, trace]
  linear_combination z.r1 * hsum

end CommRing

section Field

variable {K : Type*} [Field K] {b c : K}

/-- **Degree-2 Euler Trace Formula**: in `QuadAlg K b c` with `Δ = b^2 - 4*c ≠ 0`,
`2 * root + b` is invertible with `(z * (2 * root + b)⁻¹).trace = z.r1`! -/
theorem euler_trace_div_deriv (hΔ : b ^ 2 - 4 * c ≠ 0) (z : QuadAlg K b c) :
    let derivQ : QuadAlg K b c := ⟨b, 2⟩
    let invDeriv : QuadAlg K b c := ⟨b / (b ^ 2 - 4 * c), 2 / (b ^ 2 - 4 * c)⟩
    derivQ * invDeriv = 1 ∧ (z * invDeriv).trace = z.r1 := by
  constructor
  · apply QuadAlg.ext <;> simp <;> field_simp [hΔ] <;> ring
  · simp only [trace, mul_r0, mul_r1]; field_simp [hΔ]; ring

/-- Lifting a `QuadAlg`-valued hom from `QfFuncField ℚ_[7]` when `Q(X, y, 1) = (X - α) * (X^2 + b*X + c)`. -/
noncomputable def liftQfFuncField (ψ : RatFunc ℚ_[7] →+* K) (b c : K)
    (hdiv : ∃ α : K,
      (Stage2.qfPolyY_ratFunc ℚ_[7]).map ψ =
        (Polynomial.X - Polynomial.C α) * (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c)) :
    Stage2.QfFuncField ℚ_[7] →+* QuadAlg K b c := by
  refine AdjoinRoot.lift ((ofScalar (b := b) (c := c)).comp ψ) root ?_
  rcases hdiv with ⟨α, hfac⟩
  have h1 : Polynomial.eval₂ ((ofScalar (b := b) (c := c)).comp ψ) (root : QuadAlg K b c)
      (Stage2.qfPolyY_ratFunc ℚ_[7]) =
      Polynomial.eval₂ (ofScalar (b := b) (c := c)) root ((Stage2.qfPolyY_ratFunc ℚ_[7]).map ψ) :=
    (Polynomial.eval₂_map _ _ _).symm
  rw [h1, hfac, Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_add,
    Polynomial.eval₂_pow, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C,
    Polynomial.eval₂_C, root_sq, mul_zero]

theorem liftQfFuncField_of (ψ : RatFunc ℚ_[7] →+* K) (b c : K)
    (hdiv : ∃ α : K,
      (Stage2.qfPolyY_ratFunc ℚ_[7]).map ψ =
        (Polynomial.X - Polynomial.C α) * (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c))
    (q : RatFunc ℚ_[7]) :
    liftQfFuncField ψ b c hdiv (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) q) = ofScalar (ψ q) :=
  AdjoinRoot.lift_of _

theorem liftQfFuncField_root (ψ : RatFunc ℚ_[7] →+* K) (b c : K)
    (hdiv : ∃ α : K,
      (Stage2.qfPolyY_ratFunc ℚ_[7]).map ψ =
        (Polynomial.X - Polynomial.C α) * (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c)) :
    liftQfFuncField ψ b c hdiv (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7])) = root :=
  AdjoinRoot.lift_root _

end Field

end QuadAlg

/-- **Cubic Trace Splitting (3 distinct linear factors)**:
If `(qfPolyY_ratFunc).map ψ = (X - α0)(X - α1)(X - α2)` with pairwise distinct `α0, α1, α2 ∈ K`,
then `ψ (Tr f) = ι0 f + ι1 f + ι2 f` for every `f : QfFuncField ℚ_[7]`! -/
theorem trace_cubic_split_three_linear {K : Type*} [Field K] (ψ : RatFunc ℚ_[7] →+* K)
    (α : Fin 3 → K)
    (h01 : α 0 ≠ α 1) (h02 : α 0 ≠ α 2) (h12 : α 1 ≠ α 2)
    (ι : Fin 3 → (Stage2.QfFuncField ℚ_[7] →+* K))
    (hι_of : ∀ i r, ι i (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) r) = ψ r)
    (hι_root : ∀ i, ι i (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7])) = α i)
    (f : Stage2.QfFuncField ℚ_[7]) :
    ψ (Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) f) =
      ι 0 f + ι 1 f + ι 2 f := by
  let pb := AdjoinRoot.powerBasis (Stage2.qfPolyY_ratFunc_monic ℚ_[7]).ne_zero
  have hdim : pb.dim = 3 := by simp [pb, Stage2.qfPolyY_ratFunc_natDegree]
  let b : Module.Basis (Fin 3) (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) :=
    pb.basis.reindex (finCongr hdim)
  let M : Matrix (Fin 3) (Fin 3) (RatFunc ℚ_[7]) :=
    LinearMap.toMatrix b b (Algebra.lmul (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) f)
  let MK : Matrix (Fin 3) (Fin 3) K := M.map ψ
  let V : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => (α i) ^ (j : ℕ)
  let D : Matrix (Fin 3) (Fin 3) K := Matrix.diagonal fun i => ι i f
  have hconj : V * MK = D * V := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    simp only [V, MK, Matrix.of_apply, Matrix.map_apply]
    have hmul_f : f * b j = ∑ k : Fin 3, M k j • b k := by
      have hrepr : ∀ k : Fin 3, b.repr (f * b j) k = M k j := fun k => by
        have h1 := congrFun
          (LinearMap.toMatrix_mulVec_repr b b (Algebra.lmul (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) f) (b j)) k
        change (M.mulVec (b.repr (b j))) k = b.repr (f * b j) k at h1
        rw [← h1, Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
        · simp [b.repr_self]
        · intro l _ hlj; simp [b.repr_self, hlj.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      conv_lhs => rw [← b.sum_repr (f * b j)]
      refine Finset.sum_congr rfl fun k _ => by rw [hrepr k]
    have happ := congrArg (ι i) hmul_f
    rw [map_mul, map_sum] at happ
    have hι_bj : ∀ k : Fin 3, ι i (b k) = (α i) ^ (k : ℕ) := fun k => by
      have hbk : b k = (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7])) ^ (k : ℕ) := by
        simp [b, pb, AdjoinRoot.powerBasis_gen]
      rw [hbk, map_pow, hι_root i]
    have hι_smul : ∀ (r : RatFunc ℚ_[7]) (k : Fin 3), ι i (r • b k) = ψ r * (α i) ^ (k : ℕ) := fun r k => by
      rw [Algebra.smul_def, map_mul, hι_bj k]; exact congrArg (· * _) (hι_of i r)
    rw [hι_bj j] at happ; simp_rw [hι_smul] at happ
    change ∑ k : Fin 3, α i ^ (k : ℕ) * ψ (M k j) = ι i f * α i ^ (j : ℕ)
    rw [happ]; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hdetV : V.det ≠ 0 := by
    have hvd : V.det = (α 1 - α 0) * (α 2 - α 0) * (α 2 - α 1) := by
      simp [V, Matrix.det_fin_three]; ring
    rw [hvd]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h01.symm) (sub_ne_zero.mpr h02.symm))
      (sub_ne_zero.mpr h12.symm)
  have hVinv : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V (isUnit_iff_ne_zero.mpr hdetV)
  have hVinv' : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hdetV)
  have hMK : MK = V⁻¹ * D * V := by
    calc MK = (V⁻¹ * V) * MK := by rw [hVinv', Matrix.one_mul]
      _ = V⁻¹ * (V * MK) := by rw [Matrix.mul_assoc]
      _ = V⁻¹ * (D * V) := by rw [hconj]
      _ = V⁻¹ * D * V := by rw [Matrix.mul_assoc]
  have htr : Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) f = M.trace := by
    rw [Algebra.trace_eq_matrix_trace b]; rfl
  have htr_map : ψ M.trace = MK.trace := by simp [MK, Matrix.trace, Matrix.diag, map_sum]
  rw [htr, htr_map, hMK, Matrix.trace_mul_cycle, hVinv, Matrix.one_mul, Matrix.trace_diagonal,
    Fin.sum_univ_three]

/-- **Cubic Trace Splitting (1 linear + 1 coprime quadratic)**:
If `(qfPolyY_ratFunc).map ψ = (X - α) * (X^2 + b*X + c)` with `α^2 + b*α + c ≠ 0`,
`ι1 : QfFuncField →+* K` (`x ↦ α`), and `ι2 : QfFuncField →+* QuadAlg K b c` (`x ↦ root`),
then `ψ (Tr f) = ι1 f + (ι2 f).trace` for every `f : QfFuncField ℚ_[7]`! -/
theorem trace_cubic_split_linear_quad {K : Type*} [Field K] (ψ : RatFunc ℚ_[7] →+* K)
    (α b c : K) (hcop : α ^ 2 + b * α + c ≠ 0)
    (ι1 : Stage2.QfFuncField ℚ_[7] →+* K)
    (hι1_of : ∀ r, ι1 (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) r) = ψ r)
    (hι1_root : ι1 (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7])) = α)
    (ι2 : Stage2.QfFuncField ℚ_[7] →+* QuadAlg K b c)
    (hι2_of : ∀ r, ι2 (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) r) = QuadAlg.ofScalar (ψ r))
    (hι2_root : ι2 (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7])) = QuadAlg.root)
    (f : Stage2.QfFuncField ℚ_[7]) :
    ψ (Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) f) =
      ι1 f + (ι2 f).trace := by
  let pb := AdjoinRoot.powerBasis (Stage2.qfPolyY_ratFunc_monic ℚ_[7]).ne_zero
  have hdim : pb.dim = 3 := by simp [pb, Stage2.qfPolyY_ratFunc_natDegree]
  let bas : Module.Basis (Fin 3) (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) :=
    pb.basis.reindex (finCongr hdim)
  let M : Matrix (Fin 3) (Fin 3) (RatFunc ℚ_[7]) :=
    LinearMap.toMatrix bas bas (Algebra.lmul (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) f)
  let MK : Matrix (Fin 3) (Fin 3) K := M.map ψ
  let z2 : QuadAlg K b c := ι2 f
  let W : Matrix (Fin 3) (Fin 3) K := ![![1, α, α ^ 2], ![1, 0, -c], ![0, 1, -b]]
  let D : Matrix (Fin 3) (Fin 3) K :=
    ![![ι1 f, 0, 0], ![0, z2.r0, -c * z2.r1], ![0, z2.r1, z2.r0 - b * z2.r1]]
  have hmul_f : ∀ j : Fin 3, f * bas j = ∑ k : Fin 3, M k j • bas k := fun j => by
    have hrepr : ∀ k : Fin 3, bas.repr (f * bas j) k = M k j := fun k => by
      have h1 := congrFun
        (LinearMap.toMatrix_mulVec_repr bas bas (Algebra.lmul (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) f) (bas j)) k
      change (M.mulVec (bas.repr (bas j))) k = bas.repr (f * bas j) k at h1
      rw [← h1, Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
      · simp [bas.repr_self]
      · intro l _ hlj; simp [bas.repr_self, hlj.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    conv_lhs => rw [← bas.sum_repr (f * bas j)]
    refine Finset.sum_congr rfl fun k _ => by rw [hrepr k]
  have hbas_pow : ∀ k : Fin 3, bas k = (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7])) ^ (k : ℕ) := fun k => by
    simp [bas, pb, AdjoinRoot.powerBasis_gen]
  have hι1_eq : ∀ j : Fin 3,
      ∑ k : Fin 3, α ^ (k : ℕ) * ψ (M k j) = ι1 f * α ^ (j : ℕ) := fun j => by
    have happ := congrArg ι1 (hmul_f j)
    rw [map_mul, map_sum] at happ
    have hb1 : ∀ k : Fin 3, ι1 (bas k) = α ^ (k : ℕ) := fun k => by rw [hbas_pow k, map_pow, hι1_root]
    have hs1 : ∀ (r : RatFunc ℚ_[7]) (k : Fin 3), ι1 (r • bas k) = ψ r * α ^ (k : ℕ) := fun r k => by
      rw [Algebra.smul_def, map_mul, hb1 k]; exact congrArg (· * _) (hι1_of r)
    rw [hb1 j] at happ; simp_rw [hs1] at happ
    rw [happ]; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hι2_eq : ∀ j : Fin 3,
      ∑ k : Fin 3, QuadAlg.ofScalar (ψ (M k j)) * (QuadAlg.root : QuadAlg K b c) ^ (k : ℕ) =
        z2 * (QuadAlg.root : QuadAlg K b c) ^ (j : ℕ) := fun j => by
    have happ := congrArg ι2 (hmul_f j)
    rw [map_mul, map_sum] at happ
    have hb2 : ∀ k : Fin 3, ι2 (bas k) = (QuadAlg.root : QuadAlg K b c) ^ (k : ℕ) := fun k => by
      rw [hbas_pow k, map_pow, hι2_root]
    have hs2 : ∀ (r : RatFunc ℚ_[7]) (k : Fin 3),
        ι2 (r • bas k) = QuadAlg.ofScalar (ψ r) * (QuadAlg.root : QuadAlg K b c) ^ (k : ℕ) := fun r k => by
      rw [Algebra.smul_def, map_mul, hb2 k]; exact congrArg (· * _) (hι2_of r)
    rw [hb2 j] at happ; simp_rw [hs2] at happ
    exact happ.symm
  have hroot0 : ((QuadAlg.root : QuadAlg K b c) ^ 0).r0 = 1 ∧ ((QuadAlg.root : QuadAlg K b c) ^ 0).r1 = 0 := ⟨rfl, rfl⟩
  have hroot1 : ((QuadAlg.root : QuadAlg K b c) ^ 1).r0 = 0 ∧ ((QuadAlg.root : QuadAlg K b c) ^ 1).r1 = 1 := by
    simp [QuadAlg.root]
  have hroot2 : ((QuadAlg.root : QuadAlg K b c) ^ 2).r0 = -c ∧ ((QuadAlg.root : QuadAlg K b c) ^ 2).r1 = -b := by
    simp [QuadAlg.root, sq]
  have hconj : W * MK = D * W := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i
    · have h1 := hι1_eq j
      rw [Fin.sum_univ_three] at h1
      fin_cases j <;> simp [W, D, MK] at h1 ⊢ <;> linear_combination h1
    · have h2 := congrArg QuadAlg.r0 (hι2_eq j)
      rw [Fin.sum_univ_three] at h2
      simp only [QuadAlg.add_r0, QuadAlg.mul_r0, QuadAlg.ofScalar, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk] at h2
      fin_cases j <;> simp [W, D, MK, QuadAlg.root, sq] at h2 ⊢ <;> linear_combination h2
    · have h2 := congrArg QuadAlg.r1 (hι2_eq j)
      rw [Fin.sum_univ_three] at h2
      simp only [QuadAlg.add_r1, QuadAlg.mul_r1, QuadAlg.ofScalar, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk] at h2
      fin_cases j <;> simp [W, D, MK, QuadAlg.root, sq] at h2 ⊢ <;> linear_combination h2
  have hdetW : W.det ≠ 0 := by
    have hwd : W.det = α ^ 2 + b * α + c := by rw [Matrix.det_fin_three]; simp [W]; ring
    rw [hwd]; exact hcop
  have hWinv : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hdetW)
  have hWinv' : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W (isUnit_iff_ne_zero.mpr hdetW)
  have hMK : MK = W⁻¹ * D * W := by
    calc MK = (W⁻¹ * W) * MK := by rw [hWinv', Matrix.one_mul]
      _ = W⁻¹ * (W * MK) := by rw [Matrix.mul_assoc]
      _ = W⁻¹ * (D * W) := by rw [hconj]
      _ = W⁻¹ * D * W := by rw [Matrix.mul_assoc]
  have htr : Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) f = M.trace := by
    rw [Algebra.trace_eq_matrix_trace bas]; rfl
  have htr_map : ψ M.trace = MK.trace := by simp [MK, Matrix.trace, Matrix.diag, map_sum]
  rw [htr, htr_map, hMK, Matrix.trace_mul_cycle, hWinv, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, D, QuadAlg.trace]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Image of `Stage2.qfPolyY_ratFunc ℚ_[7]` under any ring hom `ψ : RatFunc ℚ_[7] →+* K`. -/
theorem map_qfPolyY_ratFunc {K : Type*} [Field K] (ψ : RatFunc ℚ_[7] →+* K) :
    let y : K := ψ (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Polynomial.X)
    (Stage2.qfPolyY_ratFunc ℚ_[7]).map ψ =
      Polynomial.X ^ 3 - Polynomial.C (y ^ 2 + 3) * Polynomial.X ^ 2 +
      Polynomial.C (y ^ 3 + 2 * y + 1) * Polynomial.X +
      Polynomial.C (y ^ 2 - 3 * y + 1) := by
  intro y
  unfold Stage2.qfPolyY_ratFunc Stage2.qfPolyY
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, Polynomial.map_ofNat,
    map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat]
  dsimp only [y]; ring

/-- Generic factorization of `Q(X, y, 1) ∈ R[X]` at any root `x` (`qfPoly x y 1 = 0`). -/
theorem qfPoly_cubic_factor {R : Type*} [CommRing R] (x y : R) (hQ : qfPoly x y 1 = 0) :
    Polynomial.X ^ 3 - Polynomial.C (y ^ 2 + 3) * Polynomial.X ^ 2 +
      Polynomial.C (y ^ 3 + 2 * y + 1) * Polynomial.X +
      Polynomial.C (y ^ 2 - 3 * y + 1) =
    (Polynomial.X - Polynomial.C x) *
      (Polynomial.X ^ 2 + Polynomial.C (x - (y ^ 2 + 3)) * Polynomial.X +
        Polynomial.C (x ^ 2 - (y ^ 2 + 3) * x + (y ^ 3 + 2 * y + 1))) := by
  have h1 : Polynomial.C (qfPoly x y 1) = 0 := by rw [hQ, map_zero]
  unfold qfPoly at h1
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] at h1 ⊢
  linear_combination h1

/-! ## Section 2: `L1 = 0` Fiber Trace Matching (`infL1_res_trace_omega`, `infL1_res_trace_eta`) -/

/-- For Case (ω): if `D_fin(affY) * H ∈ QfAffRing ℚ_[7]` (`D_fin = ∏ y0 ∈ S_y, (X - C y0)^M`),
then `(ratFuncExpandQInf (Tr (H / Q_X))).coeff (-1) = 0`. -/
theorem infL1_res_trace_omega (S_y : Finset ℚ_[7]) (M : ℕ) (H : Stage2.QfFuncField ℚ_[7])
    (hH_int : ∃ a : Stage2.QfAffRing ℚ_[7],
      algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
        (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (∏ y0 ∈ S_y, (Polynomial.X - Polynomial.C y0) ^ M)) * H =
        algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) a) :
    (ratFuncExpandQInf (Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
      (H / Stage2.Q_X_func ℚ_[7]))).coeff (-1) = 0 := by
  rcases hH_int with ⟨a, ha⟩
  let D_fin : Polynomial ℚ_[7] := ∏ y0 ∈ S_y, (Polynomial.X - Polynomial.C y0) ^ M
  have hD_ne : algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) D_fin ≠ 0 := fun h0 =>
    (Finset.prod_ne_zero_iff.mpr fun y0 _ => pow_ne_zero M (Polynomial.monic_X_sub_C y0).ne_zero)
      ((IsFractionRing.injective (Polynomial ℚ_[7]) (RatFunc ℚ_[7])) (h0.trans (map_zero _).symm))
  have htr_D : algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) D_fin *
      Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (H / Stage2.Q_X_func ℚ_[7]) =
      Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
        (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) a / Stage2.Q_X_func ℚ_[7]) := by
    rw [← smul_eq_mul, ← LinearMap.map_smul, ← smul_div_assoc, Algebra.smul_def]
    change Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
      ((AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) D_fin) * H) /
        Stage2.Q_X_func ℚ_[7]) = _
    rw [← Stage2.affToFuncField_of ℚ_[7] D_fin]
    change Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
      ((algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
        (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) D_fin) * H) / Stage2.Q_X_func ℚ_[7]) = _
    rw [ha]
  obtain ⟨P, hP⟩ := Stage2.trace_div_Q_X_mem_poly a
  rw [← hP] at htr_D
  have htr_eq : Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (H / Stage2.Q_X_func ℚ_[7]) =
      algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) P /
      algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) D_fin := by
    apply eq_div_of_mul_eq hD_ne; rw [mul_comm]; exact htr_D
  rw [htr_eq, map_div₀, ratFuncExpandQInf_poly_eq_ofPS, ratFuncExpandQInf_poly_eq_ofPS]
  let dPS : PowerSeries AInfQ7 := Polynomial.eval₂ (PowerSeries.C.comp ofQ7AInfHom)
    (PowerSeries.C yInf0 + PowerSeries.X) D_fin
  have hconst_comp : PowerSeries.constantCoeff.comp (PowerSeries.C.comp ofQ7AInfHom) = ofQ7AInfHom :=
    RingHom.ext fun c => by simp
  have hd0 : PowerSeries.constantCoeff dPS ≠ 0 := by
    have h1 : PowerSeries.constantCoeff dPS =
        (Polynomial.eval₂RingHom ofQ7AInfHom yInf0) D_fin := by
      rw [Polynomial.hom_eval₂, hconst_comp]
      simp only [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
      rfl
    rw [h1, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun y0 _ => by
      simp only [map_pow, map_sub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C]
      exact pow_ne_zero M (yInf0_sub_ofQ7_ne_zero y0)
  have hu : IsUnit dPS := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hd0)
  have hdiv : HahnSeries.ofPowerSeries ℤ AInfQ7
        (Polynomial.eval₂ (PowerSeries.C.comp ofQ7AInfHom) (PowerSeries.C yInf0 + PowerSeries.X) P) /
      HahnSeries.ofPowerSeries ℤ AInfQ7 dPS =
      HahnSeries.ofPowerSeries ℤ AInfQ7
        (Polynomial.eval₂ (PowerSeries.C.comp ofQ7AInfHom) (PowerSeries.C yInf0 + PowerSeries.X) P *
          hu.unit⁻¹.1) := by
    have hmul : HahnSeries.ofPowerSeries ℤ AInfQ7 dPS * HahnSeries.ofPowerSeries ℤ AInfQ7 hu.unit⁻¹.1 = 1 := by
      rw [← map_mul, hu.mul_val_inv, map_one]
    have hd_ne : HahnSeries.ofPowerSeries ℤ AInfQ7 dPS ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    rw [div_eq_iff hd_ne, map_mul, mul_assoc, mul_comm (HahnSeries.ofPowerSeries ℤ AInfQ7 hu.unit⁻¹.1),
      hmul, mul_one]
  rw [hdiv]; exact ofPS_coeff_neg _ (by omega)

private lemma qrem_at_inf0 :
    xInf0 ^ 2 + (xInf0 - (yInf0 ^ 2 + 3)) * xInf0 +
      (xInf0 ^ 2 - (yInf0 ^ 2 + 3) * xInf0 + (yInf0 ^ 3 + 2 * yInf0 + 1)) =
      ⟨-22, -35 / 2, -4, 8⟩ := by
  have h2 : (2 : AInfQ7) = ⟨2, 0, 0, 0⟩ := (map_ofNat ofQ7AInfHom 2).symm
  have h3 : (3 : AInfQ7) = ⟨3, 0, 0, 0⟩ := (map_ofNat ofQ7AInfHom 3).symm
  rw [h2, h3]
  apply AInfQ7.ext <;>
    simp [xInf0, yInf0, pow_succ, pow_zero,
      AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3] <;>
    norm_num

private lemma disc_at_inf0_ne :
    (xInf0 - (yInf0 ^ 2 + 3)) ^ 2 -
      4 * (xInf0 ^ 2 - (yInf0 ^ 2 + 3) * xInf0 + (yInf0 ^ 3 + 2 * yInf0 + 1)) ≠ 0 := by
  have h2 : (2 : AInfQ7) = ⟨2, 0, 0, 0⟩ := (map_ofNat ofQ7AInfHom 2).symm
  have h3 : (3 : AInfQ7) = ⟨3, 0, 0, 0⟩ := (map_ofNat ofQ7AInfHom 3).symm
  have h4 : (4 : AInfQ7) = ⟨4, 0, 0, 0⟩ := (map_ofNat ofQ7AInfHom 4).symm
  rw [h2, h3, h4]
  intro h0
  have hc0 := congrArg AInfQ7.c0 h0
  simp [xInf0, yInf0, pow_succ, pow_zero, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2,
    AInfQ7.mul_c3] at hc0
  norm_num at hc0

private lemma infL1_quad_trace_mem_ofPS
    (xPS yPS : PowerSeries AInfQ7)
    (hxPS0 : PowerSeries.coeff 0 xPS = xInf0)
    (hyPS0 : PowerSeries.coeff 0 yPS = yInf0)
    (hQ_xy : qfPoly xPS yPS 1 = 0)
    (ψInf : RatFunc ℚ_[7] →+* LaurentSeries AInfQ7)
    (hψ_C : ∀ q : ℚ_[7], ψInf (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C q)) =
      HahnSeries.C (AInfQ7.ofQ7 q))
    (hψ_X : ψInf (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Polynomial.X) =
      HahnSeries.ofPowerSeries ℤ AInfQ7 yPS)
    (ι2 : Stage2.QfFuncField ℚ_[7] →+*
      QuadAlg (LaurentSeries AInfQ7)
        (HahnSeries.ofPowerSeries ℤ AInfQ7 (xPS - (yPS ^ 2 + 3)))
        (HahnSeries.ofPowerSeries ℤ AInfQ7 (xPS ^ 2 - (yPS ^ 2 + 3) * xPS + (yPS ^ 3 + 2 * yPS + 1))))
    (hι2_of : ∀ q : RatFunc ℚ_[7],
      ι2 (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) q) = QuadAlg.ofScalar (ψInf q))
    (hι2_root : ι2 (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7])) = QuadAlg.root)
    (S_y : Finset ℚ_[7]) (M r : ℕ) (j : Fin 3)
    (f_func : Stage2.QfFuncField ℚ_[7]) (af : Stage2.QfAffRing ℚ_[7])
    (haf : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
      (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (∏ y0 ∈ S_y, (Polynomial.X - Polynomial.C y0) ^ M)) * f_func =
      algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) af) :
    ∃ sQ : PowerSeries AInfQ7,
      (ι2 (f_func ^ r * etaRatioFunc j / Stage2.Q_X_func ℚ_[7])).trace =
        HahnSeries.ofPowerSeries ℤ AInfQ7 sQ := by
  let bPS : PowerSeries AInfQ7 := xPS - (yPS ^ 2 + 3)
  let cPS : PowerSeries AInfQ7 := xPS ^ 2 - (yPS ^ 2 + 3) * xPS + (yPS ^ 3 + 2 * yPS + 1)
  let ofPSA := HahnSeries.ofPowerSeries ℤ AInfQ7
  have hx0 : PowerSeries.constantCoeff xPS = xInf0 :=
    (congrFun PowerSeries.coeff_zero_eq_constantCoeff xPS).symm.trans hxPS0
  have hy0 : PowerSeries.constantCoeff yPS = yInf0 :=
    (congrFun PowerSeries.coeff_zero_eq_constantCoeff yPS).symm.trans hyPS0
  have hQrem_at_x0 : PowerSeries.constantCoeff (xPS ^ 2 + bPS * xPS + cPS) = ⟨-22, -35 / 2, -4, 8⟩ := by
    dsimp only [bPS, cPS]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hx0, hy0]
    exact qrem_at_inf0
  have hQrem_x0_ne : PowerSeries.constantCoeff (xPS ^ 2 + bPS * xPS + cPS) ≠ 0 := by
    rw [hQrem_at_x0]; intro h0; have hc0 := congrArg AInfQ7.c0 h0; norm_num at hc0
  have hcop_PS : IsUnit (xPS ^ 2 + bPS * xPS + cPS) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hQrem_x0_ne)
  let polyPS : Polynomial ℚ_[7] →+* PowerSeries AInfQ7 :=
    Polynomial.eval₂RingHom (PowerSeries.C.comp ofQ7AInfHom) yPS
  let ι2PS : Stage2.QfAffRing ℚ_[7] →+* QuadAlg (PowerSeries AInfQ7) bPS cPS := by
    refine AdjoinRoot.lift ((QuadAlg.ofScalar (b := bPS) (c := cPS)).comp polyPS) QuadAlg.root ?_
    have hY_p : polyPS Polynomial.X = yPS := Polynomial.eval₂_X _ _
    unfold Stage2.qfPolyY
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_neg,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      Polynomial.eval₂_one, Polynomial.eval₂_ofNat, RingHom.comp_apply,
      map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat, hY_p]
    have hfac_ring : ∀ (t : QuadAlg (PowerSeries AInfQ7) bPS cPS),
        qfPoly t (QuadAlg.ofScalar yPS) 1 =
          (t - QuadAlg.ofScalar xPS) *
            (t ^ 2 + QuadAlg.ofScalar bPS * t + QuadAlg.ofScalar cPS) := fun t => by
      have h0 := congrArg (QuadAlg.ofScalar (b := bPS) (c := cPS)) hQ_xy
      rw [Stage2.map_qfPoly, map_one, map_zero] at h0
      simp only [bPS, cPS, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
      unfold qfPoly at h0 ⊢; linear_combination h0
    have hroot0 := hfac_ring QuadAlg.root
    rw [QuadAlg.root_sq, mul_zero] at hroot0
    unfold qfPoly at hroot0; linear_combination hroot0
  have hι2_aff_hom : ι2.comp (Stage2.affToFuncField ℚ_[7]) = (QuadAlg.map ofPSA).comp ι2PS := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun p => ?_) ?_
    · change ι2 (Stage2.affToFuncField ℚ_[7] (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p)) =
        QuadAlg.map ofPSA (ι2PS (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p))
      rw [Stage2.affToFuncField_of, hι2_of]
      dsimp only [ι2PS]
      rw [AdjoinRoot.lift_of]
      suffices hps : ψInf (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) p) = ofPSA (polyPS p) by
        exact QuadAlg.ext hps (map_zero ofPSA).symm
      induction p using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 => simp only [map_add, ih1, ih2]
      | monomial k q =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp only [map_mul, map_pow]
        have hC : ψInf (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C q)) =
            ofPSA (polyPS (Polynomial.C q)) := by
          rw [hψ_C]; dsimp only [polyPS]
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; exact (ofPS_C _).symm
        have hX : ψInf (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Polynomial.X) =
            ofPSA (polyPS Polynomial.X) := by
          rw [hψ_X]; dsimp only [polyPS]; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        rw [hC, hX]
    · change ι2 (Stage2.affToFuncField ℚ_[7] (AdjoinRoot.root (Stage2.qfPolyY ℚ_[7]))) =
        QuadAlg.map ofPSA (ι2PS (AdjoinRoot.root (Stage2.qfPolyY ℚ_[7])))
      rw [Stage2.affToFuncField_root, hι2_root]
      dsimp only [ι2PS]
      rw [AdjoinRoot.lift_root]
      exact QuadAlg.ext (map_zero ofPSA).symm (map_one ofPSA).symm
  have hι2_aff : ∀ a : Stage2.QfAffRing ℚ_[7],
      ι2 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) a) =
        QuadAlg.map ofPSA (ι2PS a) := fun a => RingHom.congr_fun hι2_aff_hom a
  have hι2PS_X : ι2PS (Stage2.affX ℚ_[7]) = QuadAlg.root := by
    change ι2PS (AdjoinRoot.root (Stage2.qfPolyY ℚ_[7])) = _; dsimp only [ι2PS]; exact AdjoinRoot.lift_root _
  have hι2PS_Y : ι2PS (Stage2.affY ℚ_[7]) = QuadAlg.ofScalar yPS := by
    change ι2PS (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) Polynomial.X) = _
    dsimp only [ι2PS]; rw [AdjoinRoot.lift_of]; simp [polyPS]
  let D_fin : Polynomial ℚ_[7] := ∏ y0 ∈ S_y, (Polynomial.X - Polynomial.C y0) ^ M
  have hconst_comp : PowerSeries.constantCoeff.comp (PowerSeries.C.comp ofQ7AInfHom) = ofQ7AInfHom :=
    RingHom.ext fun c => by simp
  have hD_u : IsUnit (polyPS D_fin) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    have h1 : PowerSeries.constantCoeff (polyPS D_fin) =
        (Polynomial.eval₂RingHom ofQ7AInfHom yInf0) D_fin := by
      dsimp only [polyPS]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, hconst_comp, hy0]
      rfl
    rw [h1, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun y0 _ => by
      simp only [map_pow, map_sub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C]
      exact pow_ne_zero M (yInf0_sub_ofQ7_ne_zero y0)
  have hL1_u : IsUnit (QuadAlg.root + QuadAlg.ofScalar (yPS + 1) : QuadAlg (PowerSeries AInfQ7) bPS cPS) := by
    refine QuadAlg.isUnit_of_isUnit_norm _ ?_
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    have hnorm0 : PowerSeries.constantCoeff (QuadAlg.norm (QuadAlg.root + QuadAlg.ofScalar (yPS + 1) :
          QuadAlg (PowerSeries AInfQ7) bPS cPS)) =
        PowerSeries.constantCoeff (xPS ^ 2 + bPS * xPS + cPS) := by
      simp only [QuadAlg.norm, QuadAlg.add_r0, QuadAlg.add_r1, QuadAlg.root, QuadAlg.ofScalar,
        QuadAlg.one_r0, QuadAlg.one_r1,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, zero_add,
        map_add, map_sub, map_mul, map_pow, map_one, map_zero, hx0, hy0]
      have hx_neg : xInf0 = -(yInf0 + 1) := by linear_combination xInf0_add_yInf0_add_one
      rw [hx_neg]; ring
    rw [hnorm0]; exact hQrem_x0_ne
  have hcop_qu : IsUnit (QuadAlg.root - QuadAlg.ofScalar xPS : QuadAlg (PowerSeries AInfQ7) bPS cPS) := by
    refine QuadAlg.isUnit_of_isUnit_norm _ ?_
    have hnorm : QuadAlg.norm (QuadAlg.root - QuadAlg.ofScalar xPS : QuadAlg (PowerSeries AInfQ7) bPS cPS) =
        xPS ^ 2 + bPS * xPS + cPS := by
      simp [QuadAlg.norm, QuadAlg.root, QuadAlg.ofScalar]
    rw [hnorm]; exact hcop_PS
  have hetaDen_u : IsUnit (PowerSeries.C (AInfQ7.ofQ7 (etaDen : ℚ_[7])) : PowerSeries AInfQ7) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C, isUnit_iff_ne_zero]
    intro h0
    have hc0 := congrArg AInfQ7.c0 h0
    simp only [AInfQ7.ofQ7, AInfQ7.zero_c0] at hc0
    norm_num [etaDen] at hc0
  have hQX_ι2 : ι2 (Stage2.Q_X_func ℚ_[7]) =
      QuadAlg.map ofPSA (QuadAlg.root - QuadAlg.ofScalar xPS) *
        (⟨ofPSA bPS, 2⟩ : QuadAlg (LaurentSeries AInfQ7) (ofPSA bPS) (ofPSA cPS)) := by
    have hqx_aff : Stage2.Q_X_func ℚ_[7] =
        algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.Q_X_aff ℚ_[7]) := rfl
    rw [hqx_aff, hι2_aff]
    have hqx_PS : ι2PS (Stage2.Q_X_aff ℚ_[7]) =
        (QuadAlg.root - QuadAlg.ofScalar xPS) * (⟨bPS, 2⟩ : QuadAlg (PowerSeries AInfQ7) bPS cPS) := by
      unfold Stage2.Q_X_aff qfDx
      simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hι2PS_X, hι2PS_Y]
      have h2 : (2 : QuadAlg (PowerSeries AInfQ7) bPS cPS) = QuadAlg.ofScalar 2 :=
        (map_ofNat QuadAlg.ofScalar 2).symm
      have h3 : (3 : QuadAlg (PowerSeries AInfQ7) bPS cPS) = QuadAlg.ofScalar 3 :=
        (map_ofNat QuadAlg.ofScalar 3).symm
      have h6 : (6 : QuadAlg (PowerSeries AInfQ7) bPS cPS) = QuadAlg.ofScalar 6 :=
        (map_ofNat QuadAlg.ofScalar 6).symm
      rw [h2, h3, h6]
      apply QuadAlg.ext <;> simp [QuadAlg.root, QuadAlg.ofScalar, bPS, cPS, pow_succ, pow_zero] <;> ring
    rw [hqx_PS, map_mul]; congr 1
    exact QuadAlg.ext rfl (map_ofNat ofPSA 2)
  have hΔ0_ne : PowerSeries.constantCoeff (bPS ^ 2 - 4 * cPS) ≠ 0 := by
    have hval : PowerSeries.constantCoeff (bPS ^ 2 - 4 * cPS) =
        (xInf0 - (yInf0 ^ 2 + 3)) ^ 2 - 4 * (xInf0 ^ 2 - (yInf0 ^ 2 + 3) * xInf0 + (yInf0 ^ 3 + 2 * yInf0 + 1)) := by
      dsimp only [bPS, cPS]
      simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hx0, hy0]
    rw [hval]; exact disc_at_inf0_ne
  have hΔL_ne : (ofPSA bPS) ^ 2 - 4 * ofPSA cPS ≠ 0 := by
    intro h0
    have h1 : bPS ^ 2 - 4 * cPS = 0 := ofPS_injective (by simpa [map_sub, map_pow, map_mul, map_ofNat] using h0)
    exact hΔ0_ne (by rw [h1, map_zero])
  let pEtaAff : Stage2.QfAffRing ℚ_[7] := pEtaNum j (Stage2.affX ℚ_[7]) (Stage2.affY ℚ_[7]) 1
  let zPS : QuadAlg (PowerSeries AInfQ7) bPS cPS :=
    ι2PS (af ^ r * pEtaAff) *
    QuadAlg.ofScalar ((hD_u.pow r).unit⁻¹.1 * hetaDen_u.unit⁻¹.1) *
    (hL1_u.pow 3).unit⁻¹.1 * hcop_qu.unit⁻¹.1
  let invDeriv : QuadAlg (LaurentSeries AInfQ7) (ofPSA bPS) (ofPSA cPS) :=
    ⟨ofPSA bPS / ((ofPSA bPS) ^ 2 - 4 * ofPSA cPS), 2 / ((ofPSA bPS) ^ 2 - 4 * ofPSA cPS)⟩
  have hinvD := QuadAlg.euler_trace_div_deriv hΔL_ne (QuadAlg.map ofPSA zPS)
  let H : Stage2.QfFuncField ℚ_[7] := f_func ^ r * etaRatioFunc j
  have hH_mul : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
        (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (D_fin ^ r) *
         algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (etaDen : ℚ_[7]) *
         (Stage2.affX ℚ_[7] + Stage2.affY ℚ_[7] + 1) ^ 3) * H =
      algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (af ^ r * pEtaAff) := by
    dsimp only [H, etaRatioFunc, pEtaAff]
    have hfr : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
          (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (D_fin ^ r)) * f_func ^ r =
        algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (af ^ r) := by
      rw [map_pow, map_pow, map_pow, ← mul_pow]; exact congrArg (· ^ r) haf
    have hden_ne : algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) (etaDen : ℚ_[7]) *
        (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7]) +
         algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7]) + 1) ^ 3 ≠ 0 := by
      apply mul_ne_zero
      · intro h0
        have h1 : (etaDen : ℚ_[7]) = 0 :=
          (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7])).injective (h0.trans (map_zero _).symm)
        norm_num [etaDen] at h1
      · apply pow_ne_zero 3
        intro h0
        have h1 := congrArg ι2 h0
        rw [map_zero, ← map_one (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])),
          ← map_add, ← map_add, hι2_aff] at h1
        have hL1_eq : ι2PS (Stage2.affX ℚ_[7] + Stage2.affY ℚ_[7] + 1) =
            QuadAlg.root + QuadAlg.ofScalar (yPS + 1) := by
          rw [map_add, map_add, map_one, hι2PS_X, hι2PS_Y, map_add, map_one, add_assoc]
        rw [hL1_eq] at h1
        have hu1 := congrArg (QuadAlg.map ofPSA) hL1_u.mul_val_inv
        rw [map_mul, map_one, h1, zero_mul] at hu1
        exact zero_ne_one (congrArg QuadAlg.r0 hu1)
    have hpE : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) pEtaAff =
        pEtaNum j (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7]))
          (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7])) 1 := by
      dsimp only [pEtaAff]; rw [map_pEtaNum, map_one]
    have heta_tower : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
          (algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (etaDen : ℚ_[7])) =
        algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) (etaDen : ℚ_[7]) := by
      change Stage2.affToFuncField ℚ_[7] (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.C (etaDen : ℚ_[7]))) = _
      rw [Stage2.affToFuncField_of]
      rfl
    have hL1m : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
          ((Stage2.affX ℚ_[7] + Stage2.affY ℚ_[7] + 1) ^ 3) =
        (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7]) +
         algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7]) + 1) ^ 3 := by
      simp only [map_pow, map_add, map_one]
    rw [map_mul, map_mul, heta_tower, hL1m]
    calc _ = (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
              (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (D_fin ^ r)) * f_func ^ r) *
            ((algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) (etaDen : ℚ_[7]) *
              (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7]) +
               algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7]) + 1) ^ 3) *
             (pEtaNum j _ _ 1 / (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) (etaDen : ℚ_[7]) *
              (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7]) +
               algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7]) + 1) ^ 3))) := by ring
      _ = algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (af ^ r) *
            algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) pEtaAff := by
          rw [hfr, mul_div_cancel₀ _ hden_ne, hpE]
      _ = _ := (map_mul _ _ _).symm
  have hι2_H_eq : ι2 (H / Stage2.Q_X_func ℚ_[7]) * ι2 (Stage2.Q_X_func ℚ_[7]) = ι2 H := by
    rw [← map_mul, div_mul_cancel₀ _ (Stage2.Q_X_func_ne_zero ℚ_[7])]
  have hι2_mul := congrArg ι2 hH_mul
  rw [map_mul, hι2_aff, hι2_aff] at hι2_mul
  have hd1 : ι2PS (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (D_fin ^ r)) =
      QuadAlg.ofScalar (polyPS D_fin ^ r) := by
    dsimp only [ι2PS]; rw [AdjoinRoot.lift_of, RingHom.comp_apply, map_pow]
  have hd2 : ι2PS (algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (etaDen : ℚ_[7])) =
      QuadAlg.ofScalar (PowerSeries.C (AInfQ7.ofQ7 (etaDen : ℚ_[7]))) := by
    change ι2PS (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.C (etaDen : ℚ_[7]))) = _
    dsimp only [ι2PS]; rw [AdjoinRoot.lift_of, RingHom.comp_apply]; dsimp only [polyPS]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; rfl
  have hd3 : ι2PS ((Stage2.affX ℚ_[7] + Stage2.affY ℚ_[7] + 1) ^ 3) =
      (QuadAlg.root + QuadAlg.ofScalar (yPS + 1)) ^ 3 := by
    rw [map_pow, map_add, map_add, map_one, hι2PS_X, hι2PS_Y, map_add, map_one, add_assoc]
  have hD_inv : QuadAlg.ofScalar (polyPS D_fin ^ r) * QuadAlg.ofScalar ((hD_u.pow r).unit⁻¹.1) =
      (1 : QuadAlg (PowerSeries AInfQ7) bPS cPS) := by
    rw [← map_mul, (hD_u.pow r).mul_val_inv, map_one]
  have he_inv : QuadAlg.ofScalar (PowerSeries.C (AInfQ7.ofQ7 (etaDen : ℚ_[7]))) *
      QuadAlg.ofScalar hetaDen_u.unit⁻¹.1 = (1 : QuadAlg (PowerSeries AInfQ7) bPS cPS) := by
    rw [← map_mul, hetaDen_u.mul_val_inv, map_one]
  have hL1_inv : (QuadAlg.root + QuadAlg.ofScalar (yPS + 1)) ^ 3 * (hL1_u.pow 3).unit⁻¹.1 =
      (1 : QuadAlg (PowerSeries AInfQ7) bPS cPS) := (hL1_u.pow 3).mul_val_inv
  have hcop_inv : (QuadAlg.root - QuadAlg.ofScalar xPS) * hcop_qu.unit⁻¹.1 =
      (1 : QuadAlg (PowerSeries AInfQ7) bPS cPS) := hcop_qu.mul_val_inv
  have hι2_H : ι2 H = QuadAlg.map ofPSA (zPS * (QuadAlg.root - QuadAlg.ofScalar xPS)) := by
    have h1 : ι2PS (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (D_fin ^ r) *
          algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (etaDen : ℚ_[7]) *
          (Stage2.affX ℚ_[7] + Stage2.affY ℚ_[7] + 1) ^ 3) *
        (QuadAlg.ofScalar ((hD_u.pow r).unit⁻¹.1 * hetaDen_u.unit⁻¹.1) * (hL1_u.pow 3).unit⁻¹.1) = 1 := by
      rw [map_mul, map_mul, hd1, hd2, hd3, map_mul]
      calc _ = (QuadAlg.ofScalar (polyPS D_fin ^ r) * QuadAlg.ofScalar ((hD_u.pow r).unit⁻¹.1)) *
              (QuadAlg.ofScalar (PowerSeries.C (AInfQ7.ofQ7 (etaDen : ℚ_[7]))) * QuadAlg.ofScalar hetaDen_u.unit⁻¹.1) *
              ((QuadAlg.root + QuadAlg.ofScalar (yPS + 1)) ^ 3 * (hL1_u.pow 3).unit⁻¹.1) := by ring
        _ = 1 := by rw [hD_inv, he_inv, hL1_inv]; ring
    have h1L := congrArg (QuadAlg.map ofPSA) h1
    rw [map_mul, map_one] at h1L
    have hstep := congrArg (· * QuadAlg.map ofPSA
        (QuadAlg.ofScalar ((hD_u.pow r).unit⁻¹.1 * hetaDen_u.unit⁻¹.1) * (hL1_u.pow 3).unit⁻¹.1)) hι2_mul
    rw [mul_right_comm, h1L, one_mul, ← map_mul] at hstep
    rw [hstep]
    refine congrArg (QuadAlg.map ofPSA) ?_
    dsimp only [zPS]
    calc ι2PS (af ^ r * pEtaAff) *
          (QuadAlg.ofScalar ((hD_u.pow r).unit⁻¹.1 * hetaDen_u.unit⁻¹.1) * (hL1_u.pow 3).unit⁻¹.1)
        = ι2PS (af ^ r * pEtaAff) *
          QuadAlg.ofScalar ((hD_u.pow r).unit⁻¹.1 * hetaDen_u.unit⁻¹.1) * (hL1_u.pow 3).unit⁻¹.1 *
          ((QuadAlg.root - QuadAlg.ofScalar xPS) * hcop_qu.unit⁻¹.1) := by
            rw [hcop_inv, mul_one, ← mul_assoc]
      _ = _ := by ring
  have hQX_inv : ι2 (Stage2.Q_X_func ℚ_[7]) * (QuadAlg.map ofPSA hcop_qu.unit⁻¹.1 * invDeriv) = 1 := by
    rw [hQX_ι2]
    have hcL := congrArg (QuadAlg.map ofPSA) hcop_inv
    rw [map_mul, map_one] at hcL
    calc _ = (QuadAlg.map ofPSA (QuadAlg.root - QuadAlg.ofScalar xPS) * QuadAlg.map ofPSA hcop_qu.unit⁻¹.1) *
            (⟨ofPSA bPS, 2⟩ * invDeriv) := by ring
      _ = 1 := by rw [hcL, hinvD.1, mul_one]
  have hι2_HQX : ι2 (H / Stage2.Q_X_func ℚ_[7]) = QuadAlg.map ofPSA zPS * invDeriv := by
    calc ι2 (H / Stage2.Q_X_func ℚ_[7])
        = ι2 (H / Stage2.Q_X_func ℚ_[7]) * (ι2 (Stage2.Q_X_func ℚ_[7]) *
            (QuadAlg.map ofPSA hcop_qu.unit⁻¹.1 * invDeriv)) := by rw [hQX_inv, mul_one]
      _ = (ι2 (H / Stage2.Q_X_func ℚ_[7]) * ι2 (Stage2.Q_X_func ℚ_[7])) *
            (QuadAlg.map ofPSA hcop_qu.unit⁻¹.1 * invDeriv) := (mul_assoc _ _ _).symm
      _ = QuadAlg.map ofPSA (zPS * (QuadAlg.root - QuadAlg.ofScalar xPS)) *
            QuadAlg.map ofPSA hcop_qu.unit⁻¹.1 * invDeriv := by rw [hι2_H_eq, hι2_H, ← mul_assoc]
      _ = QuadAlg.map ofPSA zPS * invDeriv := by
          rw [← map_mul, mul_assoc, hcop_inv, mul_one]
  refine ⟨zPS.r1, ?_⟩
  rw [hι2_HQX, hinvD.2]; rfl

private lemma infL1_phi_data :
    ∃ (φInf uφ xPS yPS : PowerSeries AInfQ7) (hφ0 : PowerSeries.coeff 0 φInf = 0)
      (hφ_ne : φInf ≠ 0),
      PowerSeries.coeff 0 uφ ≠ 0 ∧
      φInf = PowerSeries.X * uφ ∧
      PowerSeries.coeff 0 xPS = xInf0 ∧
      PowerSeries.coeff 0 yPS = yInf0 ∧
      qfPoly xPS yPS 1 = 0 ∧
      (∀ q : ℚ_[7], ((laurentComp φInf hφ0 hφ_ne).comp ratFuncExpandQInf)
        (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C q)) =
        HahnSeries.C (AInfQ7.ofQ7 q)) ∧
      ((laurentComp φInf hφ0 hφ_ne).comp ratFuncExpandQInf)
        (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Polynomial.X) =
        HahnSeries.ofPowerSeries ℤ AInfQ7 yPS ∧
      (∀ q : RatFunc ℚ_[7], infL1Emb (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) q) =
        ((laurentComp φInf hφ0 hφ_ne).comp ratFuncExpandQInf) q) ∧
      infL1Emb (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7])) =
        HahnSeries.ofPowerSeries ℤ AInfQ7 xPS ∧
      HahnSeries.ofPowerSeries ℤ AInfQ7 (psDeriv φInf) =
        -HahnSeries.ofPowerSeries ℤ AInfQ7 (zInfPS * invDQInfPS) *
          infL1Emb (Stage2.Q_X_func ℚ_[7]) := by
  let ofPSA := HahnSeries.ofPowerSeries ℤ AInfQ7
  let invZInfPS : PowerSeries AInfQ7 := (isUnit_zInfPS).unit⁻¹.1
  have hinvZ_mul : zInfPS * invZInfPS = 1 := (isUnit_zInfPS).mul_val_inv
  have hinvZ0 : PowerSeries.coeff 0 invZInfPS = yInf0 := by
    have h0 := congrArg (PowerSeries.coeff 0) hinvZ_mul
    rw [ps_coeff_mul_eq_sum, Finset.sum_range_one, Nat.sub_zero, PowerSeries.coeff_one] at h0
    simp only [↓reduceIte] at h0
    have hz0 : PowerSeries.coeff 0 zInfPS = -1 - AInfQ7.alpha := by
      simp only [zInfPS, map_sub, PowerSeries.coeff_zero_X, PowerSeries.coeff_zero_eq_constantCoeff, map_one]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_uInfPS_zero]; ring
    rw [hz0] at h0
    calc PowerSeries.coeff 0 invZInfPS
        = 1 * PowerSeries.coeff 0 invZInfPS := (one_mul _).symm
      _ = (yInf0 * (-1 - AInfQ7.alpha)) * PowerSeries.coeff 0 invZInfPS := by rw [yInf0_mul_z0]
      _ = yInf0 * ((-1 - AInfQ7.alpha) * PowerSeries.coeff 0 invZInfPS) := mul_assoc _ _ _
      _ = yInf0 := by rw [h0, mul_one]
  let φInf : PowerSeries AInfQ7 := invZInfPS - PowerSeries.C yInf0
  have hφ0 : PowerSeries.coeff 0 φInf = 0 := by
    simp only [φInf, map_sub, hinvZ0, PowerSeries.coeff_zero_C, sub_self]
  have hφ1 : PowerSeries.coeff 1 φInf ≠ 0 := by
    have h1 := congrArg (PowerSeries.coeff 1) hinvZ_mul
    rw [ps_coeff_mul_eq_sum, Finset.sum_range_succ, Finset.sum_range_one,
      PowerSeries.coeff_one] at h1
    simp only [Nat.sub_zero, Nat.sub_self, Nat.one_ne_zero, ↓reduceIte] at h1
    have hz1 : PowerSeries.coeff 1 zInfPS ≠ 0 := by
      have h1s := congrArg Ser5Q7.s1 toSer5Q7_zInfPS
      change PowerSeries.coeff 1 zInfPS = ofAInfQ7 zSer.s1 at h1s
      rw [h1s]; intro h0
      have hc0 := congrArg AInfQ7.c0 h0
      simp only [ofAInfQ7, zSer, uSer, Ser5.varS, AInfQ7.zero_c0] at hc0
      norm_num [AInf.ofRat] at hc0
    have hy0_ne : yInf0 ≠ 0 := fun h0 => by
      have := yInf0_mul_z0; rw [h0, zero_mul] at this; exact zero_ne_one this
    intro hφ1_0
    have hinv1 : PowerSeries.coeff 1 invZInfPS = 0 := by
      simpa [φInf, PowerSeries.coeff_C] using hφ1_0
    rw [hinv1, hinvZ0, mul_zero, zero_add] at h1
    exact (mul_ne_zero hz1 hy0_ne) h1
  let uφ : PowerSeries AInfQ7 := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) φInf
  have huφ0 : PowerSeries.coeff 0 uφ ≠ 0 := by simpa [uφ] using hφ1
  have hφ_eq : φInf = PowerSeries.X * uφ := by
    apply PowerSeries.ext; intro n
    cases n with
    | zero => simp [hφ0]
    | succ k => simp [uφ, PowerSeries.coeff_succ_X_mul]
  have hφ_ne : φInf ≠ 0 := by
    rw [hφ_eq]; exact mul_ne_zero PowerSeries.X_ne_zero (fun h0 => huφ0 (by rw [h0, map_zero]))
  let ψInf : RatFunc ℚ_[7] →+* LaurentSeries AInfQ7 :=
    (laurentComp φInf hφ0 hφ_ne).comp ratFuncExpandQInf
  have hinvZL_eq : ofPSA invZInfPS = (ofPSA zInfPS)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right; rw [← map_mul, hinvZ_mul, map_one]
  have hψ_C : ∀ q : ℚ_[7], ψInf (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C q)) =
      HahnSeries.C (AInfQ7.ofQ7 q) := fun q => by
    change laurentComp φInf hφ0 hφ_ne (ratFuncExpandQInf _) = _
    rw [ratFuncExpandQInf_C, laurentComp_C]
  have hψ_X : ψInf (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Polynomial.X) = ofPSA invZInfPS := by
    change laurentComp φInf hφ0 hφ_ne (ratFuncExpandQInf (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Polynomial.X)) = _
    rw [ratFuncExpandQInf_X, map_add, laurentComp_C, laurentComp_single_one]
    simp [φInf, ofPSA]
  have hψ_eq_infL1 : ∀ q : RatFunc ℚ_[7],
      infL1Emb (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) q) = ψInf q := by
    have hpoly : ∀ p : Polynomial ℚ_[7],
        infL1Emb (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) p)) =
          ψInf (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) p) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 => simp only [map_add, ih1, ih2]
      | monomial k a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp only [map_mul, map_pow]
        have hC : infL1Emb (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7])
              (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C a))) =
            ψInf (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C a)) := by
          rw [hψ_C]; unfold infL1Emb; dsimp only
          rw [AdjoinRoot.lift_of, IsFractionRing.lift_algebraMap]; exact Polynomial.eval₂_C _ _
        have hX : infL1Emb (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7])
              (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Polynomial.X)) =
            ψInf (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Polynomial.X) := by
          rw [hψ_X, hinvZL_eq]
          have h1 : AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7])
              (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Polynomial.X) =
              algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7]) :=
            (Stage2.affToFuncField_of ℚ_[7] Polynomial.X).symm
          rw [h1, infL1Emb_affY, yInfPS, map_one, one_div]
        rw [hC, hX]
    intro q
    rcases IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial ℚ_[7])) q with ⟨⟨p, s⟩, rfl⟩
    dsimp only
    rw [IsFractionRing.mk'_eq_div (A := Polynomial ℚ_[7]) (K := RatFunc ℚ_[7]) s, map_div₀, map_div₀,
      map_div₀, hpoly p, hpoly s.1]
  let xPS : PowerSeries AInfQ7 := xInfPS * invZInfPS
  let yPS : PowerSeries AInfQ7 := invZInfPS
  have hQ_xy : qfPoly xPS yPS 1 = 0 := by
    have hhom := Stage2.qfPoly_homog zInfPS xPS yPS 1
    have hzx : zInfPS * xPS = xInfPS := by dsimp only [xPS]; rw [mul_left_comm, hinvZ_mul, mul_one]
    have hzy : zInfPS * yPS = yInfPS := by dsimp only [yPS]; rw [hinvZ_mul]; rfl
    rw [hzx, hzy, mul_one, qfPoly_uInfPS] at hhom
    have hmul := congrArg (invZInfPS ^ 4 * ·) hhom.symm
    rw [mul_zero, ← mul_assoc, ← mul_pow, mul_comm invZInfPS, hinvZ_mul, one_pow, one_mul] at hmul
    exact hmul
  have hxPS0 : PowerSeries.coeff 0 xPS = xInf0 := by
    rw [ps_coeff_mul_eq_sum, Finset.sum_range_one, Nat.sub_zero,
      show PowerSeries.coeff 0 xInfPS = AInfQ7.alpha from coeff_uInfPS_zero, hinvZ0]
    exact xInf0_eq_alpha_mul_yInf0.symm
  have hι1_root : infL1Emb (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7])) = ofPSA xPS := by
    have hr : AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7]) =
        algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7]) :=
      (Stage2.affToFuncField_root ℚ_[7]).symm
    rw [hr, infL1Emb_affX, div_eq_mul_inv, ← hinvZL_eq, ← map_mul]
  have hdφ : ofPSA (psDeriv φInf) =
      -ofPSA (zInfPS * invDQInfPS) * infL1Emb (Stage2.Q_X_func ℚ_[7]) := by
    have h1 := infL1_omega2_mul_Q_X
    rw [infL1Emb_affY, yInfPS, map_one, one_div, ← hinvZL_eq] at h1
    have h2 : laurentDeriv (ofPSA invZInfPS) = ofPSA (psDeriv φInf) := by
      rw [laurentDeriv_ofPS]; congr 1
      simp only [φInf, psDeriv_sub, psDeriv_C, sub_zero]
    rw [h2] at h1
    change ofPSA (zInfPS * invDQInfPS) * infL1Emb (Stage2.Q_X_func ℚ_[7]) = -ofPSA (psDeriv φInf) at h1
    linear_combination h1
  exact ⟨φInf, uφ, xPS, yPS, hφ0, hφ_ne, huφ0, hφ_eq, hxPS0, hinvZ0, hQ_xy,
    hψ_C, hψ_X, hψ_eq_infL1, hι1_root, hdφ⟩

/-- **Exact `L1 = 0` Fiber Trace Matching for Case (η)**:
For any `A, B ∈ V d ℤ_[7]` (`hB_inf`), `f_func = toFuncField A / toFuncField B` whose finite poles
all lie over `S_y` (`D_fin(affY) * f_func ∈ QfAffRing ℚ_[7]`):
`-AInfQ7.trace ((ratFuncExpandQInf (Tr (f_func^r * etaRatioFunc j / Q_X))).coeff (-1)) = resInfM3 (fInf.coeQ7 ^ r) j`! -/
theorem infL1_res_trace_eta (d : ℕ) (A B : Stage2.V d ℤ_[7])
    (hB_inf : toAInfF7 (evalV_Ser5Z7 d B).s0 ≠ ⟨0, 0, 0, 0⟩)
    (S_y : Finset ℚ_[7]) (M : ℕ)
    (hf_int : ∃ a : Stage2.QfAffRing ℚ_[7],
      algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
        (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (∏ y0 ∈ S_y, (Polynomial.X - Polynomial.C y0) ^ M)) *
        (Stage2.toFuncField d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) /
         Stage2.toFuncField d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B)) =
        algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) a)
    (r : ℕ) (j : Fin 3) :
    let f_func : Stage2.QfFuncField ℚ_[7] :=
      Stage2.toFuncField d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) /
      Stage2.toFuncField d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B)
    let fInf : Ser5Z7 := evalV_Ser5Z7 d A * Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf
    (-AInfQ7.trace ((ratFuncExpandQInf (Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
      (f_func ^ r * etaRatioFunc j / Stage2.Q_X_func ℚ_[7]))).coeff (-1))) =
      resInfM3 (fInf.coeQ7 ^ r) j := by
  intro f_func fInf
  rcases hf_int with ⟨af, haf⟩
  rcases infL1_phi_data with ⟨φInf, uφ, xPS, yPS, hφ0, hφ_ne, huφ0, hφ_eq,
    hxPS0, hyPS0, hQ_xy, hψ_C, hψ_X', hψ_eq_infL1, hι1_root, hdφ⟩
  let ofPSA := HahnSeries.ofPowerSeries ℤ AInfQ7
  let ψInf : RatFunc ℚ_[7] →+* LaurentSeries AInfQ7 :=
    (laurentComp φInf hφ0 hφ_ne).comp ratFuncExpandQInf
  let bPS : PowerSeries AInfQ7 := xPS - (yPS ^ 2 + 3)
  let cPS : PowerSeries AInfQ7 := xPS ^ 2 - (yPS ^ 2 + 3) * xPS + (yPS ^ 3 + 2 * yPS + 1)
  have hfac_poly : (Stage2.qfPolyY_ratFunc ℚ_[7]).map ψInf =
      (Polynomial.X - Polynomial.C (ofPSA xPS)) *
      (Polynomial.X ^ 2 + Polynomial.C (ofPSA bPS) * Polynomial.X + Polynomial.C (ofPSA cPS)) := by
    have h0 := congrArg ofPSA hQ_xy
    rw [Stage2.map_qfPoly, map_one, map_zero] at h0
    rw [map_qfPolyY_ratFunc ψInf, hψ_X']
    have hfac := qfPoly_cubic_factor (ofPSA xPS) (ofPSA yPS) h0
    simpa only [bPS, cPS, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] using hfac
  have hx0 : PowerSeries.constantCoeff xPS = xInf0 :=
    (congrFun PowerSeries.coeff_zero_eq_constantCoeff xPS).symm.trans hxPS0
  have hy0 : PowerSeries.constantCoeff yPS = yInf0 :=
    (congrFun PowerSeries.coeff_zero_eq_constantCoeff yPS).symm.trans hyPS0
  have hQrem_at_x0 : PowerSeries.constantCoeff (xPS ^ 2 + bPS * xPS + cPS) = ⟨-22, -35 / 2, -4, 8⟩ := by
    dsimp only [bPS, cPS]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hx0, hy0]
    exact qrem_at_inf0
  have hQrem_x0_ne : PowerSeries.constantCoeff (xPS ^ 2 + bPS * xPS + cPS) ≠ 0 := by
    rw [hQrem_at_x0]; intro h0; have hc0 := congrArg AInfQ7.c0 h0; norm_num at hc0
  have hcop_L : (ofPSA xPS) ^ 2 + ofPSA bPS * ofPSA xPS + ofPSA cPS ≠ 0 := by
    intro h0
    have h1 : xPS ^ 2 + bPS * xPS + cPS = 0 := ofPS_injective (by
      simpa [map_add, map_mul, map_pow] using h0)
    exact hQrem_x0_ne (by rw [h1, map_zero])
  -- Step 4: Split `ψInf (Tr (H / Q_X)) = infL1Emb (H / Q_X) + (ι2 (H / Q_X)).trace`!
  let ι2 : Stage2.QfFuncField ℚ_[7] →+* QuadAlg (LaurentSeries AInfQ7) (ofPSA bPS) (ofPSA cPS) :=
    QuadAlg.liftQfFuncField ψInf (ofPSA bPS) (ofPSA cPS) ⟨ofPSA xPS, hfac_poly⟩
  let H : Stage2.QfFuncField ℚ_[7] := f_func ^ r * etaRatioFunc j
  have htr_split : ψInf (Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (H / Stage2.Q_X_func ℚ_[7])) =
      infL1Emb (H / Stage2.Q_X_func ℚ_[7]) + (ι2 (H / Stage2.Q_X_func ℚ_[7])).trace :=
    trace_cubic_split_linear_quad ψInf (ofPSA xPS) (ofPSA bPS) (ofPSA cPS) hcop_L
      infL1Emb hψ_eq_infL1 hι1_root ι2
      (QuadAlg.liftQfFuncField_of ψInf (ofPSA bPS) (ofPSA cPS) ⟨ofPSA xPS, hfac_poly⟩)
      (QuadAlg.liftQfFuncField_root ψInf (ofPSA bPS) (ofPSA cPS) ⟨ofPSA xPS, hfac_poly⟩)
      (H / Stage2.Q_X_func ℚ_[7])
  -- Step 5: Apply `laurent_res_comp` on `φInf` (`e = 1`) + `infL1_quad_trace_mem_ofPS`!
  have hres_comp : (ratFuncExpandQInf (Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
        (H / Stage2.Q_X_func ℚ_[7]))).coeff (-1) =
      (ψInf (Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (H / Stage2.Q_X_func ℚ_[7])) *
        ofPSA (psDeriv φInf)).coeff (-1) := by
    have h := laurent_res_comp φInf hφ0 1 le_rfl uφ huφ0 (by simpa using hφ_eq)
      (ratFuncExpandQInf (Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (H / Stage2.Q_X_func ℚ_[7])))
    rw [Nat.cast_one, one_mul] at h; exact h.symm
  obtain ⟨sQ, hsQ⟩ := infL1_quad_trace_mem_ofPS xPS yPS hxPS0 hyPS0 hQ_xy ψInf hψ_C hψ_X'
    ι2 (QuadAlg.liftQfFuncField_of ψInf (ofPSA bPS) (ofPSA cPS) ⟨ofPSA xPS, hfac_poly⟩)
    (QuadAlg.liftQfFuncField_root ψInf (ofPSA bPS) (ofPSA cPS) ⟨ofPSA xPS, hfac_poly⟩)
    S_y M r j f_func af haf
  have hsQ' : (ι2 (H / Stage2.Q_X_func ℚ_[7])).trace * ofPSA (psDeriv φInf) =
      ofPSA (sQ * psDeriv φInf) := by
    rw [hsQ]; exact ((HahnSeries.ofPowerSeries ℤ AInfQ7).map_mul sQ (psDeriv φInf)).symm
  have h1 : infL1Emb (H / Stage2.Q_X_func ℚ_[7]) * ofPSA (psDeriv φInf) =
      -(infL1Emb H * ofPSA (zInfPS * invDQInfPS)) := by
    rw [hdφ, map_div₀]
    have hQX_ne : infL1Emb (Stage2.Q_X_func ℚ_[7]) ≠ 0 :=
      fun h0 => Stage2.Q_X_func_ne_zero ℚ_[7] (infL1Emb.injective (h0.trans (map_zero _).symm))
    calc infL1Emb H / infL1Emb (Stage2.Q_X_func ℚ_[7]) *
            (-ofPSA (zInfPS * invDQInfPS) * infL1Emb (Stage2.Q_X_func ℚ_[7]))
        = (infL1Emb H / infL1Emb (Stage2.Q_X_func ℚ_[7]) * infL1Emb (Stage2.Q_X_func ℚ_[7])) *
            (-ofPSA (zInfPS * invDQInfPS)) := by ring
      _ = infL1Emb H * (-ofPSA (zInfPS * invDQInfPS)) := by rw [div_mul_cancel₀ _ hQX_ne]
      _ = -(infL1Emb H * ofPSA (zInfPS * invDQInfPS)) := by ring
  have hcoeff : (ratFuncExpandQInf (Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
        (H / Stage2.Q_X_func ℚ_[7]))).coeff (-1) =
      -((infL1Emb H * ofPSA (zInfPS * invDQInfPS)).coeff (-1)) := by
    rw [hres_comp, htr_split, add_mul, HahnSeries.coeff_add, hsQ',
      ofPS_coeff_neg (sQ * psDeriv φInf) (by omega), add_zero, h1, HahnSeries.coeff_neg]
  have htr_neg : ∀ x : AInfQ7, AInfQ7.trace (-x) = -AInfQ7.trace x := fun x => by
    simp [AInfQ7.trace]; ring
  rw [hcoeff, htr_neg, neg_neg]
  exact infL1_res_eta_eq_resInfM3 d A B hB_inf r j

end BdmtvSplitCartan13.Stage4

end MergedPart1
