/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.PurityFiniteSetting.PurityFiniteSetting
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.NumberTheory.Padics.CoefficientExtensionFinite
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.NumberTheory.Padics.CoefficientExtensionSupplement
public import Mathlib.RingTheory.Ideal.Quotient.Index
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Affine.Space.AffineSpaceLinearTraceInvariance
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Algebra.CharP.Algebra

/-! # The positive finite coefficient twist in fixed-ring coordinates

The recorded intrinsic interface reexports signed finite twists as modules over a
coefficient ring sheaf. This module exposes their positive shifted presentation in
fixed-ring module sheaves, as required by the recorded finite exceptional functor.
The first line is the published root line mu_(l^n) tensor A; its d-th tensor power
with shift 2d is the published ordered affineLinearBaseCoefficient. No generator,
orientation or root of unity is chosen. The exponent l^n kills O_E/(varpi^n) at
every positive level, including levels not divisible by the ramification index.
The intrinsic signed, integral, rational and Qbar definitions are provided by
`WeilConjectures.SmoothPurity.Supporting.Coefficient.IntrinsicCoefficientTwists`.

## Main declarations

- `diagonalExponent`: a valid annihilator at every positive finite level.
- `diagonalTwistEtale`: the existing shifted positive root-line tensor power.
- `diagonalTwist`: its exact inverse image on the small pro-etale site.

## Implementation details

The extending absolute value of `l` is its `p`-adic norm, which is less than one, so `l` lies in
the maximal ideal `(varpi)` and `l^n ∈ (varpi)^n`; no divisibility condition on `n` is needed.
Since `l` differs from the characteristic `p`, its image in `k` is a unit, and so is its `n`th
power on global sections of any scheme over `k`.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
namespace WeilConjectures.PurityFiniteSetting

/-- Reuse finiteness of the actual positive coefficient quotient and its size lift. -/
instance diagonalCoefficientFinite (P : PurityFiniteSetting.{u}) : Finite P.Coefficient :=
  letI : Finite P.Ring := Padic.finite_coefficientExtensionRing
    P.coefficients.l P.extension P.level P.level_pos
  inferInstanceAs (Finite (ULift.{u + 1} P.Ring))

/-- Use the positive level itself as an annihilating l-power, without requiring the
ramification index to divide that level. -/
def diagonalExponent (P : PurityFiniteSetting.{u}) : ℕ := P.coefficients.l ^ P.level

/-- This l-power annihilates the actual coefficient quotient and its size lift. -/
theorem diagonalExponent_annihilates (P : PurityFiniteSetting.{u}) :
    (P.diagonalExponent : P.Coefficient) = 0 := by
  have h := (Padic.coefficientExtensionIntegers_dvr P.coefficients.l P.extension).choose_spec
  have hmem : (P.coefficients.l : Padic.coefficientExtensionIntegers
      P.coefficients.l P.extension) ∈
      Padic.coefficientExtensionMaximalIdeal P.coefficients.l P.extension := by
    apply (h.2.1 _).mpr
    change Padic.coefficientExtensionAbsoluteValue P.coefficients.l P.extension
      (P.coefficients.l : P.extension) < 1
    rw [← map_natCast (algebraMap (Padic P.coefficients.l) P.extension)]
    change spectralNorm (Padic P.coefficients.l) P.extension
      (algebraMap (Padic P.coefficients.l) P.extension P.coefficients.l) < 1
    rw [spectralNorm_extends]
    exact Padic.norm_p_lt_one
  have hgen : Ideal.span {(Padic.coefficientExtensionUniformizer
      P.coefficients.l P.extension)} =
      Padic.coefficientExtensionMaximalIdeal P.coefficients.l P.extension :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec
  apply ULift.down_injective
  change ((P.coefficients.l ^ P.level : ℕ) :
    Padic.coefficientExtensionIntegers P.coefficients.l P.extension ⧸
      Padic.coefficientExtensionIdeal P.coefficients.l P.extension P.level) = 0
  rw [← map_natCast (Ideal.Quotient.mk
    (Padic.coefficientExtensionIdeal P.coefficients.l P.extension P.level)),
    Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]
  change (P.coefficients.l : Padic.coefficientExtensionIntegers
    P.coefficients.l P.extension) ^ P.level ∈
      Ideal.span {(Padic.coefficientExtensionUniformizer P.coefficients.l P.extension)} ^
        P.level
  rw [hgen]
  exact Ideal.pow_mem_pow hmem P.level

/-- The same exponent is invertible on every k-scheme. -/
theorem diagonalExponent_isUnit (P : PurityFiniteSetting.{u}) {T : Scheme.{u}}
    (a : T ⟶ Spec (.of P.field.k)) : IsUnit (P.diagonalExponent : Γ(T, ⊤)) := by
  let : Fintype P.field.k₀ := Fintype.ofFinite _
  have : Fact P.field.p.Prime := ⟨P.field.prime⟩
  have : CharP P.field.k₀ P.field.p := charP_of_card_eq_prime_pow (by
    rw [← Nat.card_eq_fintype_card, P.field.card_base, P.field.cardinality_eq])
  have : CharP P.field.k P.field.p :=
    charP_of_injective_algebraMap' P.field.k₀ P.field.p
  have hl : IsUnit (P.coefficients.l : P.field.k) :=
    isUnit_iff_ne_zero.mpr (CharP.cast_ne_zero_of_ne_of_prime _
      (Fact.out : P.coefficients.l.Prime) P.coefficients.different.symm)
  let f := (Scheme.ΓSpecIso (CommRingCat.of P.field.k)).inv ≫ a.appTop
  simpa only [diagonalExponent, map_natCast, Nat.cast_pow] using
    (hl.map f.hom).pow P.level

/-- A(d)[2d] in the published ordered shifted-root-line presentation. Each factor
is mu_(l^n) tensor A, shifted by two; the zero-fold tensor is A in degree zero.
The finite line is the reduction of the roots-of-unity Tate line of the coefficient
conventions: extending mu_(l^n) to A is its usual finite-level presentation. -/
def diagonalTwistEtale (P : PurityFiniteSetting.{u}) (T : Scheme.{u}) (d : ℕ) :=
  Etale.affineLinearBaseCoefficient P.Coefficient P.diagonalExponent
    P.diagonalExponent_annihilates T d

/-- The same coefficient object on the actual small pro-etale site, using the
published comparison inverse image. The coefficient ring is the fixed quotient A. -/
def diagonalTwist (P : PurityFiniteSetting.{u}) (T : Scheme.{u}) (d : ℕ) :=
  (ProEtale.comparisonUpperStar (ModuleCat.{u + 1} P.Coefficient) T).mapDerivedCategory.obj
    (P.diagonalTwistEtale T d)

end WeilConjectures.PurityFiniteSetting
