import Mathlib
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D82
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D39

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenQuotientMod17.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open WeierstrassCurve

namespace MazurTorsion.XOneEighteenQuotientMod17

open WeierstrassCurve.Affine
  IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum
open MazurTorsion.XOneEighteenRealCubicQuotient

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

def integralRationalModel : WeierstrassCurve ℤ :=
  ⟨1, -1, 1, 25, 1⟩

theorem integralRationalModel_map_K :
    integralRationalModel.map (algebraMap ℤ K) = rationalModel := by
  ext <;> simp [integralRationalModel, rationalModel]

theorem integralRationalModel_discriminant :
    integralRationalModel.Δ = -1062882 := by
  norm_num [integralRationalModel, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

def intPrimeSeventeen : HeightOneSpectrum ℤ :=
  .ofPrime (p := Ideal.span {(17 : ℤ)})
    (Ideal.prime_span_singleton_iff.mpr
      (Nat.prime_iff_prime_int.mp (by decide)))

@[simp] theorem intPrimeSeventeen_asIdeal :
    intPrimeSeventeen.asIdeal = Ideal.span {(17 : ℤ)} :=
  rfl

noncomputable instance :
    DecidableEq (ℤ ⧸ intPrimeSeventeen.asIdeal) :=
  (Int.quotientSpanNatEquivZMod 17).toEquiv.decidableEq

instance integralRationalModel_red_isElliptic :
    (redCurve intPrimeSeventeen integralRationalModel).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  change
    (integralRationalModel.map
      (algebraMap ℤ (ℤ ⧸ intPrimeSeventeen.asIdeal))).Δ ≠ 0
  rw [Ne, WeierstrassCurve.map_Δ,
    Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem,
    intPrimeSeventeen_asIdeal,
    Ideal.mem_span_singleton]
  norm_num [integralRationalModel_discriminant]

def rationalModelModSeventeen : WeierstrassCurve (ZMod 17) :=
  ⟨1, -1, 1, 25, 1⟩

instance rationalModelModSeventeen_isElliptic :
    rationalModelModSeventeen.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  decide

noncomputable def residueSeventeenAlgEquiv :
    (ℤ ⧸ intPrimeSeventeen.asIdeal) ≃ₐ[ℤ] ZMod 17 :=
  AlgEquiv.ofRingEquiv
    (f := Int.quotientSpanNatEquivZMod 17) fun x ↦ by
      change (Int.quotientSpanNatEquivZMod 17 :
        (ℤ ⧸ Ideal.span {((17 : ℕ) : ℤ)}) →+* ZMod 17)
          (Ideal.Quotient.mk (Ideal.span {((17 : ℕ) : ℤ)}) x) =
            Int.castRingHom (ZMod 17) x
      simpa only [RingHom.comp_apply] using DFunLike.congr_fun
        (Int.quotientSpanNatEquivZMod_comp_Quotient_mk 17) x

private theorem baseChange_modSeventeen :
    ((integralRationalModel.toAffine ⁄ (ZMod 17)) :
      WeierstrassCurve _).toAffine =
        rationalModelModSeventeen.toAffine := by
  ext <;> decide +kernel

noncomputable def reducedPointEquiv :
    (redCurve intPrimeSeventeen integralRationalModel).Point ≃+
      rationalModelModSeventeen.toAffine.Point :=
  (Point.mapEquiv (W' := integralRationalModel.toAffine)
      residueSeventeenAlgEquiv).trans
    (Point.congr baseChange_modSeventeen)

noncomputable instance reducedPoint_finite :
    Finite (redCurve intPrimeSeventeen integralRationalModel).Point :=
  .of_equiv rationalModelModSeventeen.toAffine.Point
    reducedPointEquiv.symm.toEquiv

theorem card_reducedCurve_seventeen :
    Nat.card (redCurve intPrimeSeventeen integralRationalModel).Point = 21 := by
  calc
    Nat.card (redCurve intPrimeSeventeen integralRationalModel).Point =
        Fintype.card rationalModelModSeventeen.toAffine.Point :=
      (Nat.card_congr reducedPointEquiv.toEquiv).trans
        Nat.card_eq_fintype_card
    _ = 21 := by decide

theorem card_rationalModelModSeventeen :
    Fintype.card rationalModelModSeventeen.toAffine.Point = 21 := by
  decide

theorem reducedPoint_addOrderOf_dvd_twentyOne
    (P : (redCurve intPrimeSeventeen integralRationalModel).Point) :
    addOrderOf P ∣ 21 := by
  rw [← card_reducedCurve_seventeen]
  exact addOrderOf_dvd_natCard P

theorem addOrderOf_dvd_twentyOne
    (P : rationalModelModSeventeen.toAffine.Point) :
    addOrderOf P ∣ 21 := by
  simpa [card_rationalModelModSeventeen] using addOrderOf_dvd_natCard P

end MazurTorsion.XOneEighteenQuotientMod17
