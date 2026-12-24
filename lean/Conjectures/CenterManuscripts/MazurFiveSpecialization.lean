import Mathlib
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D01
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D26
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D81

/- Transport to the completion of the height-one prime of the integers,
   specialize on a good integral model, then use the order bound over F₅.
   The two representations of the local field are compared by the
   continuous equivalence in Mathlib.NumberTheory.Padics.HeightOneSpectrum. -/

namespace MFS
noncomputable section
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
def p : Nat.Primes := ⟨5,by decide⟩
abbrev v := (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm p
abbrev R := v.adicCompletionIntegers ℚ
abbrev K := v.adicCompletion ℚ
def e : Padic 5 ≃A[ℚ] K := Padic.adicCompletionEquiv ℤ p
def e₀ : PadicInt 5 ≃+* R := by
  letI : Algebra ℤ R := Ring.toIntAlgebra _
  exact (PadicInt.adicCompletionIntegersEquiv ℤ p).toAlgEquiv.toRingEquiv
end
end MFS

namespace MFS
noncomputable section

open IsLocalRing

def residueIso : IsLocalRing.ResidueField R ≃+* ZMod 5 :=
  (IsLocalRing.ResidueField.mapEquiv e₀.symm).trans PadicInt.residueField

private lemma maximal_eq : maximalIdeal R = Ideal.span {(5 : R)} := by
  rw [← IsLocalRing.map_ringEquiv_maximalIdeal e₀, PadicInt.maximalIdeal_eq_span_p,
    Ideal.map_span, Set.image_singleton, map_natCast]
  norm_num

theorem ram₁ : (5 : R) ∈ IsLocalRing.maximalIdeal R := by
  rw [maximal_eq, Ideal.mem_span_singleton]

theorem ram₂ : (5 : R) ∉ IsLocalRing.maximalIdeal R ^ (5-1) := by
  rw [maximal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hn : ¬ IsUnit (5 : R) := ram₁
  have hz : (5 : R) ≠ 0 := by
    intro he
    have contra := congrArg e₀.symm he
    apply (PadicInt.prime_p (p := 5)).ne_zero
    simpa only [map_ofNat, map_zero, Nat.cast_ofNat] using contra
  intro h
  have powdvd : (5 : R) ^ (5-1 : ℕ) ∣ (5 : R)^1 := by rwa [pow_one]
  have bad := (pow_dvd_pow_iff hz hn).mp powdvd
  omega

end
end MFS

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Sources MazurTorsion/PrimeOrder/FiniteFieldFive.lean and
   MazurTorsion/PrimeOrder/FiniteFieldFiveOrder.lean.
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   Modifications: merge the two files, replace imports with the verified
   point and variable-change modules, share a named primality instance,
   and update local instance declarations for version 4.36. -/

/-!
# The ten-point bound for short Weierstrass models over F_5

The formal-immersion route reduces the prime-order contradiction to a good
elliptic curve over `ZMod 5`.  After short-Weierstrass normalization, there
are only 25 coefficient pairs.  This file checks those models directly rather
than importing a general Hasse theorem.
-/

namespace MazurTorsion.PrimeOrder

private instance mfsPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The short Weierstrass equation `y² = x³ + a*x + b` over `F_5`. -/
def shortCurveFive (a b : ZMod 5) : WeierstrassCurve (ZMod 5) :=
  ⟨0, 0, 0, a, b⟩

/-- Every one of the 25 short Weierstrass models over `F_5` has at most ten
nonsingular projective points.  Singular coefficient pairs are harmless here:
`Affine.Point` retains only nonsingular points. -/
theorem card_shortCurveFive_le_ten (a b : ZMod 5) :
    Fintype.card (shortCurveFive a b).toAffine.Point ≤ 10 := by
  fin_cases a <;> fin_cases b <;> decide

/-- Every elliptic Weierstrass equation over `F_5` is point-group equivalent
to one of the 25 enumerated short models, so it has at most ten points. -/
theorem card_reductionAtFive_le_ten
    (W : WeierstrassCurve (ZMod 5)) [W.IsElliptic] :
    Nat.card W.toAffine.Point ≤ 10 := by
  let : Invertible (2 : ZMod 5) := invertibleOfNonzero (by decide)
  let : Invertible (3 : ZMod 5) := invertibleOfNonzero (by decide)
  let C : WeierstrassCurve.VariableChange (ZMod 5) := W.toShortNF
  let Wshort : WeierstrassCurve (ZMod 5) := C • W
  have : Wshort.IsElliptic := inferInstance
  have : Wshort.IsShortNF := by
    dsimp only [Wshort, C]
    infer_instance
  have hshort : Wshort = shortCurveFive Wshort.a₄ Wshort.a₆ := by
    ext <;> simp [shortCurveFive]
  let shortEquiv : Wshort.toAffine.Point ≃+
      (shortCurveFive Wshort.a₄ Wshort.a₆).toAffine.Point :=
    WeierstrassCurve.Affine.Point.congr hshort
  calc
    Nat.card W.toAffine.Point = Nat.card Wshort.toAffine.Point :=
      Nat.card_congr
        (WeierstrassCurve.Affine.Point.equivVariableChange W C).symm.toEquiv
    _ = Nat.card (shortCurveFive Wshort.a₄ Wshort.a₆).toAffine.Point :=
      Nat.card_congr shortEquiv.toEquiv
    _ = Fintype.card (shortCurveFive Wshort.a₄ Wshort.a₆).toAffine.Point :=
      Nat.card_eq_fintype_card
    _ ≤ 10 := card_shortCurveFive_le_ten Wshort.a₄ Wshort.a₆

/-- The finite enumeration bounds the additive order of every point on a
nonsingular short model. -/
theorem shortCurveFive_addOrderOf_le_ten (a b : ZMod 5)
    [(shortCurveFive a b).IsElliptic]
    (P : (shortCurveFive a b).toAffine.Point) :
    addOrderOf P ≤ 10 := by
  have hdvd : addOrderOf P ∣ Nat.card (shortCurveFive a b).toAffine.Point :=
    addOrderOf_dvd_natCard P
  calc
    addOrderOf P ≤ Nat.card (shortCurveFive a b).toAffine.Point :=
      Nat.le_of_dvd Nat.card_pos hdvd
    _ = Fintype.card (shortCurveFive a b).toAffine.Point :=
      Nat.card_eq_fintype_card
    _ ≤ 10 := card_shortCurveFive_le_ten a b

/-- A short elliptic model over `F_5` has no point whose exact order is at
least eleven. -/
theorem shortCurveFive_addOrderOf_ne_of_eleven_le (a b : ZMod 5)
    [(shortCurveFive a b).IsElliptic]
    (P : (shortCurveFive a b).toAffine.Point) (N : ℕ) (hN : 11 ≤ N) :
    addOrderOf P ≠ N := by
  intro horder
  have hle := shortCurveFive_addOrderOf_le_ten a b P
  omega

/-- No point on an elliptic curve over `F_5` has additive order at least
eleven.  The prime-order callback will obtain precisely such a point from
Néron specialization. -/
theorem zmod_five_addOrderOf_ne_of_eleven_le
    (W : WeierstrassCurve (ZMod 5)) [W.IsElliptic]
    (P : W.toAffine.Point) (N : ℕ) (hN : 11 ≤ N) :
    addOrderOf P ≠ N := by
  intro horder
  have hdvd : addOrderOf P ∣ Nat.card W.toAffine.Point :=
    addOrderOf_dvd_natCard P
  have hle : addOrderOf P ≤ 10 :=
    (Nat.le_of_dvd Nat.card_pos hdvd).trans
      (card_reductionAtFive_le_ten W)
  omega

end MazurTorsion.PrimeOrder

/- Adapted for arbitrary good integral models and an arbitrary residue
   isomorphism from completionPoint_addOrderOf_ne_of_eleven_le_of_hasGoodReductionAtFive
   in MazurTorsion/PrimeOrder/GoodReductionAtFive.lean,
   Vilin97/MazurTheorem, 9327963d4ec14fba49c7b14b004fd00707ffc2e9,
   Copyright (c) 2026 Vasily Ilin, Apache 2.0.
   Torsion specialization uses Michael Stoll's addOrderOf_adicRed
   in the verified MazurEighteenRationalLocus.D81 port. -/
namespace MFS
open scoped Classical
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem bound (h₁ : (5 : R) ∈ maximalIdeal R) (h₂ : (5 : R) ∉ maximalIdeal R ^ (5-1))
    (e₅ : ResidueField R ≃+* ZMod 5) (W₀ : WeierstrassCurve R) [W₀.IsElliptic]
    (P : (W₀.map (algebraMap R K)).toAffine.Point) (hN : 11 ≤ addOrderOf P) : False := by
  classical
  let : Algebra R (ZMod 5) := (e₅.toRingHom.comp (residue R)).toAlgebra
  let e₅Alg : ResidueField R ≃ₐ[R] ZMod 5 :=
    { e₅ with commutes' := fun _ => rfl }
  let W₅ : WeierstrassCurve (ZMod 5) := W₀.map (algebraMap R (ZMod 5))
  let : W₅.IsElliptic := by unfold W₅; infer_instance
  let A : (adicRedCurve W₀).Point ≃+ W₅.toAffine.Point :=
    Point.mapEquiv (W' := W₀.toAffine) e₅Alg
  have hP : IsOfFinAddOrder P := addOrderOf_pos_iff.mp (by omega)
  have he : W₀.map (algebraMap R K) = W₀.map (algebraMap R K) := rfl
  have hred : addOrderOf (adicRed he P) = addOrderOf P :=
    addOrderOf_adicRed he (show Nat.Prime 5 by decide) h₁ h₂ hP
  exact MazurTorsion.PrimeOrder.zmod_five_addOrderOf_ne_of_eleven_le
    W₅ (A (adicRed he P)) _ hN ((A.addOrderOf_eq _).trans hred)
end
end MFS

/-
The integral-model argument is adapted from Vasily Ilin, MazurTheorem,
MazurTorsion/PrimeOrder/GoodReductionAtFive.lean,
9327963d4ec14fba49c7b14b004fd00707ffc2e9.
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under the Apache 2.0 license.
-/
namespace MFS
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section


private theorem commute₅ (x : PadicInt 5) :
    algebraMap R K (e₀ x) = e (algebraMap (PadicInt 5) (Padic 5) x) :=
  PadicInt.coe_adicCompletionIntegersEquiv_apply ℤ p x

set_option maxHeartbeats 1600000 in
theorem lift [DecidableEq (Padic 5)] [DecidableEq K] (W : WeierstrassCurve (Padic 5)) [W.IsElliptic]
    (hg : W.HasGoodReduction (PadicInt 5)) (P : W.toAffine.Point) :
    ∃ (W₀ : WeierstrassCurve R) (_ : W₀.IsElliptic)
      (Q : (W₀.map (algebraMap R K)).toAffine.Point), addOrderOf Q = addOrderOf P := by
  classical
  let : W.HasGoodReduction (PadicInt 5) := hg
  let V := W.integralModel (PadicInt 5)
  have hW : V.map (algebraMap (PadicInt 5) (Padic 5)) = W := by
    simpa only [V, WeierstrassCurve.baseChange] using W.baseChange_integralModel_eq (PadicInt 5)
  let : (W.reduction (PadicInt 5)).IsElliptic :=
    (W.hasGoodReduction_iff_isElliptic_reduction (PadicInt 5)).mp hg
  let : V.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    apply (IsLocalRing.residue_ne_zero_iff_isUnit V.Δ).mp
    have hΔ := (W.reduction (PadicInt 5)).isUnit_Δ.ne_zero
    simpa only [WeierstrassCurve.reduction, WeierstrassCurve.map_Δ, V] using hΔ
  let : Algebra (Padic 5) K := e.toAlgEquiv.toRingEquiv.toRingHom.toAlgebra
  have hcomp : (algebraMap R K).comp e₀.toRingHom =
      (algebraMap (Padic 5) K).comp (algebraMap (PadicInt 5) (Padic 5)) :=
    RingHom.ext fun x => commute₅ x
  have hmap : (V.map e₀.toRingHom).map (algebraMap R K) = W.map (algebraMap (Padic 5) K) := by
    rw [WeierstrassCurve.map_map, hcomp, ← WeierstrassCurve.map_map, hW]
  refine ⟨V.map e₀.toRingHom, inferInstance, ?_⟩
  rw [hmap]
  let f := Algebra.ofId (Padic 5) K
  exact ⟨Point.map (W' := W.toAffine) f P,
    addOrderOf_injective _ (Point.map_injective (W' := W.toAffine) f) P⟩

end
end MFS

open scoped Classical in
set_option maxHeartbeats 1200000 in
theorem Conjectures.CenterManuscripts.MazurFiveSpecialization : (by
  classical
  exact letI : Fact (Nat.Prime 5) := ⟨by decide⟩; ∀ (W : WeierstrassCurve (Padic 5)) [W.IsElliptic], W.HasGoodReduction (PadicInt 5) → ∀ R : W.toAffine.Point, (addOrderOf R).Prime → 11 ≤ addOrderOf R → False) := by
  intro W hW hg P _ h
  obtain ⟨W₀,hW₀,Q,hQ⟩ := MFS.lift W hg P
  exact MFS.bound MFS.ram₁ MFS.ram₂ MFS.residueIso W₀ Q (by rw [hQ]; exact h)
