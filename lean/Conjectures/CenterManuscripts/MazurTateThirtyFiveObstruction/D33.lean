import Mathlib
import Conjectures.CenterManuscripts.MazurTateThirtyFiveObstruction.D03
import Conjectures.CenterManuscripts.MazurTateThirtyFiveObstruction.D04
import Conjectures.CenterManuscripts.MazurTateThirtyFiveObstruction.D32

/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
/- Adapted from Vilin97/MazurTheorem 9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source EllipticCurves/ReductionAtPrime.lean
   Original EllipticCurves sources by Michael Stoll at
   3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f.
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port revises the dependencies, visibility, names and proofs for 4.36. -/

section

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing WithZero

namespace WeierstrassCurve.Affine

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R) {E : Affine K} {W₀ : WeierstrassCurve R}
  (hE : W₀.map (algebraMap R K) = E)

noncomputable abbrev redCurve (W₀ : WeierstrassCurve R) : Affine (R ⧸ v.asIdeal) :=
  ((W₀.toAffine ⁄ (R ⧸ v.asIdeal)) : WeierstrassCurve _).toAffine

include hE in

lemma map_baseChange_adicCompletionIntegers :
    (W₀.map (algebraMap R (v.adicCompletionIntegers K))).map
        (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))
      = ((E ⁄ (v.adicCompletion K)) : WeierstrassCurve _).toAffine := by
  rw [← hE]
  change _ = (W₀.map (algebraMap R K)).map (algebraMap K (v.adicCompletion K))
  rw [map_map, map_map, ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]

private lemma valued_algebraMap (x : K) :
    Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x :=
  v.valuedAdicCompletion_eq_valuation' x

private lemma not_exp_two_le {x : K} (hx : v.valuation K x ≤ 1) :
    ¬ exp (2 : ℤ) ≤ Valued.v (algebraMap K (v.adicCompletion K) x) := by
  rw [valued_algebraMap v]
  intro hc
  exact absurd (hx.trans_lt (lt_of_lt_of_le (by rw [← exp_zero]; exact exp_lt_exp.mpr (by lia))
    hc)) (lt_irrefl _)

private lemma natCast_mem_maximalIdeal_pow_iff {p k : ℕ} :
    (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K) ^ k ↔
      (p : R) ∈ v.asIdeal ^ k := by
  rw [show ((p : ℕ) : v.adicCompletionIntegers K)
      = algebraMap R (v.adicCompletionIntegers K) (p : R) from (map_natCast _ p).symm,
    algebraMap_mem_maximalIdeal_pow_iff]

private lemma natCast_mem_maximalIdeal {p : ℕ} (hpmem : (p : R) ∈ v.asIdeal) :
    (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K) := by
  have h1 := (natCast_mem_maximalIdeal_pow_iff (K := K) v (p := p) (k := 1)).mpr
    (by rwa [pow_one])
  rwa [pow_one] at h1

include hE in

lemma valuation_le_one_of_equation {x y : K} (hxy : E.Equation x y)
    (hx : v.valuation K x ≤ 1) : v.valuation K y ≤ 1 := by
  have hW := map_baseChange_adicCompletionIntegers v hE
  have hEq : (((E ⁄ (v.adicCompletion K)) : WeierstrassCurve _).toAffine).Equation
      (algebraMap K (v.adicCompletion K) x) (algebraMap K (v.adicCompletion K) y) :=
    Equation.map (algebraMap K (v.adicCompletion K)) hxy
  have h := (integral_of_not_mem hW hEq (not_exp_two_le v hx)).2
  rwa [valued_algebraMap v] at h

include hE in

lemma equation_residueHom {x y : K} (hxy : E.Equation x y) (hx : v.valuation K x ≤ 1)
    (hy : v.valuation K y ≤ 1) :
    (redCurve v W₀).Equation (residueHom v ⟨x, hx⟩) (residueHom v ⟨y, hy⟩) := by

  have hinj : Function.Injective (algebraMap ((v.valuation K).integer) K) :=
    Subtype.val_injective
  have hcurveK : ((W₀.map (algebraMap R (v.valuation K).integer)).toAffine).map
      (algebraMap ((v.valuation K).integer) K) = E := by
    change (W₀.map (algebraMap R (v.valuation K).integer)).map
      (algebraMap ((v.valuation K).integer) K) = E
    rw [WeierstrassCurve.map_map, ← IsScalarTower.algebraMap_eq R ((v.valuation K).integer) K]
    exact hE
  have hOeq : ((W₀.map (algebraMap R (v.valuation K).integer)).toAffine).Equation
      (⟨x, hx⟩ : (v.valuation K).integer) ⟨y, hy⟩ := by
    refine ((W₀.map (algebraMap R (v.valuation K).integer)).toAffine.map_equation
      hinj _ _).mp ?_
    rw [hcurveK]
    exact hxy

  have hcurveRes : ((W₀.map (algebraMap R (v.valuation K).integer)).toAffine).map
      (residueHom v) = redCurve v W₀ := by
    change (W₀.map (algebraMap R (v.valuation K).integer)).map (residueHom v)
      = W₀.map (algebraMap R (R ⧸ v.asIdeal))
    rw [WeierstrassCurve.map_map]
    exact congrArg W₀.map (RingHom.ext fun r ↦ v.residueHom_algebraMap r)
  have h := Equation.map (residueHom v) hOeq
  rwa [hcurveRes] at h

include hE in

lemma nonsingular_residueHom [(redCurve v W₀).IsElliptic] {x y : K} (hxy : E.Equation x y)
    (hx : v.valuation K x ≤ 1) (hy : v.valuation K y ≤ 1) :
    (redCurve v W₀).Nonsingular (residueHom v ⟨x, hx⟩) (residueHom v ⟨y, hy⟩) :=
  (redCurve v W₀).equation_iff_nonsingular.mp (equation_residueHom v hE hxy hx hy)

section

variable [(redCurve v W₀).IsElliptic]

include hE in

noncomputable def red : E.Point → (redCurve v W₀).Point
  | .zero => 0
  | .some x y h =>
      if hx : v.valuation K x ≤ 1 then
        .some (residueHom v ⟨x, hx⟩)
          (residueHom v ⟨y, valuation_le_one_of_equation v hE h.left hx⟩)
          (nonsingular_residueHom v hE h.left hx (valuation_le_one_of_equation v hE h.left hx))
      else 0

@[simp] lemma red_zero : red v hE (0 : E.Point) = 0 := rfl

include hE in

lemma red_some_of_le {x y : K} {h : E.Nonsingular x y} (hx : v.valuation K x ≤ 1) :
    red v hE (.some x y h)
      = .some (residueHom v ⟨x, hx⟩)
          (residueHom v ⟨y, valuation_le_one_of_equation v hE h.left hx⟩)
          (nonsingular_residueHom v hE h.left hx (valuation_le_one_of_equation v hE h.left hx)) :=
  dif_pos hx

include hE in

lemma red_some_of_not_le {x y : K} {h : E.Nonsingular x y} (hx : ¬ v.valuation K x ≤ 1) :
    red v hE (.some x y h) = 0 :=
  dif_neg hx

end

section Transport

noncomputable local instance instAlgebraResidueFieldAdicCompletionIntegers :
    Algebra R (ResidueField (v.adicCompletionIntegers K)) :=
  ((IsLocalRing.residue (v.adicCompletionIntegers K)).comp
    (algebraMap R (v.adicCompletionIntegers K))).toAlgebra

noncomputable local instance instAlgebraResidueFieldOverIdealQuotient :
    Algebra (R ⧸ v.asIdeal) (ResidueField (v.adicCompletionIntegers K)) :=
  (v.residueFieldEquivAdicCompletionIntegers (K := K)).toRingHom.toAlgebra

local instance : IsScalarTower R (R ⧸ v.asIdeal) (ResidueField (v.adicCompletionIntegers K)) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ (v.residueFieldEquivAdicCompletionIntegers_mk r).symm

local instance : IsScalarTower R R (ResidueField (v.adicCompletionIntegers K)) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private noncomputable def residueFieldAlgHom :
    (R ⧸ v.asIdeal) →ₐ[R] ResidueField (v.adicCompletionIntegers K) :=
  { (v.residueFieldEquivAdicCompletionIntegers (K := K)).toRingHom with
    commutes' := fun r ↦ v.residueFieldEquivAdicCompletionIntegers_mk r }

private lemma baseChange_redCurve :
    ((W₀.toAffine ⁄ (ResidueField (v.adicCompletionIntegers K))) : WeierstrassCurve _).toAffine
      = adicRedCurve (W₀.map (algebraMap R (v.adicCompletionIntegers K))) := by
  change W₀.map (algebraMap R (ResidueField (v.adicCompletionIntegers K)))
    = (W₀.map (algebraMap R (v.adicCompletionIntegers K))).map
        (IsLocalRing.residue (v.adicCompletionIntegers K))
  rw [map_map]
  rfl

private lemma valued_sub_algebraMap_eq (a : R) (x : K)
    (hx : Valued.v (algebraMap K (v.adicCompletion K) x) ≤ 1) :
    Valued.v ((algebraMap R (v.adicCompletionIntegers K) a
          - (⟨algebraMap K (v.adicCompletion K) x, hx⟩ : v.adicCompletionIntegers K) :
          v.adicCompletionIntegers K) : v.adicCompletion K) =
      v.valuation K (algebraMap R K a - x) := by
  calc
    Valued.v ((algebraMap R (v.adicCompletionIntegers K) a
          - (⟨algebraMap K (v.adicCompletion K) x, hx⟩ : v.adicCompletionIntegers K) :
          v.adicCompletionIntegers K) : v.adicCompletion K)
        = Valued.v (algebraMap K (v.adicCompletion K) (algebraMap R K a - x)) := by
            congr 1
            change algebraMap K (v.adicCompletion K) (algebraMap R K a)
              - algebraMap K (v.adicCompletion K) x = _
            rw [map_sub]
    _ = v.valuation K (algebraMap R K a - x) :=
      v.valuedAdicCompletion_eq_valuation' _

private lemma residue_algebraMap_eq_of_valuation_sub_lt (a : R) (x : K)
    (hx : Valued.v (algebraMap K (v.adicCompletion K) x) ≤ 1)
    (hax : v.valuation K (algebraMap R K a - x) < 1) :
    IsLocalRing.residue (v.adicCompletionIntegers K)
        (algebraMap R (v.adicCompletionIntegers K) a) =
      IsLocalRing.residue (v.adicCompletionIntegers K)
        ⟨algebraMap K (v.adicCompletion K) x, hx⟩ := by
  refine Ideal.Quotient.eq.mpr ?_
  refine (Valuation.mem_maximalIdeal_iff
    (v := (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰))).mpr ?_
  rw [valued_sub_algebraMap_eq v a x hx]
  exact hax

private lemma residueFieldAlgHom_residueHom {x : K} (hx : v.valuation K x ≤ 1)
    (hx' : Valued.v (algebraMap K (v.adicCompletion K) x) ≤ 1) :
    residueFieldAlgHom v (residueHom v ⟨x, hx⟩)
      = IsLocalRing.residue (v.adicCompletionIntegers K)
          ⟨algebraMap K (v.adicCompletion K) x, hx'⟩ := by
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hx 1
  have ha1 : v.valuation K (algebraMap R K a - x) < 1 := lt_of_lt_of_eq ha Units.val_one
  calc
    residueFieldAlgHom v (residueHom v ⟨x, hx⟩) =
        residueFieldAlgHom v (Ideal.Quotient.mk v.asIdeal a) :=
      congrArg (residueFieldAlgHom v) (residueHom_eq v ha1)
    _ = IsLocalRing.residue (v.adicCompletionIntegers K)
        (algebraMap R (v.adicCompletionIntegers K) a) :=
      v.residueFieldEquivAdicCompletionIntegers_mk a
    _ = IsLocalRing.residue (v.adicCompletionIntegers K)
        ⟨algebraMap K (v.adicCompletion K) x, hx'⟩ :=
      residue_algebraMap_eq_of_valuation_sub_lt v a x hx' ha1

section

variable [DecidableEq (R ⧸ v.asIdeal)]

private noncomputable def resPointHom
    [DecidableEq (ResidueField (v.adicCompletionIntegers K))] :
    (redCurve v W₀).Point →+
      (adicRedCurve (W₀.map (algebraMap R (v.adicCompletionIntegers K)))).Point :=
  (Point.congr (baseChange_redCurve v)).toAddMonoidHom.comp
    (Point.map (W' := W₀.toAffine) (residueFieldAlgHom (K := K) v))

private lemma resPointHom_injective
    [DecidableEq (ResidueField (v.adicCompletionIntegers K))] :
    Function.Injective (resPointHom (K := K) v (W₀ := W₀)) := fun a b h ↦ by
  have h' : (Point.congr (baseChange_redCurve v))
        ((Point.map (W' := W₀.toAffine) (residueFieldAlgHom (K := K) v)) a)
      = (Point.congr (baseChange_redCurve v))
        ((Point.map (W' := W₀.toAffine) (residueFieldAlgHom (K := K) v)) b) := h
  exact Point.map_injective (residueFieldAlgHom (K := K) v)
    ((Point.congr (baseChange_redCurve v)).injective h')

end

variable [(redCurve v W₀).IsElliptic]

private local instance isElliptic_map_adicCompletionIntegers :
    (W₀.map (algebraMap R (v.adicCompletionIntegers K))).IsElliptic := by
  have hΔ : Ideal.Quotient.mk v.asIdeal W₀.Δ ≠ 0 := by
    have h1 : IsUnit ((W₀.map (algebraMap R (R ⧸ v.asIdeal))).Δ) := (redCurve v W₀).isUnit_Δ
    rw [map_Δ] at h1
    exact h1.ne_zero
  rw [isElliptic_iff, map_Δ]
  refine (residue_ne_zero_iff_isUnit _).mp fun h0 ↦ ?_
  exact hΔ ((v.residueFieldEquivAdicCompletionIntegers (K := K)).injective
    (by rw [v.residueFieldEquivAdicCompletionIntegers_mk, h0, map_zero]; rfl))

private lemma isElliptic_baseChange_adicCompletion [E.IsElliptic] :
    (((E ⁄ (v.adicCompletion K)) : WeierstrassCurve _).toAffine).IsElliptic :=
  inferInstanceAs ((E.map (algebraMap K (v.adicCompletion K))).IsElliptic)

variable [DecidableEq (R ⧸ v.asIdeal)] [DecidableEq K]

include hE in

private lemma adicRed_pointMap [DecidableEq (v.adicCompletion K)]
    [DecidableEq (ResidueField (v.adicCompletionIntegers K))] (P : E.Point) :
    adicRed (map_baseChange_adicCompletionIntegers v hE)
        (E.pointMap (v.adicCompletion K) P)
      = resPointHom v (red v hE P) := by
  match P with
  | .zero =>
      change adicRed (map_baseChange_adicCompletionIntegers v hE)
        (E.pointMap (v.adicCompletion K) 0) = resPointHom v (red v hE 0)
      rw [red_zero, map_zero, map_zero, adicRed_zero]
  | .some x y h =>
      rw [pointMap_some]
      by_cases hx : v.valuation K x ≤ 1
      ·
        rw [red_some_of_le v hE hx, adicRed_some_of_not_mem _ (not_exp_two_le v hx)]
        rw [resPointHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, Point.map_some,
          Point.congr_some, Point.some.injEq]
        exact ⟨(residueFieldAlgHom_residueHom v hx _).symm,
          (residueFieldAlgHom_residueHom v _ _).symm⟩
      ·
        have hx' : exp (2 : ℤ) ≤ Valued.v (algebraMap K (v.adicCompletion K) x) := by
          by_contra h2
          refine hx ?_
          have h1 := (integral_of_not_mem (map_baseChange_adicCompletionIntegers v hE)
            (Equation.map (algebraMap K (v.adicCompletion K)) h.left) h2).1
          rwa [valued_algebraMap v] at h1
        rw [red_some_of_not_le v hE hx, map_zero, adicRed_some_of_mem _ hx']

variable [E.IsElliptic] [CharZero K]

include hE in

lemma red_add (P Q : E.Point) : red v hE (P + Q) = red v hE P + red v hE Q := by
  classical
  have := isElliptic_baseChange_adicCompletion v (E := E)
  apply resPointHom_injective (K := K) v
  rw [map_add, ← adicRed_pointMap v hE, ← adicRed_pointMap v hE, ← adicRed_pointMap v hE,
    map_add, adicRed_add]

include hE in

noncomputable def redHom : E.Point →+ (redCurve v W₀).Point :=
  AddMonoidHom.mk' (red v hE) (red_add v hE)

@[simp] lemma coe_redHom : ⇑(redHom v hE) = red v hE := rfl

omit [DecidableEq (R ⧸ v.asIdeal)] in
include hE in

lemma eq_zero_of_isOfFinAddOrder_of_red_eq_zero {p : ℕ} (hp : p.Prime)
    (hpmem : (p : R) ∈ v.asIdeal) (hpram : (p : R) ∉ v.asIdeal ^ (p - 1)) {P : E.Point}
    (hP : IsOfFinAddOrder P) (h0 : red v hE P = 0) : P = 0 := by
  classical
  have := isElliptic_baseChange_adicCompletion v (E := E)
  have h0' : adicRed (map_baseChange_adicCompletionIntegers v hE)
      (E.pointMap (v.adicCompletion K) P) = 0 := by
    rw [adicRed_pointMap v hE, h0, map_zero]
  have hmem := natCast_mem_maximalIdeal (K := K) v hpmem
  have hP0 := eq_zero_of_isOfFinAddOrder_of_adicRed_eq_zero
    (map_baseChange_adicCompletionIntegers v hE) hp hmem
    (fun hc ↦ hpram ((natCast_mem_maximalIdeal_pow_iff (K := K) v).mp hc))
    (AddMonoidHom.isOfFinAddOrder _ hP) h0'
  exact pointMap_injective E (v.adicCompletion K) (hP0.trans (map_zero _).symm)

include hE in

lemma nsmul_eq_zero_of_red_nsmul_eq_zero {p : ℕ} (hp : p.Prime) (hpmem : (p : R) ∈ v.asIdeal)
    (hpram : (p : R) ∉ v.asIdeal ^ (p - 1)) {P : E.Point} (hP : IsOfFinAddOrder P) {m : ℕ}
    (h : m • red v hE P = 0) : m • P = 0 :=
  eq_zero_of_isOfFinAddOrder_of_red_eq_zero v hE hp hpmem hpram hP.nsmul
    (by simpa only [← coe_redHom v hE, map_nsmul] using h)

include hE in

lemma addOrderOf_red {p : ℕ} (hp : p.Prime) (hpmem : (p : R) ∈ v.asIdeal)
    (hpram : (p : R) ∉ v.asIdeal ^ (p - 1)) {P : E.Point} (hP : IsOfFinAddOrder P) :
    addOrderOf (red v hE P) = addOrderOf P := by
  classical
  have := isElliptic_baseChange_adicCompletion v (E := E)
  have hmem := natCast_mem_maximalIdeal (K := K) v hpmem
  calc addOrderOf (red v hE P)
      = addOrderOf (resPointHom v (red v hE P)) :=
        (addOrderOf_injective _ (resPointHom_injective (K := K) v) _).symm
    _ = addOrderOf (adicRed (map_baseChange_adicCompletionIntegers v hE)
          (E.pointMap (v.adicCompletion K) P)) := by rw [adicRed_pointMap v hE]
    _ = addOrderOf (E.pointMap (v.adicCompletion K) P) :=
        addOrderOf_adicRed (map_baseChange_adicCompletionIntegers v hE) hp hmem
          (fun hc ↦ hpram ((natCast_mem_maximalIdeal_pow_iff (K := K) v).mp hc))
          (AddMonoidHom.isOfFinAddOrder _ hP)
    _ = addOrderOf P := addOrderOf_injective _ (pointMap_injective E (v.adicCompletion K)) P

omit [DecidableEq (R ⧸ v.asIdeal)] in
include hE in

lemma addOrderOf_dvd_natCard_red {p : ℕ} (hp : p.Prime) (hpmem : (p : R) ∈ v.asIdeal)
    (hpram : (p : R) ∉ v.asIdeal ^ (p - 1)) {P : E.Point} (hP : IsOfFinAddOrder P) :
    addOrderOf P ∣ Nat.card (redCurve v W₀).Point := by
  classical
  rw [← addOrderOf_red v hE hp hpmem hpram hP]
  exact addOrderOf_dvd_natCard _

end Transport

end WeierstrassCurve.Affine

end
