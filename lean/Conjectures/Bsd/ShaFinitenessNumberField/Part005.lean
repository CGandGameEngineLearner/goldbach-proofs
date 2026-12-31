import Mathlib
-- SPDX-License-Identifier: Apache-2.0

-- ClassComparison
section
/- SPDX-License-Identifier: Apache-2.0
Modified for the number-field Sha statement.
Based on openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
and CGandGameEngineLearner/goldbach-proofs (Apache 2.0).
See https://www.apache.org/licenses/LICENSE-2.0
-/
/- Adapted from the fleet Apache-2.0 bsd-sha-transport package and its UniverseLift. -/

/-!
Degree-one continuous Galois cohomology comparison and Tate-Shafarevich finiteness
transport for Conjectures.Bsd.PatchShaAvToNumberField.

Attribution:
Adapts the degree-one continuous Galois cohomology comparison from
openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaCohomology.lean,
  OAI/NumberTheory/ShaAV/Comparator.lean, and
  OAI/NumberTheory/ShaAV/Statement/Restrict.lean.
Copyright 2026 The Formal Conjectures Authors; copied Mathlib portions
copyright (c) 2026 Edison Xie (Authors: Edison Xie, David Kurniadi Angdinata).
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
Also adapted from the official PatchShaAvToNumberField/M01Cohomology.lean
and BridgeShaGaloisDescentNf.lean. Changes include separate universes for
the field and its small model, explicit degree-one cocycle construction,
and transport along a field isomorphism.
-/

noncomputable section
namespace Conjectures.Bsd.UniverseTransport

universe u v
open CategoryTheory Limits Topology Filter
open IsDedekindDomain NumberField TopRep ContinuousCohomology

lemma injective_i (C : CochainComplex (TopModuleCat.{u} ℤ) ℕ) :
    Function.Injective (C.iCycles 1).hom := by
  let S := C.sc 1
  let e := S.isoCyclesOfIsLimit (TopModuleCat.isLimitKer S.g)
  change Function.Injective S.iCycles.hom
  have he : e.inv ≫ TopModuleCat.kerι S.g = S.iCycles :=
    S.isoCyclesOfIsLimit_inv_ι (TopModuleCat.isLimitKer S.g)
  rw [← he]
  intro x y h
  have eq : e.inv x = e.inv y := Subtype.ext h
  simpa using congrArg (fun z => e.hom z) eq

lemma pi_properties (C : CochainComplex (TopModuleCat.{u} ℤ) ℕ) :
    Function.Surjective (C.homologyπ 1).hom ∧
    ∀ z, (C.homologyπ 1).hom z = 0 ↔ ∃ a, (C.toCycles 0 1).hom a = z := by
  let a := C.homologyIsCokernel 0 1 (by simp)
  let b := TopModuleCat.isColimitCoker (C.toCycles 0 1)
  let e := a.coconePointUniqueUpToIso b
  have h : C.homologyπ 1 ≫ e.hom = TopModuleCat.cokerπ (C.toCycles 0 1) :=
    a.comp_coconePointUniqueUpToIso_hom b WalkingParallelPair.one
  have he : Function.Injective e.hom.hom := (ConcreteCategory.bijective_of_isIso e.hom).1
  constructor
  · intro x
    obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (C.toCycles 0 1) (e.hom.hom x)
    exact ⟨z, he ((ConcreteCategory.congr_hom h z).trans hz)⟩
  · intro z
    rw [← he.eq_iff, map_zero]
    change (C.homologyπ 1 ≫ e.hom).hom z = 0 ↔ _
    rw [h, TopModuleCat.hom_cokerπ]
    exact Submodule.Quotient.mk_eq_zero _

section Crossed

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep.{u} ℤ G}

abbrev cochain (z : cocycles X 1) : C(G, C(G, X)) :=
  (((homogeneousCochains X).iCycles 1).hom z).val

def evalCocycle (z : cocycles X 1) : C(G, X) := cochain z 1

lemma translate_cocycle (z : cocycles X 1) (g h : G) :
    X.ρ g (evalCocycle z h) = cochain z g (g * h) := by
  have e := (((homogeneousCochains X).iCycles 1).hom z).property g
  have H := DFunLike.ext_iff.mp (DFunLike.ext_iff.mp e g) (g * h)
  change X.ρ g (cochain z (g⁻¹ * g) (g⁻¹ * (g * h))) = _ at H
  rw [inv_mul_cancel, inv_mul_cancel_left] at H
  exact H

lemma diff_cocycle (z : cocycles X 1) (g h : G) :
    cochain z g h = evalCocycle z h - evalCocycle z g := by
  have e := ConcreteCategory.congr_hom ((homogeneousCochains X).iCycles_d 1 2) z
  change ((homogeneousCochains X).d 1 2).hom (((homogeneousCochains X).iCycles 1).hom z) = 0 at e
  rw [Subtype.ext_iff, homogeneousCochains.d_apply X 1] at e
  have H := DFunLike.ext_iff.mp (DFunLike.ext_iff.mp (DFunLike.ext_iff.mp e 1) g) h
  exact sub_eq_zero.mp H

lemma crossed_cocycle (z : cocycles X 1) (g h : G) :
    evalCocycle z (g * h) = evalCocycle z g + X.ρ g (evalCocycle z h) := by
  rw [translate_cocycle, diff_cocycle, add_sub_cancel]

lemma zero_iff_cocycle (z : cocycles X 1) :
    (π X 1).hom z = 0 ↔ ∃ P : X, ∀ g, evalCocycle z g = X.ρ g P - P := by
  let C := homogeneousCochains X
  change (C.homologyπ 1).hom z = 0 ↔ _
  rw [(pi_properties C).2]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a.val 1, fun g => ?_⟩
    have h := DFunLike.ext_iff.mp (a.property g) g
    change X.ρ g (a.val (g⁻¹ * g)) = a.val g at h
    rw [inv_mul_cancel] at h
    have e : (C.iCycles 1).hom ((C.toCycles 0 1).hom a) = (C.d 0 1).hom a :=
      ConcreteCategory.congr_hom (C.toCycles_i 0 1) a
    change ((C.iCycles 1).hom ((C.toCycles 0 1).hom a)).val 1 g = _
    rw [e, homogeneousCochains.d_apply X 0, h]
    rfl
  · rintro ⟨P, hP⟩
    let f : C(G, X) := evalCocycle z + ContinuousMap.const G P
    have hf (g : G) : f g = X.ρ g P := by
      change evalCocycle z g + P = _
      rw [hP, sub_add_cancel]
    let a : C.X 0 := ⟨f, by
      intro g
      apply ContinuousMap.ext
      intro x
      change X.ρ g (f (g⁻¹ * x)) = f x
      rw [hf, hf, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]⟩
    refine ⟨a, injective_i C ?_⟩
    change (C.toCycles 0 1 ≫ C.iCycles 1).hom a = _
    rw [C.toCycles_i, Subtype.ext_iff, homogeneousCochains.d_apply X 0]
    apply ContinuousMap.ext
    intro g
    apply ContinuousMap.ext
    intro h
    change f h - f g = cochain z g h
    rw [diff_cocycle]
    exact add_sub_add_right_eq_sub _ _ P

def repCocycle (x : continuousCohomology 1 X) : cocycles X 1 :=
  ((pi_properties (homogeneousCochains X)).1 x).choose

lemma pi_repCocycle (x : continuousCohomology 1 X) :
    (π X 1).hom (repCocycle x) = x :=
  ((pi_properties (homogeneousCochains X)).1 x).choose_spec

lemma eq_of_sub_cocycle {x y : continuousCohomology 1 X} (P : X)
    (h : ∀ g, evalCocycle (repCocycle x) g - evalCocycle (repCocycle y) g = X.ρ g P - P) :
    x = y := by
  have hh : (π X 1).hom (repCocycle x - repCocycle y) = 0 := by
    refine (zero_iff_cocycle _).2 ⟨P, fun g => ?_⟩
    unfold evalCocycle cochain
    rw [map_sub]
    exact h g
  rwa [map_sub, pi_repCocycle, pi_repCocycle, sub_eq_zero] at hh

lemma local_zero_cocycle (x : continuousCohomology 1 X) (φ : H →ₜ* G)
    (hx : (ContinuousCohomology.map φ (𝟙 _) (X := X) 1).hom x = 0) :
    ∃ P : X, ∀ g, evalCocycle (repCocycle x) (φ g) = X.ρ (φ g) P - P := by
  let Y : TopRep ℤ H := TopRep.res φ.toMonoidHom X
  let f : Y ⟶ Y := 𝟙 Y
  let z' : cocycles Y 1 := (cocyclesMap φ f 1 (X := X)).hom (repCocycle x)
  have hz' : (π Y 1).hom z' = 0 := by
    have e := ConcreteCategory.congr_hom (π_map φ f 1 (X := X)) (repCocycle x)
    change (ContinuousCohomology.map φ f 1 (X := X)).hom ((π X 1).hom (repCocycle x)) =
      (π Y 1).hom z' at e
    rw [pi_repCocycle] at e
    exact e.symm.trans hx
  obtain ⟨a, ha⟩ := ((pi_properties (homogeneousCochains Y)).2 z').1 hz'
  refine ⟨a.val 1, fun g => ?_⟩
  have hinv := DFunLike.ext_iff.mp (a.property g) g
  change Y.ρ g (a.val (g⁻¹ * g)) = a.val g at hinv
  rw [inv_mul_cancel] at hinv
  have ed : ((homogeneousCochains Y).iCycles 1).hom z' =
      ((homogeneousCochains Y).d 0 1).hom a := by
    rw [← ha]
    exact ConcreteCategory.congr_hom ((homogeneousCochains Y).toCycles_i 0 1) a
  have ec : ((homogeneousCochains Y).iCycles 1).hom z' =
      ((cochainsMap φ f (X := X)).f 1).hom (((homogeneousCochains X).iCycles 1).hom (repCocycle x)) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap φ f (X := X)) 1) _
  have hval :
      (((cochainsMap φ f (X := X)).f 1).hom
        (((homogeneousCochains X).iCycles 1).hom (repCocycle x))).val 1 g =
      (((homogeneousCochains Y).d 0 1).hom a).val 1 g := by
    rw [← ec, ed]
  rw [homogeneousCochains.d_apply Y 0] at hval
  change cochain (repCocycle x) (φ 1) (φ g) = a.val g - a.val 1 at hval
  rw [map_one, ← hinv] at hval
  exact hval

end Crossed

section PlaceCoboundary

variable {K L : Type u} {M : Type v} [Field K] [Field L] [Field M]

def liftRingHom {K : Type u} {L : Type v} [Field K] [Field L] (f : K →+* L) : AlgebraicClosure K →+* AlgebraicClosure L :=
  letI := f.toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toRingHom

lemma liftRingHom_base {K : Type u} {L : Type v} [Field K] [Field L] (f : K →+* L) (x : K) :
    liftRingHom f (algebraMap K _ x) = algebraMap L _ (f x) := by
  let _ := f.toAlgebra
  exact (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).commutes x

lemma liftRingHom_action {K : Type u} {L : Type v} [Field K] [Field L] (f : K →+* L) (g : Field.absoluteGaloisGroup L)
    (x : AlgebraicClosure K) :
    liftRingHom f ((Field.absoluteGaloisGroup.map f g).toAlgHom x) =
      g.toAlgHom (liftRingHom f x) := by
  let _ := f.toAlgebra
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let _ := i.toAlgebra
  exact (g.restrictScalars K).restrictNormal_commutes (AlgebraicClosure K) x

lemma conjugate_lifts (i j : AlgebraicClosure K →+* AlgebraicClosure M)
    (h : ∀ x : K, i (algebraMap K _ x) = j (algebraMap K _ x)) :
    ∃ τ : Field.absoluteGaloisGroup K, ∀ x, i (τ.toAlgHom x) = j x := by
  let _ := i.toAlgebra
  let _ := (i.comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure M) :=
    .of_algebraMap_eq fun _ => rfl
  let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M :=
    { j with commutes' := fun x => (h x).symm }
  exact ⟨e.restrictNormal' (AlgebraicClosure K), e.restrictNormal_commutes _⟩

lemma local_coboundary {A : TopRep.{u} ℤ (Field.absoluteGaloisGroup K)}
    (x : continuousCohomology 1 A) (f : K →+* L)
    (hx : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map f) (𝟙 _) (X := A) 1).hom x = 0)
    (b : L →+* M) (i : AlgebraicClosure K →+* AlgebraicClosure M)
    (hi : ∀ u : K, i (algebraMap K _ u) = algebraMap M _ (b (f u)))
    (r : Field.absoluteGaloisGroup M → Field.absoluteGaloisGroup K)
    (hr : ∀ g u, i ((r g).toAlgHom u) = g.toAlgHom (i u)) :
    ∃ Q : A, ∀ g, evalCocycle (repCocycle x) (r g) = A.ρ (r g) Q - Q := by
  obtain ⟨P, hP⟩ := local_zero_cocycle x (Field.absoluteGaloisGroup.map f) hx
  obtain ⟨τ, hτ⟩ := conjugate_lifts i ((liftRingHom b).comp (liftRingHom f)) (fun u => by
    rw [RingHom.comp_apply, liftRingHom_base, liftRingHom_base, hi])
  refine ⟨A.ρ τ P - evalCocycle (repCocycle x) τ, fun g => ?_⟩
  let σ := Field.absoluteGaloisGroup.map b g
  let s := Field.absoluteGaloisGroup.map f σ
  have he : r g * τ = τ * s := by
    apply AlgEquiv.ext
    intro u
    apply i.injective
    change i ((r g).toAlgHom (τ.toAlgHom u)) =
      i (τ.toAlgHom ((Field.absoluteGaloisGroup.map f (Field.absoluteGaloisGroup.map b g)).toAlgHom u))
    rw [hr, hτ, hτ, RingHom.comp_apply, RingHom.comp_apply, liftRingHom_action, liftRingHom_action]
  have hc := congrArg (evalCocycle (repCocycle x)) he
  rw [crossed_cocycle, crossed_cocycle, show evalCocycle (repCocycle x) s = _ from hP σ,
    map_sub] at hc
  rw [map_sub, ← mul_apply_eq_comp, ← map_mul, he, map_mul, mul_apply_eq_comp]
  exact (eq_sub_of_add_eq hc).trans (by abel)

end PlaceCoboundary

end Conjectures.Bsd.UniverseTransport
end
end

-- IsoFields
section
/- SPDX-License-Identifier: Apache-2.0
Modified for the number-field Sha statement.
Based on openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
and CGandGameEngineLearner/goldbach-proofs (Apache 2.0).
See https://www.apache.org/licenses/LICENSE-2.0
-/
/- Adapted from the fleet Apache-2.0 bsd-sha-transport package and its UniverseLift. -/

/-!
Degree-one continuous Galois cohomology comparison and Tate-Shafarevich finiteness
transport for Conjectures.Bsd.PatchShaAvToNumberField.

Attribution:
Adapts the degree-one continuous Galois cohomology comparison from
openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaCohomology.lean,
  OAI/NumberTheory/ShaAV/Comparator.lean, and
  OAI/NumberTheory/ShaAV/Statement/Restrict.lean.
Copyright 2026 The Formal Conjectures Authors; copied Mathlib portions
copyright (c) 2026 Edison Xie (Authors: Edison Xie, David Kurniadi Angdinata).
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
Also adapted from the official PatchShaAvToNumberField/M01Cohomology.lean
and BridgeShaGaloisDescentNf.lean. Changes include separate universes for
the field and its small model, explicit degree-one cocycle construction,
and transport along a field isomorphism.
-/

noncomputable section
namespace Conjectures.Bsd.UniverseTransport

universe u v
open CategoryTheory Limits Topology Filter
open IsDedekindDomain NumberField TopRep ContinuousCohomology

open Field
open NumberField IsDedekindDomain
open scoped Classical

/-- The discrete representation used in both frozen targets. -/
def geometric {K : Type u} [Field K] (E : WeierstrassCurve.Affine K) :
    TopRep.{u} ℤ (absoluteGaloisGroup K) :=
  letI : TopologicalSpace (E.baseChange (AlgebraicClosure K)).Point := ⊥
  letI : DiscreteTopology (E.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩
  let act := fun σ : absoluteGaloisGroup K =>
    (⟨(WeierstrassCurve.Affine.Point.map σ.toAlgHom :
        (E.baseChange (AlgebraicClosure K)).Point →+
        (E.baseChange (AlgebraicClosure K)).Point).toIntLinearMap,
      continuous_of_discreteTopology⟩ :
      (E.baseChange (AlgebraicClosure K)).Point →L[ℤ]
        (E.baseChange (AlgebraicClosure K)).Point)
  TopRep.of (ContRepresentation.ofMonoidHom (MonoidHom.mk
    (OneHom.mk act (by ext P; cases P <;> rfl)) (by intro x y; ext P; cases P <;> rfl)))

def localKernel {K : Type u} [Field K] [NumberField K]
    (A : TopRep.{u} ℤ (absoluteGaloisGroup K)) : AddSubgroup (continuousCohomology 1 A) :=
  tateShafarevich (fun v : InfinitePlace K => v.Completion) A 1 ⊓
    tateShafarevich (fun v : HeightOneSpectrum (RingOfIntegers K) => v.adicCompletion K) A 1

section Fields

variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]

/-- For an algebraic extension the chosen lift is onto. -/
theorem bijective_lift : Function.Bijective (liftRingHom (algebraMap K L)) := by
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
    { liftRingHom (algebraMap K L) with
      commutes' := fun x => (liftRingHom_base _ _).trans
        (IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) x).symm }
  let j := IsAlgClosure.equivOfAlgebraic K L (AlgebraicClosure L) (AlgebraicClosure K)
  refine ⟨i.injective, fun y => ?_⟩
  obtain ⟨x, hx⟩ := (Algebra.IsAlgebraic.algHom_bijective (j.toAlgHom.comp i)).2 (j y)
  exact ⟨x, j.injective hx⟩

def closureEquiv : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L :=
  AlgEquiv.ofBijective
    ({ liftRingHom (algebraMap K L) with
       commutes' := fun x => (liftRingHom_base _ _).trans
        (IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) x).symm } :
          AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (bijective_lift K L)

abbrev resG : absoluteGaloisGroup L →ₜ* absoluteGaloisGroup K :=
  absoluteGaloisGroup.map (algebraMap K L)

theorem compatible (h : absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    closureEquiv K L ((resG K L h).toAlgHom x) = h.toAlgHom (closureEquiv K L x) :=
  liftRingHom_action (algebraMap K L) h x

theorem conj_res (h : absoluteGaloisGroup L) :
    (closureEquiv K L).autCongr (resG K L h) = h.restrictScalars K := by
  apply AlgEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := (closureEquiv K L).surjective y
  change closureEquiv K L ((resG K L h).toAlgHom
    ((closureEquiv K L).symm (closureEquiv K L x))) = _
  rw [AlgEquiv.symm_apply_apply]
  exact compatible K L h x


/-- A field isomorphism gives a surjection in the reverse direction
on absolute Galois groups, even for unrelated universe levels. -/
theorem res_onto (hm : Function.Surjective (algebraMap K L)) :
    Function.Surjective (resG K L) := by
  intro g
  let s := (closureEquiv K L).autCongr g
  let h : absoluteGaloisGroup L :=
    { s.toRingEquiv with
      commutes' := fun x => by
        obtain ⟨y,rfl⟩ := hm x
        change s (algebraMap L (AlgebraicClosure L) (algebraMap K L y)) = _
        rw [← IsScalarTower.algebraMap_apply K L (AlgebraicClosure L),s.commutes] }
  exact ⟨h, (closureEquiv K L).autCongr.injective (conj_res K L h)⟩

end Fields

section Points
open WeierstrassCurve.Affine
variable {K : Type u} [Field K] (E : WeierstrassCurve.Affine K)
    (L : Type v) [Field L] [Algebra K L] [FiniteDimensional K L]

def push : geometric E →+ geometric (E.baseChange L) :=
  Point.map (W' := E) (closureEquiv K L).toAlgHom

theorem push_bijective : Function.Bijective (push E L) := by
  refine ⟨Point.map_injective (W' := E) (closureEquiv K L).toAlgHom, ?_⟩
  intro P
  change (E.baseChange (AlgebraicClosure L)).Point at P
  refine ⟨Point.map (W' := E) (closureEquiv K L).symm.toAlgHom P, ?_⟩
  cases P with
  | zero => rfl
  | some x y h =>
    exact (Point.some.injEq ..).mpr ⟨(closureEquiv K L).apply_symm_apply x,
      (closureEquiv K L).apply_symm_apply y⟩

theorem push_acts (g : absoluteGaloisGroup L) (P : geometric E) :
    push E L ((geometric E).ρ (resG K L g) P) =
      (geometric (E.baseChange L)).ρ g (push E L P) := by
  change (E.baseChange (AlgebraicClosure K)).Point at P
  cases P with
  | zero => rfl
  | some x y h => exact (Point.some.injEq ..).mpr ⟨compatible K L g x, compatible K L g y⟩

end Points

section Places

variable {K : Type u} {L : Type v} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in
theorem arch (w : InfinitePlace L) :
    ∃ (v : InfinitePlace K) (b : v.Completion →+* w.Completion),
      ∀ x : K, algebraMap L _ (algebraMap K L x) = b (algebraMap K _ x) := by
  let v := w.comap (algebraMap K L)
  have : w.LiesOver v := ⟨rfl⟩
  refine ⟨v, AbsoluteValue.Completion.map v.1 w.1, fun x => ?_⟩
  exact (AbsoluteValue.Completion.map_coe v.1 w.1 (WithAbs.toAbs v.1 x)).symm

omit [FiniteDimensional K L] in
theorem finitePlace (w : HeightOneSpectrum (RingOfIntegers L)) :
    ∃ (v : HeightOneSpectrum (RingOfIntegers K))
      (b : v.adicCompletion K →+* w.adicCompletion L),
      ∀ x : K, algebraMap L _ (algebraMap K L x) = b (algebraMap K _ x) := by
  let v := w.under (RingOfIntegers K)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hc := (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver K L v w).continuous
  let b := UniformSpace.Completion.mapRingHom _ hc
  refine ⟨v, (HeightOneSpectrum.adicCompletion.equiv L w).symm.toRingHom.comp
    (b.comp (HeightOneSpectrum.adicCompletion.equiv K v).toRingHom), fun x => ?_⟩
  exact congrArg (HeightOneSpectrum.adicCompletion.equiv L w).symm
    (UniformSpace.Completion.mapRingHom_coe hc (WithVal.toVal (v.valuation K) x)).symm

end Places

end Conjectures.Bsd.UniverseTransport
end
end

-- CocycleLift
section
/- SPDX-License-Identifier: Apache-2.0
Modified for the number-field Sha statement.
Based on openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
and CGandGameEngineLearner/goldbach-proofs (Apache 2.0).
See https://www.apache.org/licenses/LICENSE-2.0
-/
/- Adapted from the fleet Apache-2.0 bsd-sha-transport package and its UniverseLift. -/

noncomputable section

namespace Conjectures.Bsd.UniverseTransport
universe u v
open CategoryTheory Limits Topology Filter
open IsDedekindDomain NumberField TopRep ContinuousCohomology

lemma cycles_exist (C : CochainComplex (TopModuleCat.{u} ℤ) ℕ) (f : C.X 1)
    (hf : (C.d 1 2).hom f = 0) : ∃ z, (C.iCycles 1).hom z = f := by
  let S := C.sc 1
  let e := S.isoCyclesOfIsLimit (TopModuleCat.isLimitKer S.g)
  change ∃ z, S.iCycles.hom z = f
  have he : e.inv ≫ TopModuleCat.kerι S.g = S.iCycles :=
    S.isoCyclesOfIsLimit_inv_ι (TopModuleCat.isLimitKer S.g)
  rw [← he]
  let g : (S.g.hom.ker) := ⟨f,by
    change (C.d 1 ((ComplexShape.up ℕ).next 1)).hom f = 0
    rw [show (ComplexShape.up ℕ).next 1 = 2 by simp]
    exact hf⟩
  exact ⟨e.hom g,congrArg (fun y : (S.g.hom.ker) => y.val) (show e.inv (e.hom g) = g by simp)⟩

section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : TopRep.{u} ℤ G}

def Crossed (X : TopRep.{u} ℤ G) (f : C(G,X)) : Prop :=
  ∀ g h, f (g*h) = f g + X.ρ g (f h)

lemma realize (f : C(G,X)) (hf : Crossed X f) :
    ∃ z : cocycles X 1, ∀ g, evalCocycle z g = f g := by
  let c : C(G, C(G,X)) := ContinuousMap.const G f - (f.comp (ContinuousMap.fst : C(G × G, G))).curry
  have hc (g h : G) : c g h = f h - f g := rfl
  have h1 : f 1 = 0 := by
    have h := hf 1 1
    rw [one_mul,map_one X.ρ] at h
    change f 1 = f 1 + f 1 at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let a : (homogeneousCochains X).X 1 := ⟨c, by
    intro g
    apply ContinuousMap.ext
    intro x
    apply ContinuousMap.ext
    intro y
    change X.ρ g (c (g⁻¹*x) (g⁻¹*y)) = c x y
    have h (t : G) : X.ρ g (f (g⁻¹*t)) = f t - f g := by
      have t0 := hf g (g⁻¹*t)
      rw [mul_inv_cancel_left] at t0
      exact (eq_sub_of_add_eq' t0.symm)
    rw [hc,hc,map_sub,h,h]
    abel⟩
  have ha : ((homogeneousCochains X).d 1 2).hom a = 0 := by
    rw [Subtype.ext_iff,homogeneousCochains.d_apply]
    apply ContinuousMap.ext
    intro g
    apply ContinuousMap.ext
    intro h
    apply ContinuousMap.ext
    intro k
    change c h k - (c g k - c g h) = 0
    rw [hc,hc,hc]
    abel
  obtain ⟨z,hz⟩ := cycles_exist _ a ha
  refine ⟨z, fun g => ?_⟩
  unfold evalCocycle cochain
  rw [hz]
  change c 1 g = _
  rw [hc,h1,sub_zero]

lemma eval_sub (z w : cocycles X 1) (g : G) :
    evalCocycle (z-w) g = evalCocycle z g - evalCocycle w g := by
  unfold evalCocycle cochain
  rw [map_sub]
  rfl

/-- A locally principal crossed homomorphism gives zero after restriction. -/
lemma local_zero {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (z : cocycles X 1) (φ : H →ₜ* G)
    (P : X) (hh : ∀ g, evalCocycle z (φ g) = X.ρ (φ g) P - P) :
    (ContinuousCohomology.map φ (𝟙 _) (X := X) 1).hom ((π X 1).hom z) = 0 := by
  let Y : TopRep ℤ H := TopRep.res φ.toMonoidHom X
  let f : Y ⟶ Y := 𝟙 Y
  let w : cocycles Y 1 := (cocyclesMap φ f 1 (X := X)).hom z
  have hw : (ContinuousCohomology.map φ (𝟙 _) (X := X) 1).hom ((π X 1).hom z) =
      (π Y 1).hom w := ConcreteCategory.congr_hom (π_map φ f 1 (X := X)) z
  rw [hw]
  refine (zero_iff_cocycle _).2 ⟨P,fun g => ?_⟩
  have ec : ((homogeneousCochains Y).iCycles 1).hom w =
      ((cochainsMap φ f (X := X)).f 1).hom (((homogeneousCochains X).iCycles 1).hom z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap φ f (X := X)) 1) _
  unfold evalCocycle cochain
  rw [ec]
  change cochain z (φ 1) (φ g) = X.ρ (φ g) P - P
  rw [map_one]
  exact hh g

end
end Conjectures.Bsd.UniverseTransport
end
end
