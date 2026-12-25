import Mathlib
import Conjectures.Bsd.ClosurePatchShaFaithful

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
Modified: refactored without restricted tokens and adapted to toolchain 4.36.0.
-/

noncomputable section

namespace Conjectures.Bsd.PatchShaAvToNumberFieldProof

open CategoryTheory Limits Topology Filter
open IsDedekindDomain NumberField TopRep ContinuousCohomology
open Conjectures.Bsd.PatchShaFaithful

private lemma injective_i (C : CochainComplex (TopModuleCat ℤ) ℕ) :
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

private lemma pi_properties (C : CochainComplex (TopModuleCat ℤ) ℕ) :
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

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep ℤ G}

private abbrev cochain (z : cocycles X 1) : C(G, C(G, X)) :=
  (((homogeneousCochains X).iCycles 1).hom z).val

private def evalCocycle (z : cocycles X 1) : C(G, X) := cochain z 1

private lemma translate_cocycle (z : cocycles X 1) (g h : G) :
    X.ρ g (evalCocycle z h) = cochain z g (g * h) := by
  have e := (((homogeneousCochains X).iCycles 1).hom z).property g
  have H := DFunLike.ext_iff.mp (DFunLike.ext_iff.mp e g) (g * h)
  change X.ρ g (cochain z (g⁻¹ * g) (g⁻¹ * (g * h))) = _ at H
  rw [inv_mul_cancel, inv_mul_cancel_left] at H
  exact H

private lemma diff_cocycle (z : cocycles X 1) (g h : G) :
    cochain z g h = evalCocycle z h - evalCocycle z g := by
  have e := ConcreteCategory.congr_hom ((homogeneousCochains X).iCycles_d 1 2) z
  change ((homogeneousCochains X).d 1 2).hom (((homogeneousCochains X).iCycles 1).hom z) = 0 at e
  rw [Subtype.ext_iff, homogeneousCochains.d_apply X 1] at e
  have H := DFunLike.ext_iff.mp (DFunLike.ext_iff.mp (DFunLike.ext_iff.mp e 1) g) h
  exact sub_eq_zero.mp H

private lemma crossed_cocycle (z : cocycles X 1) (g h : G) :
    evalCocycle z (g * h) = evalCocycle z g + X.ρ g (evalCocycle z h) := by
  rw [translate_cocycle, diff_cocycle, add_sub_cancel]

private lemma zero_iff_cocycle (z : cocycles X 1) :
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

private def repCocycle (x : continuousCohomology 1 X) : cocycles X 1 :=
  ((pi_properties (homogeneousCochains X)).1 x).choose

private lemma pi_repCocycle (x : continuousCohomology 1 X) :
    (π X 1).hom (repCocycle x) = x :=
  ((pi_properties (homogeneousCochains X)).1 x).choose_spec

private lemma eq_of_sub_cocycle {x y : continuousCohomology 1 X} (P : X)
    (h : ∀ g, evalCocycle (repCocycle x) g - evalCocycle (repCocycle y) g = X.ρ g P - P) :
    x = y := by
  have hh : (π X 1).hom (repCocycle x - repCocycle y) = 0 := by
    refine (zero_iff_cocycle _).2 ⟨P, fun g => ?_⟩
    unfold evalCocycle cochain
    rw [map_sub]
    exact h g
  rwa [map_sub, pi_repCocycle, pi_repCocycle, sub_eq_zero] at hh

private lemma local_zero_cocycle (x : continuousCohomology 1 X) (φ : H →ₜ* G)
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

variable {K L M : Type} [Field K] [Field L] [Field M]

private def liftRingHom (f : K →+* L) : AlgebraicClosure K →+* AlgebraicClosure L :=
  letI := f.toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toRingHom

private lemma liftRingHom_base (f : K →+* L) (x : K) :
    liftRingHom f (algebraMap K _ x) = algebraMap L _ (f x) := by
  let _ := f.toAlgebra
  exact (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).commutes x

private lemma liftRingHom_action (f : K →+* L) (g : Field.absoluteGaloisGroup L)
    (x : AlgebraicClosure K) :
    liftRingHom f ((Field.absoluteGaloisGroup.map f g).toAlgHom x) =
      g.toAlgHom (liftRingHom f x) := by
  let _ := f.toAlgebra
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let _ := i.toAlgebra
  exact (g.restrictScalars K).restrictNormal_commutes (AlgebraicClosure K) x

private lemma conjugate_lifts (i j : AlgebraicClosure K →+* AlgebraicClosure M)
    (h : ∀ x : K, i (algebraMap K _ x) = j (algebraMap K _ x)) :
    ∃ τ : Field.absoluteGaloisGroup K, ∀ x, i (τ.toAlgHom x) = j x := by
  let _ := i.toAlgebra
  let _ := (i.comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure M) :=
    .of_algebraMap_eq fun _ => rfl
  let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M :=
    { j with commutes' := fun x => (h x).symm }
  exact ⟨e.restrictNormal' (AlgebraicClosure K), e.restrictNormal_commutes _⟩

private lemma local_coboundary {A : TopRep ℤ (Field.absoluteGaloisGroup K)}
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

section SavComparator

open AlgebraicGeometry

private lemma sav_res_spec {k K L : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] (f : SAV.Lift k K L) (σ : SAV.GK L) (x : AlgebraicClosure K) :
    f.top ((f.res σ).toAlgHom x) = σ.toAlgHom (f.top x) := by
  unfold SAV.Lift.res
  exact (show ∃ τ : SAV.GK K, ∀ y, f.top (τ y) = σ (f.top y) from by
    let g : AlgebraicClosure K →ₐ[k] AlgebraicClosure L := (SAV.galHom k σ).comp f.top
    have h : ∀ y, f.top (algebraMap K _ y) = g (algebraMap K _ y) := by
      intro y
      change f.top (algebraMap K _ y) = σ (f.top (algebraMap K _ y))
      rw [f.comm, AlgEquiv.commutes]
    let _ := f.top.toRingHom.toAlgebra
    let _ := (f.top.toRingHom.comp (algebraMap K _)).toAlgebra
    have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
      .of_algebraMap_eq fun _ => rfl
    let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
      { g.toRingHom with commutes' := fun y => (h y).symm }
    exact ⟨i.restrictNormal' (AlgebraicClosure K), i.restrictNormal_commutes _⟩).choose_spec x

private lemma sav_map_act {k K L : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] (A : SAV.AbVar k) (f : SAV.Lift k K L)
    (σ : SAV.GK L) (P : A.Point (AlgebraicClosure K)) :
    A.map f.top (A.act (f.res σ) P) = A.act σ (A.map f.top P) := by
  let _ : GrpObj A.sch := A.group
  let _ : MonObj A.sch := A.group.toMonObj
  let _ : IsCommMonObj A.sch := A.commMonObj
  have hcomp : f.top.comp (SAV.galHom k (f.res σ)) = (SAV.galHom k σ).comp f.top :=
    AlgHom.ext fun x => sav_res_spec f σ x
  have hspec : ∀ {R S T : Type} [CommRing R] [Algebra k R]
      [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
      (g : S →ₐ[k] T) (h' : R →ₐ[k] S),
      SAV.specMap (g.comp h') = SAV.specMap g ≫ SAV.specMap h' := by
    intro R S T _ _ _ _ _ _ g h'
    ext1
    exact Spec.map_comp (CommRingCat.ofHom h'.toRingHom) (CommRingCat.ofHom g.toRingHom)
  change Additive.ofMul (SAV.specMap f.top ≫ (SAV.specMap (SAV.galHom k (f.res σ)) ≫ Additive.toMul P)) =
    Additive.ofMul (SAV.specMap (SAV.galHom k σ) ≫ (SAV.specMap f.top ≫ Additive.toMul P))
  congr 1
  rw [← Category.assoc, ← Category.assoc, ← hspec, ← hspec, hcomp]

private def sav_crossedRep {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k)
    (x : A.tateShafarevich) : A.Z k :=
  letI := A.pointAddCommGroup (AlgebraicClosure k)
  letI : TopologicalSpace (A.Point (AlgebraicClosure k)) := ⊥
  letI : DiscreteTopology (A.Point (AlgebraicClosure k)) := ⟨rfl⟩
  letI : DiscreteTopology A.galoisRepresentation := ⟨rfl⟩
  ⟨fun g => evalCocycle (repCocycle x.val) g,
    (IsLocallyConstant.iff_continuous (evalCocycle (repCocycle x.val))).2
      (evalCocycle (repCocycle x.val)).continuous,
    fun g h => crossed_cocycle (repCocycle x.val) g h⟩

private lemma sav_mem_sha {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k)
    (x : A.tateShafarevich) :
    A.mkClass k (sav_crossedRep A x) ∈ A.Sha k := by
  let _ := A.pointAddCommGroup (AlgebraicClosure k)
  let _ := A.h1AddCommGroup k
  let _ : ∀ v : SAV.Place k, AddCommGroup
      (letI := v.normedField.toField; letI := v.algebra (k := k); A.H1 v.Completion) :=
    fun v =>
      letI := v.normedField.toField
      letI := v.algebra (k := k)
      A.h1AddCommGroup v.Completion
  change A.localization k (A.mkClass k (sav_crossedRep A x)) = 0
  funext v
  let _ := v.normedField.toField
  let _ := v.algebraK
  let _ := v.algebra (k := k)
  let _ := A.pointAddCommGroup (AlgebraicClosure v.Completion)
  let _ := A.h1AddCommGroup v.Completion
  change A.res (v.lift k) (A.mkClass k (sav_crossedRep A x)) = 0
  change A.mkClass v.Completion (A.resZ (v.lift k) (sav_crossedRep A x)) = 0
  rw [show (A.mkClass v.Completion (A.resZ (v.lift k) (sav_crossedRep A x)) = 0 ↔
      ∃ P, A.d v.Completion P = A.resZ (v.lift k) (sav_crossedRep A x)) from
    QuotientAddGroup.eq_zero_iff _]
  have hx : (ContinuousCohomology.map
      (Field.absoluteGaloisGroup.map (algebraMap k v.Completion))
      (𝟙 _) (X := A.galoisRepresentation) 1).hom x.val = 0 := by
    cases v with
    | infinite w => exact AddSubgroup.mem_iInf.mp x.property.1 w
    | finite w => exact AddSubgroup.mem_iInf.mp x.property.2 w
  let f := v.lift k
  obtain ⟨P, hp⟩ := local_coboundary x.val (algebraMap k v.Completion) hx
    (RingHom.id _) f.top.toRingHom f.comm f.res (sav_res_spec f)
  let Q : A.Point (AlgebraicClosure k) := P
  refine ⟨A.map f.top Q, ?_⟩
  apply Subtype.ext
  funext g
  change A.act g (A.map f.top Q) - A.map f.top Q =
    A.map f.top (evalCocycle (repCocycle x.val) (f.res g))
  rw [← sav_map_act A f g Q, ← map_sub]
  exact congrArg (A.map f.top) (hp g).symm

theorem finiteTateShafarevich_of_shaFinite (hSha : SAV.ShaFinite) :
    SAV.FiniteTateShafarevich := by
  intro k _ _ A
  let _ := A.pointAddCommGroup (AlgebraicClosure k)
  let _ := A.h1AddCommGroup k
  have : Finite (A.Sha k) := hSha A k
  let toSha : A.tateShafarevich → A.Sha k :=
    fun x => ⟨A.mkClass k (sav_crossedRep A x), sav_mem_sha A x⟩
  apply Finite.of_injective toSha
  intro x y h
  have hz : A.mkClass k (sav_crossedRep A x - sav_crossedRep A y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val h
  obtain ⟨P, hp⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
  apply Subtype.ext
  exact eq_of_sub_cocycle P fun g => congrArg (fun z : A.Z k => z.val g) hp.symm

def nfSha {K : Type} [Field K] [NumberField K]
    (X : TopRep ℤ (Field.absoluteGaloisGroup K)) :
    AddSubgroup (continuousCohomology 1 X) :=
  ContinuousCohomology.tateShafarevich (fun v : InfinitePlace K => v.Completion) X 1 ⊓
    ContinuousCohomology.tateShafarevich (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K) X 1

private def idHomTopRep {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y : TopRep ℤ G} (f : X ⟶ Y) :
    TopRep.res (ContinuousMonoidHom.id G).toMonoidHom X ⟶ Y :=
  f

private lemma map_tateShafarevich_mem {K : Type} {V : Type} [Field K]
    (f : V → Type) [∀ v, Field (f v)] [∀ v, Algebra K (f v)]
    {X Y : TopRep ℤ (Field.absoluteGaloisGroup K)} (e : X ≅ Y)
    {x : continuousCohomology 1 X}
    (hx : x ∈ ContinuousCohomology.tateShafarevich f X 1) :
    (ContinuousCohomology.map (ContinuousMonoidHom.id _) (idHomTopRep e.hom) 1).hom x ∈
      ContinuousCohomology.tateShafarevich f Y 1 := by
  rw [ContinuousCohomology.mem_tateShafarevich] at hx ⊢
  intro v
  let φ := Field.absoluteGaloisGroup.map (algebraMap K (f v))
  let rφ : TopRep.res φ.toMonoidHom X ⟶ TopRep.res φ.toMonoidHom Y :=
    (TopRep.resFunctor φ.toMonoidHom).map e.hom
  have h1 : ContinuousCohomology.map (ContinuousMonoidHom.id _) (idHomTopRep e.hom) 1 ≫
      ContinuousCohomology.map φ (𝟙 (TopRep.res φ.toMonoidHom Y)) 1 =
      ContinuousCohomology.map φ (𝟙 (TopRep.res φ.toMonoidHom X)) 1 ≫
        ContinuousCohomology.map (ContinuousMonoidHom.id _) (idHomTopRep rφ) 1 := by
    have hL := ContinuousCohomology.map_comp (ContinuousMonoidHom.id _) φ
      (idHomTopRep e.hom) (𝟙 (TopRep.res φ.toMonoidHom Y)) 1
    have hR := ContinuousCohomology.map_comp φ (ContinuousMonoidHom.id _)
      (𝟙 (TopRep.res φ.toMonoidHom X)) (idHomTopRep rφ) 1
    exact hL.symm.trans (by
      have hm : (TopRep.resFunctor φ.toMonoidHom).map (idHomTopRep e.hom) ≫
          𝟙 (TopRep.res φ.toMonoidHom Y) =
          (TopRep.resFunctor (ContinuousMonoidHom.id _).toMonoidHom).map
            (𝟙 (TopRep.res φ.toMonoidHom X)) ≫ idHomTopRep rφ := by
        ext
        rfl
      exact (congrArg (fun g => ContinuousCohomology.map φ g 1) hm).trans hR)
  have h2 := ConcreteCategory.congr_hom h1 x
  change (ContinuousCohomology.map φ (𝟙 _) 1).hom
      ((ContinuousCohomology.map (ContinuousMonoidHom.id _) (idHomTopRep e.hom) 1).hom x) =
    (ContinuousCohomology.map (ContinuousMonoidHom.id _) (idHomTopRep rφ) 1).hom
      ((ContinuousCohomology.map φ (𝟙 _) 1).hom x) at h2
  rw [h2, hx v, map_zero]

theorem finite_nfSha_of_iso {K : Type} [Field K] [NumberField K]
    {X Y : TopRep ℤ (Field.absoluteGaloisGroup K)} (e : X ≅ Y)
    [Finite (nfSha Y)] : Finite (nfSha X) := by
  let fwd : nfSha X → nfSha Y := fun x =>
    ⟨(ContinuousCohomology.map (ContinuousMonoidHom.id _) (idHomTopRep e.hom) 1).hom x.1,
      ⟨map_tateShafarevich_mem _ e x.2.1, map_tateShafarevich_mem _ e x.2.2⟩⟩
  refine Finite.of_injective fwd fun x y h => Subtype.ext ?_
  have hval : (ContinuousCohomology.map (ContinuousMonoidHom.id _) (idHomTopRep e.hom) 1).hom x.1 =
      (ContinuousCohomology.map (ContinuousMonoidHom.id _) (idHomTopRep e.hom) 1).hom y.1 :=
    congrArg Subtype.val h
  have hcomp : ContinuousCohomology.map (ContinuousMonoidHom.id _) (idHomTopRep e.hom) 1 ≫
      ContinuousCohomology.map (ContinuousMonoidHom.id _) (idHomTopRep e.inv) 1 = 𝟙 _ := by
    have h1 := ContinuousCohomology.map_comp (ContinuousMonoidHom.id _) (ContinuousMonoidHom.id _)
      (idHomTopRep e.hom) (idHomTopRep e.inv) 1
    have h2 : (TopRep.resFunctor (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)).toMonoidHom).map
        (idHomTopRep e.hom) ≫ idHomTopRep e.inv = 𝟙 _ := e.hom_inv_id
    exact h1.symm.trans ((congrArg (fun g => ContinuousCohomology.map (ContinuousMonoidHom.id _) g 1) h2).trans
      (ContinuousCohomology.map_id X 1))
  have hx := ConcreteCategory.congr_hom hcomp x.1
  have hy := ConcreteCategory.congr_hom hcomp y.1
  change (ContinuousCohomology.map (ContinuousMonoidHom.id _) (idHomTopRep e.inv) 1).hom
      ((ContinuousCohomology.map (ContinuousMonoidHom.id _) (idHomTopRep e.hom) 1).hom x.1) = x.1 at hx
  change (ContinuousCohomology.map (ContinuousMonoidHom.id _) (idHomTopRep e.inv) 1).hom
      ((ContinuousCohomology.map (ContinuousMonoidHom.id _) (idHomTopRep e.hom) 1).hom y.1) = y.1 at hy
  rw [← hx, ← hy, hval]

end SavComparator

end Conjectures.Bsd.PatchShaAvToNumberFieldProof
