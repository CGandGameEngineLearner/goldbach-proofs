/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Ringed.RingedEtaleOriginWitness
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Automorphisms of a finite constant pro-étale ring sheaf

Let `Λ` be a finite commutative ring. Sections of the constant sheaf of rings `Λ` on the
pro-étale site of a scheme `T` are the continuous functions to `Λ` (with the discrete topology).
An automorphism `σ` of this sheaf is therefore given pointwise by ring automorphisms of `Λ`
which depend locally constantly on the point of `T`. Consequently there is a decomposition of
the unit of the global sections into orthogonal idempotents `e τ`, indexed by ring automorphisms
`τ` of `Λ`, such that `σ` acts on constant sections as `τ` on the part cut out by `e τ`.

## Main statements

* `AlgebraicGeometry.Scheme.exists_idempotents_etaleOriginRing_iso`
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme

variable {T : Scheme.{u}} {Λ : Type (u + 1)} [CommRing Λ]

section Sections

variable (T Λ) [TopologicalSpace Λ] [IsTopologicalRing Λ]

/-- The presheaf of continuous `Λ`-valued functions on the pro-étale site. -/
private def continuousCommRingPresheaf : T.ProEtᵒᵖ ⥤ CommRingCat.{u + 1} where
  obj V := CommRingCat.of C(V.unop.left, Λ)
  map h := CommRingCat.ofHom
    (ContinuousMap.compRightAlgHom Λ Λ h.unop.left.base.hom).toRingHom
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Constant sections as continuous functions. -/
private def constantToContinuous :
    (Functor.const T.ProEtᵒᵖ).obj (CommRingCat.of Λ) ⟶ continuousCommRingPresheaf T Λ where
  app V := CommRingCat.ofHom (ContinuousMap.C : Λ →+* C(V.unop.left, Λ))
  naturality _ _ h := by ext; rfl

private theorem continuousCommRingPresheaf_isSheaf :
    Presheaf.IsSheaf (ProEt.topology T) (continuousCommRingPresheaf T Λ) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget (ProEt.topology T)
    (continuousCommRingPresheaf T Λ) (CategoryTheory.forget CommRingCat.{u + 1})]
  exact (ProEt.forget T ⋙ Over.forget T).op_comp_isSheaf_of_isSheaf
    (ProEt.topology T) proetaleTopology (continuousMapPresheaf Λ)
    ((isSheaf_fpqcTopology_continuousMapPresheaf Λ).of_le
      proetaleTopology_le_fpqcTopology)

variable [DiscreteTopology Λ]

omit [DiscreteTopology Λ] in
private theorem constantToContinuous_locallyInjective :
    Presheaf.IsLocallyInjective (ProEt.topology T) (constantToContinuous T Λ) where
  equalizerSieve_mem {V} a b h := by
    classical
    by_cases he : IsEmpty V.unop.left
    · let _ := he
      exact (ProEt.topology T).superset_covering bot_le
        (ProEt.bot_mem_topology V.unop)
    · obtain ⟨x⟩ := not_isEmpty_iff.mp he
      have hab : a = b := congrArg (fun f : C(V.unop.left, Λ) ↦ f x) h
      subst b
      simp

private theorem constantToContinuous_locallySurjective :
    Presheaf.IsLocallySurjective (ProEt.topology T) (constantToContinuous T Λ) where
  imageSieve_mem {V} f := by
    classical
    change C(V.left, Λ) at f
    let U (x : V.left) : V.left.Opens :=
      ⟨f ⁻¹' {f x}, (isOpen_discrete {f x}).preimage f.continuous⟩
    let W (x : V.left) : T.ProEt := ProEt.mk ((U x).ι ≫ V.hom)
    let i (x : V.left) : W x ⟶ V :=
      MorphismProperty.Over.homMk (U x).ι rfl
    have hm : Presieve.ofArrows W i ∈ ProEt.precoverage T V := by
      change (Presieve.ofArrows W i).map (ProEt.forget T ⋙ Over.forget T) ∈
        proetalePrecoverage V.left
      rw [Presieve.map_ofArrows]
      have : MorphismProperty.ContainsIdentities @WeaklyEtale.{u} :=
        MorphismProperty.IsMultiplicative.toContainsIdentities
      refine zariskiPrecoverage_le_propQCPrecoverage (P := @WeaklyEtale) _
        ((ofArrows_mem_precoverage_iff (P := @IsOpenImmersion)).mpr ⟨?_, ?_⟩)
      · intro x
        exact ⟨x, ⟨⟨x, rfl⟩, rfl⟩⟩
      · intro x
        change IsOpenImmersion (U x).ι
        infer_instance
    apply (ProEt.topology T).superset_covering _
      (Precoverage.generate_mem_toGrothendieck hm)
    rw [Sieve.generate_le_iff]
    rintro Y g ⟨x⟩
    refine ⟨f x, ?_⟩
    apply ContinuousMap.ext
    intro y
    exact y.property.symm

/-- The constant sheaf of rings `Λ` is the sheaf of continuous `Λ`-valued functions. -/
private noncomputable def etaleOriginRingIsoContinuous :
    sheafify (ProEt.topology T) ((Functor.const T.ProEtᵒᵖ).obj (CommRingCat.of Λ)) ≅
      continuousCommRingPresheaf T Λ := by
  have : Presheaf.IsLocallyInjective (ProEt.topology T) (constantToContinuous T Λ) :=
    constantToContinuous_locallyInjective T Λ
  have : Presheaf.IsLocallySurjective (ProEt.topology T) (constantToContinuous T Λ) :=
    constantToContinuous_locallySurjective T Λ
  have : IsIso ((presheafToSheaf (ProEt.topology T) CommRingCat.{u + 1}).map
      (constantToContinuous T Λ)) :=
    ((ProEt.topology T).W_iff _).mp ((ProEt.topology T).W_of_isLocallyBijective _)
  exact asIso (sheafifyMap (ProEt.topology T) (constantToContinuous T Λ)) ≪≫
    (isoSheafify (ProEt.topology T) (continuousCommRingPresheaf_isSheaf T Λ)).symm

private theorem toSheafify_comp_etaleOriginRingIsoContinuous :
    toSheafify (ProEt.topology T) ((Functor.const T.ProEtᵒᵖ).obj (CommRingCat.of Λ)) ≫
      (etaleOriginRingIsoContinuous T Λ).hom = constantToContinuous T Λ := by
  dsimp [etaleOriginRingIsoContinuous]
  rw [← Category.assoc, ← toSheafify_naturality]
  simp only [toSheafify_naturality, isoSheafify_inv, Category.assoc,
    sheafifyMap_sheafifyLift, toSheafify_sheafifyLift]
  exact Category.comp_id _

variable {T Λ}

/-- Sections of the constant ring sheaf `Λ` over `V` are continuous functions on `V`. -/
private noncomputable def sectionEquiv (V : T.ProEt) :
    (etaleOriginRing T Λ).obj.obj (op V) ≃+* C(V.left, Λ) :=
  ((etaleOriginRingIsoContinuous T Λ).app (op V)).commRingCatIsoToRingEquiv

private theorem sectionEquiv_const (V : T.ProEt) (l : Λ) :
    sectionEquiv V ((toSheafify (ProEt.topology T)
      ((Functor.const T.ProEtᵒᵖ).obj (CommRingCat.of Λ))).app (op V) l) =
        ContinuousMap.const V.left l :=
  congrArg (fun k ↦ (k.app (op V)) l) (toSheafify_comp_etaleOriginRingIsoContinuous T Λ)

private theorem sectionEquiv_map {V W : T.ProEt} (h : W ⟶ V)
    (s : (etaleOriginRing T Λ).obj.obj (op V)) :
    sectionEquiv W ((etaleOriginRing T Λ).obj.map h.op s) =
      (sectionEquiv V s).comp h.left.base.hom :=
  NatTrans.naturality_apply (etaleOriginRingIsoContinuous T Λ).hom h.op s

/-- The constant sections over `V`, as a ring homomorphism. -/
private noncomputable def constSection (V : T.ProEt) :
    Λ →+* (etaleOriginRing T Λ).obj.obj (op V) :=
  ((toSheafify (ProEt.topology T) ((Functor.const T.ProEtᵒᵖ).obj (CommRingCat.of Λ))).app
    (op V)).hom

private theorem sectionEquiv_constSection (V : T.ProEt) (l : Λ) :
    sectionEquiv V (constSection V l) = ContinuousMap.const V.left l :=
  sectionEquiv_const V l

private theorem map_constSection {V W : T.ProEt} (h : W ⟶ V) (l : Λ) :
    (etaleOriginRing T Λ).obj.map h.op (constSection V l) = constSection W l := by
  apply (sectionEquiv W).injective
  rw [sectionEquiv_map, sectionEquiv_constSection, sectionEquiv_constSection]
  rfl

/-- The structure morphism of an object of the pro-étale site, as a morphism to the terminal
object. -/
private def toTerminal (V : T.ProEt) : V ⟶ ProEt.mk (𝟙 T) :=
  MorphismProperty.Over.homMk V.hom (Category.comp_id _)

/-- A ring sheaf endomorphism of the constant sheaf acts on constant sections through its action
on global constant sections. -/
private theorem sectionEquiv_app_constSection (φ : etaleOriginRing T Λ ⟶ etaleOriginRing T Λ)
    (V : T.ProEt) (l : Λ) (y : V.left) :
    sectionEquiv V (φ.hom.app (op V) (constSection V l)) y =
      sectionEquiv (ProEt.mk (𝟙 T)) (φ.hom.app _ (constSection _ l)) (V.hom.base y) := by
  rw [← map_constSection (toTerminal V), NatTrans.naturality_apply φ.hom, sectionEquiv_map]
  rfl

/-- A ring sheaf endomorphism of the constant sheaf acts pointwise through its action on global
constant sections. -/
private theorem sectionEquiv_app (φ : etaleOriginRing T Λ ⟶ etaleOriginRing T Λ)
    (V : T.ProEt) (f : (etaleOriginRing T Λ).obj.obj (op V)) (y : V.left) :
    sectionEquiv V (φ.hom.app (op V) f) y =
      sectionEquiv (ProEt.mk (𝟙 T))
        (φ.hom.app _ (constSection _ (sectionEquiv V f y))) (V.hom.base y) := by
  let O : V.left.Opens := ⟨sectionEquiv V f ⁻¹' {sectionEquiv V f y},
    (isOpen_discrete _).preimage (sectionEquiv V f).continuous⟩
  let W : T.ProEt := ProEt.mk (O.ι ≫ V.hom)
  let i : W ⟶ V := MorphismProperty.Over.homMk O.ι rfl
  let z : W.left := ⟨y, rfl⟩
  have hz : i.left.base z = y := rfl
  have hf : (etaleOriginRing T Λ).obj.map i.op f = constSection W (sectionEquiv V f y) := by
    apply (sectionEquiv W).injective
    rw [sectionEquiv_map, sectionEquiv_constSection]
    ext w
    exact w.2
  calc sectionEquiv V (φ.hom.app (op V) f) y
      = sectionEquiv W ((etaleOriginRing T Λ).obj.map i.op (φ.hom.app (op V) f)) z := by
        rw [sectionEquiv_map]
        rfl
    _ = sectionEquiv W (φ.hom.app (op W) (constSection W (sectionEquiv V f y))) z := by
        rw [← NatTrans.naturality_apply φ.hom, hf]
    _ = _ := sectionEquiv_app_constSection φ W _ z

end Sections

private theorem inv_app_hom_app {F G : Sheaf (ProEt.topology T) CommRingCat.{u + 1}}
    (σ : F ≅ G) (U : T.ProEtᵒᵖ) (s : F.obj.obj U) :
    σ.inv.hom.app U (σ.hom.hom.app U s) = s := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    ← ObjectProperty.FullSubcategory.comp_hom, σ.hom_inv_id]
  rfl

private theorem hom_app_inv_app {F G : Sheaf (ProEt.topology T) CommRingCat.{u + 1}}
    (σ : F ≅ G) (U : T.ProEtᵒᵖ) (s : G.obj.obj U) :
    σ.hom.hom.app U (σ.inv.hom.app U s) = s :=
  inv_app_hom_app σ.symm U s

/-- An automorphism `σ` of the constant sheaf of rings `Λ` on the pro-étale site of `T`, for a
finite ring `Λ`, is locally given by ring automorphisms of `Λ`: there are idempotent global
sections `e τ`, indexed by ring automorphisms `τ` of `Λ`, summing to `1` over a finite set, such
that on the part cut out by `e τ`, `σ` acts on constant sections as `τ`. -/
theorem exists_idempotents_etaleOriginRing_iso [Finite Λ]
    (σ : etaleOriginRing T Λ ≅ etaleOriginRing T Λ) :
    ∃ (s : Finset (Λ ≃+* Λ))
      (e : (Λ ≃+* Λ) → (etaleOriginRing T Λ).obj.obj (op (ProEt.mk (𝟙 T)))),
      ∑ τ ∈ s, e τ = 1 ∧ (∀ τ, e τ * e τ = e τ) ∧
      ∀ τ (l : Λ), e τ * σ.hom.hom.app (op (ProEt.mk (𝟙 T)))
          ((toSheafify (ProEt.topology T) ((Functor.const T.ProEtᵒᵖ).obj
            (CommRingCat.of Λ))).app (op (ProEt.mk (𝟙 T))) l) =
        e τ * (show (etaleOriginRing T Λ).obj.obj (op (ProEt.mk (𝟙 T))) from
          (toSheafify (ProEt.topology T) ((Functor.const T.ProEtᵒᵖ).obj
            (CommRingCat.of Λ))).app (op (ProEt.mk (𝟙 T))) (τ l)) := by
  classical
  let : TopologicalSpace Λ := ⊥
  have : DiscreteTopology Λ := ⟨rfl⟩
  have : Finite (Λ ≃+* Λ) :=
    Finite.of_injective (fun τ : Λ ≃+* Λ ↦ (τ : Λ → Λ)) DFunLike.coe_injective
  let := Fintype.ofFinite (Λ ≃+* Λ)
  let θ := sectionEquiv (T := T) (Λ := Λ) (ProEt.mk (𝟙 T))
  let S : (ProEt.mk (𝟙 T)).left → Λ → Λ := fun x l ↦
    θ (σ.hom.hom.app (op (ProEt.mk (𝟙 T))) (constSection (ProEt.mk (𝟙 T)) l)) x
  let S' : (ProEt.mk (𝟙 T)).left → Λ → Λ := fun x l ↦
    θ (σ.inv.hom.app (op (ProEt.mk (𝟙 T))) (constSection (ProEt.mk (𝟙 T)) l)) x
  have hS : Continuous S := continuous_pi fun l ↦ (θ _).continuous
  have hτ (x : (ProEt.mk (𝟙 T)).left) : ∃ τ : Λ ≃+* Λ, ⇑τ = S x := by
    refine ⟨
      { toFun := S x
        invFun := S' x
        left_inv := ?_
        right_inv := ?_
        map_mul' := ?_
        map_add' := ?_ }, rfl⟩
    · intro l
      have h := sectionEquiv_app σ.inv (ProEt.mk (𝟙 T))
        (σ.hom.hom.app (op (ProEt.mk (𝟙 T))) (constSection (ProEt.mk (𝟙 T)) l)) x
      rw [inv_app_hom_app, sectionEquiv_constSection, ContinuousMap.const_apply] at h
      exact h.symm
    · intro l
      have h := sectionEquiv_app σ.hom (ProEt.mk (𝟙 T))
        (σ.inv.hom.app (op (ProEt.mk (𝟙 T))) (constSection (ProEt.mk (𝟙 T)) l)) x
      rw [hom_app_inv_app, sectionEquiv_constSection, ContinuousMap.const_apply] at h
      exact h.symm
    · intro a b
      simp [S, θ, map_mul]
    · intro a b
      simp [S, θ, map_add]
  let g (τ : Λ ≃+* Λ) : C((ProEt.mk (𝟙 T)).left, Λ) :=
    ⟨fun x ↦ if S x = ⇑τ then 1 else 0,
      (continuous_of_discreteTopology
        (f := fun s : Λ → Λ ↦ if s = ⇑τ then (1 : Λ) else 0)).comp hS⟩
  refine ⟨Finset.univ, fun τ ↦ θ.symm (g τ), ?_, ?_, ?_⟩
  · apply θ.injective
    ext x
    obtain ⟨τ₀, h₀⟩ := hτ x
    simp [g, map_sum, ← h₀, DFunLike.coe_fn_eq]
  · intro τ
    apply θ.injective
    ext x
    by_cases h : S x = ⇑τ <;> simp [g, h]
  · intro τ l
    apply θ.injective
    ext x
    have h₁ := map_mul θ (θ.symm (g τ))
      (σ.hom.hom.app (op (ProEt.mk (𝟙 T))) (constSection (ProEt.mk (𝟙 T)) l))
    have h₂ := map_mul θ (θ.symm (g τ)) (constSection (ProEt.mk (𝟙 T)) (τ l))
    refine (congrArg (fun f : C((ProEt.mk (𝟙 T)).left, Λ) ↦ f x) h₁).trans
      (Eq.trans ?_ (congrArg (fun f : C((ProEt.mk (𝟙 T)).left, Λ) ↦ f x) h₂).symm)
    rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, RingEquiv.apply_symm_apply,
      sectionEquiv_constSection, ContinuousMap.const_apply]
    by_cases h : S x = ⇑τ
    · rw [← congrFun h l]
    · simp [g, h]

end AlgebraicGeometry.Scheme
