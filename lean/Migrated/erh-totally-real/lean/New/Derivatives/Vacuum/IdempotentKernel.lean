import Lib.Shimura.ThetaModuli.FamilyFromPoints

/-!
# The kernel of an idempotent endomorphism of an abelian scheme

Let `X` be an abelian scheme over a locally noetherian scheme `S` and `ε : X ⟶ X` a homomorphism
with `ε ≫ ε = ε`. The equalizer `B` of `ε` and the identity (the fixed locus of `ε`, the kernel of
`1 - ε`) is a direct factor of `X`: the inclusion `ι : B ⟶ X` has the retraction `ρ : X ⟶ B` with
`ρ ≫ ι = ε`. This file proves that `B` is an abelian scheme over `S`. No hypothesis on the
characteristic or on the base beyond locally noetherian is made; in particular the base can be the
spectrum of a ring of integers.

* The group structure of `B` is the restriction of that of `X` (`New.addGrpObjOfMono`: a
  subobject stable under zero, addition and negation is a group object).
* `B` is flat over `S` because each local ring of `B` is a direct summand of a local ring of `X`
  (`New.flat_of_retract`).
* The geometric fibres of `B` are retracts of those of `X`, hence reduced
  (`New.isReduced_of_retract`); a flat, proper group scheme with reduced geometric fibres is smooth
  (`New.smooth_of_allSpecializeTo_isReduced`).
* Multiplication by `m ≠ 0` on `B` is a retract of the surjective multiplication on `X`.

This is the tensor construction `M ⊗ A` for a projective module `M` given as the image of an
idempotent matrix, over an arbitrary base.

## Main statements

* `New.exists_idempotentKernel_addObj`: the group object `B` with `ι`, `ρ`.
* `New.exists_idempotentKernel`: `B` is an abelian scheme, `ι` a closed immersion, `ι` and `ρ`
  homomorphisms.
* `New.exists_idempotentKernel_linear`: if a ring acts on `X` and `ε` commutes with the action,
  the ring acts on `B` and `ι`, `ρ` commute with the actions.
* `New.exists_idempotentKernel_action`: a ring acting on `X` by endomorphisms `φ c` with `φ 1` only
  idempotent acts on the kernel of `φ 1`.
* `New.splitIdempotentIso`: two splittings of corresponding idempotents are isomorphic.
-/

noncomputable section

namespace New

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AddMonObj

section SubgroupObject

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C] {B X : C}
  [AddGrpObj X] [IsCommAddMonObj X]

/-- A subobject of a commutative group object that carries the restrictions of the zero, the
addition and the negation is a group object. -/
@[instance_reducible]
def addGrpObjOfMono (ι : B ⟶ X) [Mono ι] (zero : 𝟙_ C ⟶ B) (add : B ⊗ B ⟶ B) (neg : B ⟶ B)
    (h0 : zero ≫ ι = ζ[X]) (ha : add ≫ ι = (ι ⊗ₘ ι) ≫ σ[X]) (hn : neg ≫ ι = ι ≫ AddGrpObj.neg) :
    AddGrpObj B :=
  have h_add {T : C} (f g : T ⟶ B) : lift f g ≫ add ≫ ι = f ≫ ι + g ≫ ι := by
    rw [ha, ← Category.assoc, lift_map, Hom.add_def]
  have h_add' : add ≫ ι = fst B B ≫ ι + snd B B ≫ ι := by
    simpa using h_add (fst B B) (snd B B)
  have h_zero {T : C} (t : T ⟶ 𝟙_ C) : t ≫ zero ≫ ι = 0 := by
    rw [h0, Hom.zero_def]
    congr 1
    exact toUnit_unique _ _
  { zero := zero
    add := add
    neg := neg
    zero_add := (cancel_mono ι).1 (by
      have h : zero ▷ B = lift (fst (𝟙_ C) B ≫ zero) (snd (𝟙_ C) B) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [h, Category.assoc, h_add, Category.assoc, h_zero, _root_.zero_add, leftUnitor_hom])
    add_zero := (cancel_mono ι).1 (by
      have h : B ◁ zero = lift (fst B (𝟙_ C)) (snd B (𝟙_ C) ≫ zero) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [h, Category.assoc, h_add, Category.assoc, h_zero, _root_.add_zero, rightUnitor_hom])
    add_assoc := (cancel_mono ι).1 (by
      have h₁ : add ▷ B = lift (fst (B ⊗ B) B ≫ add) (snd (B ⊗ B) B) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      have h₂ : B ◁ add = lift (fst B (B ⊗ B)) (snd B (B ⊗ B) ≫ add) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [h₁, h₂, Category.assoc, h_add, Category.assoc, Category.assoc, Category.assoc, h_add,
        Category.assoc, h_add', comp_add, comp_add, comp_add, comp_add]
      simp [_root_.add_assoc])
    left_neg := (cancel_mono ι).1 (by
      rw [Category.assoc, h_add, hn, Category.id_comp, ← Hom.neg_def, neg_add_cancel,
        Category.assoc, h_zero])
    right_neg := (cancel_mono ι).1 (by
      rw [Category.assoc, h_add, hn, Category.id_comp, ← Hom.neg_def, add_neg_cancel,
        Category.assoc, h_zero]) }

/-- The group object structure of `addGrpObjOfMono` is commutative. -/
lemma isCommAddMonObj_ofMono (ι : B ⟶ X) [Mono ι] (zero : 𝟙_ C ⟶ B) (add : B ⊗ B ⟶ B)
    (neg : B ⟶ B) (h0 : zero ≫ ι = ζ[X]) (ha : add ≫ ι = (ι ⊗ₘ ι) ≫ σ[X])
    (hn : neg ≫ ι = ι ≫ AddGrpObj.neg) :
    letI := addGrpObjOfMono ι zero add neg h0 ha hn
    IsCommAddMonObj B := by
  let _ := addGrpObjOfMono ι zero add neg h0 ha hn
  have h_add' : add ≫ ι = fst B B ≫ ι + snd B B ≫ ι := by
    have h := Hom.add_def (fst B B ≫ ι) (snd B B ≫ ι)
    rw [h, ha, ← lift_map]
    simp
  refine ⟨(cancel_mono ι).1 ?_⟩
  change ((β_ B B).hom ≫ add) ≫ ι = add ≫ ι
  rw [Category.assoc, h_add', comp_add]
  simp [add_comm]

/-- The inclusion of the subobject is a homomorphism for the structure of `addGrpObjOfMono`. -/
lemma isAddMonHom_ofMono (ι : B ⟶ X) [Mono ι] (zero : 𝟙_ C ⟶ B) (add : B ⊗ B ⟶ B)
    (neg : B ⟶ B) (h0 : zero ≫ ι = ζ[X]) (ha : add ≫ ι = (ι ⊗ₘ ι) ≫ σ[X])
    (hn : neg ≫ ι = ι ≫ AddGrpObj.neg) :
    letI := addGrpObjOfMono ι zero add neg h0 ha hn
    IsAddMonHom ι :=
  letI := addGrpObjOfMono ι zero add neg h0 ha hn
  ⟨h0, ha⟩

end SubgroupObject

section Retract

open AlgebraicGeometry

/-- A ring homomorphism `φ : R → M` is flat if `M` is a retract of a flat `R`-algebra `N`, the
retraction being given up to a bijection of `M`. -/
lemma _root_.RingHom.Flat.of_retract {R M N M₂ : Type*} [CommRing R] [CommRing M] [CommRing N]
    [CommRing M₂] (φ : R →+* M) (a : M →+* N) (c : N →+* M₂)
    (h_bij : Function.Bijective (c.comp a)) (h_flat : (a.comp φ).Flat) : φ.Flat := by
  let e : M ≃+* M₂ := RingEquiv.ofBijective (c.comp a) h_bij
  let b : N →+* M := (e.symm : M₂ →+* M).comp c
  have hba (m : M) : b (a m) = m := e.symm_apply_apply m
  algebraize [φ, a.comp φ]
  have ha_smul (r : R) (m : M) : a (r • m) = r • a m := by
    simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  have hb_smul (r : R) (n : N) : b (r • n) = r • b n := by
    simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hba]
  let aₗ : M →ₗ[R] N := { toFun := a, map_add' := map_add a, map_smul' := ha_smul }
  let bₗ : N →ₗ[R] M := { toFun := b, map_add' := map_add b, map_smul' := hb_smul }
  change Module.Flat R M
  exact Module.Flat.of_retract aₗ bₗ (LinearMap.ext hba)

/-- A retract of a scheme flat over `T` is flat over `T`. -/
lemma flat_of_retract {Y Z T : Scheme} (i : Y ⟶ Z) (r : Z ⟶ Y) (h : i ≫ r = 𝟙 Y) (p : Y ⟶ T)
    [Flat (r ≫ p)] : Flat p := by
  refine Flat.of_stalkMap p fun y ↦ ?_
  have h_pt : r (i y) = y := by
    have := congrArg (fun f : Y ⟶ Y ↦ f y) h
    simpa using this
  suffices H : ∀ y' : Y, y' = r (i y) → (p.stalkMap y').hom.Flat from H y h_pt.symm
  rintro _ rfl
  have h_bij : Function.Bijective ((i ≫ r).stalkMap y).hom := by
    have key : ∀ f : Y ⟶ Y, f = 𝟙 Y → Function.Bijective (f.stalkMap y).hom := by
      rintro f rfl
      rw [Scheme.Hom.stalkMap_id]
      exact Function.bijective_id
    exact key _ h
  have hZ : ((r ≫ p).stalkMap (i y)).hom.Flat := Flat.stalkMap (r ≫ p) (i y)
  rw [Scheme.Hom.stalkMap_comp] at hZ h_bij
  exact RingHom.Flat.of_retract _ (r.stalkMap (i y)).hom (i.stalkMap y).hom h_bij hZ

/-- A retract of a reduced scheme is reduced. -/
lemma isReduced_of_retract {Y Z : Scheme} (i : Y ⟶ Z) (r : Z ⟶ Y) (h : i ≫ r = 𝟙 Y)
    [IsReduced Z] : IsReduced Y := by
  have h_stalk (y : Y) : _root_.IsReduced (Y.presheaf.stalk y) := by
    have h_pt : r (i y) = y := by
      have := congrArg (fun f : Y ⟶ Y ↦ f y) h
      simpa using this
    suffices H : ∀ y' : Y, y' = r (i y) → _root_.IsReduced (Y.presheaf.stalk y') from
      H y h_pt.symm
    rintro _ rfl
    have h_bij : Function.Bijective ((i ≫ r).stalkMap y).hom := by
      have key : ∀ f : Y ⟶ Y, f = 𝟙 Y → Function.Bijective (f.stalkMap y).hom := by
        rintro f rfl
        rw [Scheme.Hom.stalkMap_id]
        exact Function.bijective_id
      exact key _ h
    rw [Scheme.Hom.stalkMap_comp] at h_bij
    have h_inj : Function.Injective ((i.stalkMap y).hom ∘ (r.stalkMap (i y)).hom) := h_bij.1
    exact isReduced_of_injective (r.stalkMap (i y)).hom (Function.Injective.of_comp h_inj)
  exact isReduced_of_isReduced_stalk Y

end Retract

section Splitting

variable {C : Type*} [Category C]

/-- Two splittings of idempotents that correspond under an isomorphism are isomorphic: if
`ρ₁ ≫ ι₁ = ε₁`, `ι₁ ≫ ρ₁ = 𝟙`, `ρ₂ ≫ ι₂ = ε₂`, `ι₂ ≫ ρ₂ = 𝟙` and `φ` carries `ε₁` to `ε₂`, then
`ι₁ ≫ φ.hom ≫ ρ₂` is an isomorphism of the two images. Since a functor carries a splitting to a
splitting, this is how the kernel of an idempotent is compared with a base change. -/
@[simps]
def splitIdempotentIso {X Y B₁ B₂ : C} (φ : X ≅ Y) {ε₁ : X ⟶ X} {ε₂ : Y ⟶ Y}
    (h : ε₁ ≫ φ.hom = φ.hom ≫ ε₂) {ι₁ : B₁ ⟶ X} {ρ₁ : X ⟶ B₁} (h₁ : ρ₁ ≫ ι₁ = ε₁)
    (h₁' : ι₁ ≫ ρ₁ = 𝟙 B₁) {ι₂ : B₂ ⟶ Y} {ρ₂ : Y ⟶ B₂} (h₂ : ρ₂ ≫ ι₂ = ε₂)
    (h₂' : ι₂ ≫ ρ₂ = 𝟙 B₂) : B₁ ≅ B₂ where
  hom := ι₁ ≫ φ.hom ≫ ρ₂
  inv := ι₂ ≫ φ.inv ≫ ρ₁
  hom_inv_id := by
    have h' : φ.hom ≫ ε₂ ≫ φ.inv = ε₁ := by rw [← Category.assoc, ← h, Category.assoc,
      φ.hom_inv_id, Category.comp_id]
    calc (ι₁ ≫ φ.hom ≫ ρ₂) ≫ ι₂ ≫ φ.inv ≫ ρ₁
        = ι₁ ≫ (φ.hom ≫ (ρ₂ ≫ ι₂) ≫ φ.inv) ≫ ρ₁ := by simp only [Category.assoc]
      _ = ι₁ ≫ (ρ₁ ≫ ι₁) ≫ ρ₁ := by rw [h₂, h', h₁]
      _ = 𝟙 B₁ := by rw [Category.assoc, h₁', Category.comp_id, h₁']
  inv_hom_id := by
    have h' : φ.inv ≫ ε₁ ≫ φ.hom = ε₂ := by rw [h, ← Category.assoc, φ.inv_hom_id,
      Category.id_comp]
    calc (ι₂ ≫ φ.inv ≫ ρ₁) ≫ ι₁ ≫ φ.hom ≫ ρ₂
        = ι₂ ≫ (φ.inv ≫ (ρ₁ ≫ ι₁) ≫ φ.hom) ≫ ρ₂ := by simp only [Category.assoc]
      _ = ι₂ ≫ (ρ₂ ≫ ι₂) ≫ ρ₂ := by rw [h₁, h', h₂]
      _ = 𝟙 B₂ := by rw [Category.assoc, h₂', Category.comp_id, h₂']

/-- The comparison of two splittings commutes with the inclusions. -/
lemma splitIdempotentIso_hom_comp {X Y B₁ B₂ : C} (φ : X ≅ Y) {ε₁ : X ⟶ X} {ε₂ : Y ⟶ Y}
    (h : ε₁ ≫ φ.hom = φ.hom ≫ ε₂) {ι₁ : B₁ ⟶ X} {ρ₁ : X ⟶ B₁} (h₁ : ρ₁ ≫ ι₁ = ε₁)
    (h₁' : ι₁ ≫ ρ₁ = 𝟙 B₁) {ι₂ : B₂ ⟶ Y} {ρ₂ : Y ⟶ B₂} (h₂ : ρ₂ ≫ ι₂ = ε₂)
    (h₂' : ι₂ ≫ ρ₂ = 𝟙 B₂) :
    (splitIdempotentIso φ h h₁ h₁' h₂ h₂').hom ≫ ι₂ = ι₁ ≫ φ.hom := by
  have h₁'' : ι₁ ≫ ε₁ = ι₁ := by rw [← h₁, ← Category.assoc, h₁', Category.id_comp]
  simp only [splitIdempotentIso_hom, Category.assoc, h₂]
  rw [← h, ← Category.assoc, h₁'']

end Splitting

section Kernel

open AlgebraicGeometry Limits

variable {S : Scheme} {X : Over S} [IsAbelianScheme X]

/-- The group structure on the kernel of an idempotent, with its inclusion and retraction. -/
theorem exists_idempotentKernel_addObj (ε : X ⟶ X) [IsAdditive ε] (hε : ε ≫ ε = ε) :
    ∃ (B : Over S) (_ : AddObj B) (ι : B ⟶ X) (ρ : X ⟶ B), IsClosedImmersion ι.left ∧
      IsAdditive ι ∧ IsAdditive ρ ∧ ρ ≫ ι = ε ∧ ι ≫ ρ = 𝟙 B := by
  let B : Over S := equalizer ε (𝟙 X)
  let ι : B ⟶ X := equalizer.ι ε (𝟙 X)
  let ρ : X ⟶ B := equalizer.lift ε (by rw [hε, Category.comp_id])
  have hρι : ρ ≫ ι = ε := equalizer.lift_ι _ _
  have hιε : ι ≫ ε = ι := by simpa using equalizer.condition ε (𝟙 X)
  have hιρ : ι ≫ ρ = 𝟙 B := (cancel_mono ι).1 (by rw [Category.assoc, hρι, hιε, Category.id_comp])
  have h0 : (ζ[X] ≫ ρ) ≫ ι = ζ[X] := by
    rw [Category.assoc, hρι, IsAddMonHom.zero_hom]
  have ha : ((ι ⊗ₘ ι) ≫ σ[X] ≫ ρ) ≫ ι = (ι ⊗ₘ ι) ≫ σ[X] := by
    rw [Category.assoc, Category.assoc, hρι, IsAddMonHom.add_hom, ← Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, hιε]
  have hn : (ι ≫ AddGrpObj.neg ≫ ρ) ≫ ι = ι ≫ AddGrpObj.neg := by
    rw [Category.assoc, Category.assoc, hρι, AddGrpObj.neg_hom, ← Category.assoc, hιε]
  let hG : AddGrpObj B := addGrpObjOfMono ι _ _ _ h0 ha hn
  have hC : IsCommAddMonObj B := isCommAddMonObj_ofMono ι _ _ _ h0 ha hn
  have hι_add : IsAdditive ι := isAddMonHom_ofMono ι _ _ _ h0 ha hn
  have hερ : ε ≫ ρ = ρ := (cancel_mono ι).1 (by rw [Category.assoc, hρι, hε])
  have hρ_add : IsAdditive ρ := by
    refine ⟨rfl, ?_⟩
    change σ[X] ≫ ρ = (ρ ⊗ₘ ρ) ≫ (ι ⊗ₘ ι) ≫ σ[X] ≫ ρ
    rw [← Category.assoc (ρ ⊗ₘ ρ), MonoidalCategory.tensorHom_comp_tensorHom, hρι,
      ← IsAddMonHom.add_hom_assoc, hερ]
  exact ⟨B, ⟨⟩, ι, ρ, inferInstance, hι_add, hρ_add, hρι, hιρ⟩

/-- **The kernel of an idempotent endomorphism of an abelian scheme is an abelian scheme.** Let
`X` be an abelian scheme over a locally noetherian scheme `S` and `ε` an idempotent endomorphism
of `X`. Then the equalizer `B` of `ε` and the identity is an abelian scheme; its inclusion `ι` in
`X` is a closed immersion and a homomorphism, and `ε` factors as a homomorphism `ρ : X ⟶ B`
followed by `ι`, with `ι ≫ ρ = 𝟙 B`. -/
theorem exists_idempotentKernel [IsLocallyNoetherian S] (ε : X ⟶ X) [IsAdditive ε]
    (hε : ε ≫ ε = ε) :
    ∃ (B : Over S) (_ : IsAbelianScheme B) (ι : B ⟶ X) (ρ : X ⟶ B), IsClosedImmersion ι.left ∧
      IsAdditive ι ∧ IsAdditive ρ ∧ ρ ≫ ι = ε ∧ ι ≫ ρ = 𝟙 B := by
  obtain ⟨B, hB, ι, ρ, hι, hι_add, hρ_add, hρι, hιρ⟩ := exists_idempotentKernel_addObj ε hε
  have h_retract : ι.left ≫ ρ.left = 𝟙 B.left := by
    rw [← Over.comp_left, hιρ]
    rfl
  have hB_proper : IsProper B.hom := by
    rw [← Over.w ι]
    infer_instance
  have hB_flat : Flat B.hom := by
    have : Flat (ρ.left ≫ B.hom) := by
      rw [Over.w ρ]
      infer_instance
    exact flat_of_retract ι.left ρ.left h_retract B.hom
  -- the geometric fibres of `B` are retracts of those of `X`, hence reduced
  have h_fibre {k : Type} [Field k] (t : Spec (CommRingCat.of k) ⟶ S) :
      IsReduced (pullback B.hom t) := by
    have hX : IsReduced (pullback X.hom t) :=
      GeometricallyReduced.geometrically_isReduced _ _ _ (.of_hasPullback _ _)
    refine isReduced_of_retract
      (pullback.map B.hom t X.hom t ι.left (𝟙 _) (𝟙 _) (by simp) (by simp))
      (pullback.map X.hom t B.hom t ρ.left (𝟙 _) (𝟙 _) (by simp) (by simp)) ?_
    apply pullback.hom_ext <;> simp [h_retract]
  have h_reduced : Variety.AllSpecializeTo S fun t ↦ IsReduced (pullback B.hom t) := fun s ↦
    ⟨AlgebraicClosure (S.residueField s), inferInstance, inferInstance,
      Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s)
        (AlgebraicClosure (S.residueField s)))) ≫ S.fromSpecResidueField s,
      specializes_of_eq (S.fromSpecResidueField_apply s _).symm, h_fibre _⟩
  have h_smooth : Smooth B.hom := smooth_of_allSpecializeTo_isReduced h_reduced
  refine ⟨B, { hB with toSmooth := h_smooth, toIsProper := hB_proper, nsmul_surjective := ?_ },
    ι, ρ, hι, hι_add, hρ_add, hρι, hιρ⟩
  -- multiplication by `m` on `B` is a retract of multiplication by `m` on `X`
  intro m hm
  have hX : Surjective (m • 𝟙 X).left := IsAbelianScheme.nsmul_surjective m hm
  have h_comm : (m • 𝟙 X) ≫ ρ = ρ ≫ (m • 𝟙 B) := by
    rw [nsmul_comp, comp_nsmul, Category.id_comp, Category.comp_id]
  refine ⟨fun b ↦ ?_⟩
  obtain ⟨x, hx⟩ := hX.surj (ι.left b)
  refine ⟨ρ.left x, ?_⟩
  have h1 : (m • 𝟙 B).left (ρ.left x) = ρ.left ((m • 𝟙 X).left x) :=
    congrArg (fun f : X ⟶ B ↦ f.left x) h_comm.symm
  have h2 : ρ.left (ι.left b) = b := congrArg (fun f : B.left ⟶ B.left ↦ f b) h_retract
  rw [h1, hx, h2]

/-- **The kernel of a linear idempotent.** If a ring `R` acts on the abelian scheme `X` and the
idempotent `ε` commutes with the action, then `R` acts on the kernel `B`, and the inclusion and
the retraction commute with the actions. -/
theorem exists_idempotentKernel_linear [IsLocallyNoetherian S] {R : Type} [Ring R]
    [ModuleObj R X] (ε : X ⟶ X) [IsLinear (R := R) ε] (hε : ε ≫ ε = ε) :
    ∃ (B : Over S) (_ : IsAbelianScheme B) (_ : ModuleObj R B) (ι : B ⟶ X) (ρ : X ⟶ B),
      IsClosedImmersion ι.left ∧ IsLinear (R := R) ι ∧ IsLinear (R := R) ρ ∧ ρ ≫ ι = ε ∧
        ι ≫ ρ = 𝟙 B := by
  obtain ⟨B, hB, ι, ρ, hι, hι_add, hρ_add, hρι, hιρ⟩ := exists_idempotentKernel ε hε
  have hι_mono {T : Over S} : Function.Injective fun x : T ⟶ B ↦ x ≫ ι := fun x y h ↦ by
    have h' := congrArg (· ≫ ρ) h
    simpa [hιρ] using h'
  -- the action on the points of `B`
  let smul (T : Over S) : SMul R (T ⟶ B) := ⟨fun c x ↦ (c • (x ≫ ι)) ≫ ρ⟩
  have h_smul {T : Over S} (c : R) (x : T ⟶ B) :
      (letI := smul T; c • x) ≫ ι = c • (x ≫ ι) := by
    change ((c • (x ≫ ι)) ≫ ρ) ≫ ι = c • (x ≫ ι)
    rw [Category.assoc, hρι, IsLinear.smul_comp, Category.assoc]
    congr 2
    rw [← hρι, ← Category.assoc, hιρ, Category.id_comp]
  let module (T : Over S) : Module R (T ⟶ B) :=
    letI := smul T
    Function.Injective.module R (⟨⟨fun x : T ⟶ B ↦ x ≫ ι, by simp⟩, fun x y ↦ add_comp x y ι⟩ :
      (T ⟶ B) →+ (T ⟶ X)) hι_mono h_smul
  let moduleObj : ModuleObj R B :=
    { homModule := module
      comp_smul := fun {T' T} a c x ↦ hι_mono (by
        change (a ≫ (letI := smul T; c • x)) ≫ ι = (letI := smul T'; c • (a ≫ x)) ≫ ι
        rw [Category.assoc, h_smul, h_smul, ModuleObj.comp_smul, Category.assoc]) }
  refine ⟨B, hB, moduleObj, ι, ρ, hι, ⟨fun c ↦ ?_⟩, ⟨fun c ↦ hι_mono ?_⟩, hρι, hιρ⟩
  · exact (h_smul c (𝟙 B)).trans (by rw [Category.id_comp])
  · change ((c • 𝟙 X) ≫ ρ) ≫ ι = (letI := smul X; c • ρ) ≫ ι
    rw [Category.assoc, hρι, IsLinear.smul_id_comp, h_smul, hρι]

/-- **The kernel of an idempotent with a ring acting through it.** Let `φ c`, `c` in a ring `R`,
be endomorphisms of the abelian scheme `X`, additive and multiplicative in `c` but with `φ 1` only
an idempotent. Then `R` acts on the kernel `B` of that idempotent (the image of `φ 1`), by
`(c • x) ≫ ι = x ≫ ι ≫ φ c`. -/
theorem exists_idempotentKernel_action [IsLocallyNoetherian S] {R : Type} [Ring R]
    (φ : R → (X ⟶ X)) [∀ c, IsAdditive (φ c)] (h_add : ∀ c c', φ (c + c') = φ c + φ c')
    (h_mul : ∀ c c', φ (c * c') = φ c' ≫ φ c) :
    ∃ (B : Over S) (_ : IsAbelianScheme B) (_ : ModuleObj R B) (ι : B ⟶ X) (ρ : X ⟶ B),
      IsClosedImmersion ι.left ∧ IsAdditive ι ∧ IsAdditive ρ ∧ ρ ≫ ι = φ 1 ∧ ι ≫ ρ = 𝟙 B ∧
        ∀ {T : Over S} (c : R) (x : T ⟶ B), (c • x) ≫ ι = x ≫ ι ≫ φ c := by
  have hε : φ 1 ≫ φ 1 = φ 1 := by rw [← h_mul, mul_one]
  obtain ⟨B, hB, ι, ρ, hι, hι_add, hρ_add, hρι, hιρ⟩ := exists_idempotentKernel (φ 1) hε
  have hι_mono {T : Over S} : Function.Injective fun x : T ⟶ B ↦ x ≫ ι := fun x y h ↦ by
    have h' := congrArg (· ≫ ρ) h
    simpa [hιρ] using h'
  have hιε : ι ≫ φ 1 = ι := by rw [← hρι, ← Category.assoc, hιρ, Category.id_comp]
  have hφε (c : R) : φ c ≫ φ 1 = φ c := by rw [← h_mul, one_mul]
  let smul (T : Over S) : SMul R (T ⟶ B) := ⟨fun c x ↦ (x ≫ ι ≫ φ c) ≫ ρ⟩
  have h_smul {T : Over S} (c : R) (x : T ⟶ B) :
      (letI := smul T; c • x) ≫ ι = x ≫ ι ≫ φ c := by
    change ((x ≫ ι ≫ φ c) ≫ ρ) ≫ ι = x ≫ ι ≫ φ c
    rw [Category.assoc, hρι, Category.assoc, Category.assoc, hφε]
  let module (T : Over S) : Module R (T ⟶ B) :=
    letI := smul T
    Module.ofMinimalAxioms
      (fun c x y ↦ hι_mono (by
        change (c • (x + y)) ≫ ι = (c • x + c • y) ≫ ι
        rw [h_smul, add_comp, add_comp, h_smul, h_smul, ← Category.assoc, ← Category.assoc]))
      (fun c c' x ↦ hι_mono (by
        change ((c + c') • x) ≫ ι = (c • x + c' • x) ≫ ι
        rw [h_smul, add_comp, h_smul, h_smul, h_add, comp_add, comp_add]))
      (fun c c' x ↦ hι_mono (by
        change ((c * c') • x) ≫ ι = (c • c' • x) ≫ ι
        rw [h_smul, h_smul, h_mul, ← Category.assoc _ ι (φ c), h_smul]
        simp only [Category.assoc]))
      (fun x ↦ hι_mono (by
        change ((1 : R) • x) ≫ ι = x ≫ ι
        rw [h_smul, hιε]))
  let moduleObj : ModuleObj R B :=
    { homModule := module
      comp_smul := fun {T' T} a c x ↦ hι_mono (by
        change (a ≫ (letI := smul T; c • x)) ≫ ι = (letI := smul T'; c • (a ≫ x)) ≫ ι
        rw [Category.assoc, h_smul, h_smul, Category.assoc]) }
  exact ⟨B, hB, moduleObj, ι, ρ, hι, hι_add, hρ_add, hρι, hιρ, fun c x ↦ h_smul c x⟩

end Kernel

end New
