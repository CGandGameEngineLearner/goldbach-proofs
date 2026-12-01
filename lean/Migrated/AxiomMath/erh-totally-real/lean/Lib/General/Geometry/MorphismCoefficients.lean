import Lib.General.Geometry.LineBundles

/-! # Finite coefficients of a morphism over two affine bases

A map from a quasi-compact and quasi-separated scheme to a locally finitely
presented target descends to finitely many coefficients. The two schemes can
have distinct rings of definition. The resulting finite set works for every
intermediate ring containing it and the images of both base rings.

Adapted from the finite-subalgebra proof in `MorphismsSpreadOutToFgSubalgebra`
and the two-base construction in `SmConnModelDescends`. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits
namespace New.ModelDescent

section General

variable {k : Type} [CommRing k] {B Z : Scheme.{0}} (pB : B ⟶ (Spec (.of k)))

theorem spMap_algHom_comp {R A : Type} [CommRing R] [CommRing A] [Algebra k R] [Algebra k A]
    (f : R →ₐ[k] A) : specMap f.toRingHom ≫ specMap (algebraMap k R) = specMap (algebraMap k A) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact f.comp_algebraMap

def bcMap {R A : Type} [CommRing R] [CommRing A] [Algebra k R] [Algebra k A] (f : R →ₐ[k] A) :
    pullback pB (specMap (algebraMap k A)) ⟶ pullback pB (specMap (algebraMap k R)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ specMap f.toRingHom)
    (by rw [Category.assoc, spMap_algHom_comp, pullback.condition])

section
variable {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A] [Algebra k R] [Algebra k R']
  [Algebra k A]

@[reassoc (attr := simp)]
theorem bcMap_fst (f : R →ₐ[k] A) : bcMap pB f ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem bcMap_snd (f : R →ₐ[k] A) :
    bcMap pB f ≫ pullback.snd _ _ = pullback.snd _ _ ≫ specMap f.toRingHom :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem bcMap_comp (f : R →ₐ[k] R') (g : R' →ₐ[k] A) :
    bcMap pB g ≫ bcMap pB f = bcMap pB (g.comp f) := by
  apply pullback.hom_ext
  · rw [Category.assoc, bcMap_fst, bcMap_fst, bcMap_fst]
  · rw [Category.assoc, bcMap_snd, bcMap_snd_assoc, bcMap_snd, ← Spec.map_comp]
    rfl

@[reassoc]
theorem bcMap_comp_of_eq (f : R →ₐ[k] R') (g : R' →ₐ[k] A) (h : R →ₐ[k] A) (e : ∀ x, g (f x) = h x) :
    bcMap pB g ≫ bcMap pB f = bcMap pB h := by rw [bcMap_comp, show g.comp f = h from AlgHom.ext e]

theorem bcMap_eq_id (f : R →ₐ[k] R) (e : ∀ x, f x = x) : bcMap pB f = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [bcMap_fst, Category.id_comp]
  · rw [bcMap_snd, Category.id_comp, show f = AlgHom.id k R from AlgHom.ext e]
    exact (congrArg _ (Spec.map_id _)).trans (Category.comp_id _)

theorem isPullback_bcMap (f : R →ₐ[k] A) :
    IsPullback (bcMap pB f) (pullback.snd _ _) (pullback.snd _ _) (specMap f.toRingHom) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst pB _) (v₁₃ := pB)
    (h₂₂ := specMap (algebraMap k R)) ?_ (bcMap_snd _ _) (.of_hasPullback _ _)
  rw [spMap_algHom_comp, bcMap_fst]
  exact .of_hasPullback _ _

instance isAffineHom_bcMap (f : R →ₐ[k] A) : IsAffineHom (bcMap pB f) :=
  MorphismProperty.of_isPullback (isPullback_bcMap pB f).flip inferInstance


end

variable (A : Type) [CommRing A] [Algebra k A]

def ringDiagram (k : Type) [CommRing k] (A : Type) [CommRing A] [Algebra k A] :
    Finset A ⥤ CommRingCat.{0} where
  obj s := .of (Algebra.adjoin k (s : Set A))
  map {s t} h := CommRingCat.ofHom
    (Subalgebra.inclusion (Algebra.adjoin_mono (Finset.coe_subset.mpr h.le))).toRingHom

def ringCocone (k : Type) [CommRing k] (A : Type) [CommRing A] [Algebra k A] :
    Cocone (ringDiagram k A) where
  pt := .of A
  ι := { app s := CommRingCat.ofHom (Algebra.adjoin k (s : Set A)).val.toRingHom }

def isColimitRingCocone (k : Type) [CommRing k] (A : Type) [CommRing A] [Algebra k A] :
    IsColimit (ringCocone k A) := by
  classical
  have : ReflectsFilteredColimits (forget CommRingCat.{0}) :=
    ⟨fun _ ↦ reflectsColimitsOfShape_of_reflectsIsomorphisms⟩
  exact isColimitOfReflects (forget _)
    (Types.FilteredColimit.isColimitOf' _ _
      (fun x ↦ by
        let x' : A := x
        exact ⟨({x'} : Finset A), (⟨x', Algebra.subset_adjoin (by simp)⟩ :
          Algebra.adjoin k (({x'} : Finset A) : Set A)), rfl⟩)
      (fun i x y hxy ↦ ⟨i, 𝟙 i, congrArg _ (Subtype.ext hxy)⟩))

def bcDiagram : (Finset A)ᵒᵖ ⥤ Scheme.{0} where
  obj s := pullback pB (specMap (algebraMap k (Algebra.adjoin k (s.unop : Set A))))
  map {_ _} h := bcMap pB
    (Subalgebra.inclusion (Algebra.adjoin_mono (Finset.coe_subset.mpr h.unop.le)))
  map_id _ := bcMap_eq_id pB _ fun _ ↦ rfl
  map_comp _ _ := (bcMap_comp_of_eq pB _ _ _ fun _ ↦ rfl).symm

def bcCone : Cone (bcDiagram pB A) where
  pt := pullback pB (specMap (algebraMap k A))
  π :=
    { app s := bcMap pB (Algebra.adjoin k (s.unop : Set A)).val
      naturality _ _ _ := (Category.id_comp _).trans (bcMap_comp_of_eq pB _ _ _ fun _ ↦ rfl).symm }

def isLimitBcCone : IsLimit (bcCone pB A) := by
  classical
  let α : bcDiagram pB A ⟶ (ringDiagram k A).op ⋙ Scheme.Spec :=
    { app s := pullback.snd pB _
      naturality s t f := bcMap_snd pB _ }
  exact isLimitOfIsPullbackOfIsConnected α (bcCone pB A)
    (Scheme.Spec.mapCone (ringCocone k A).op)
    { hom := pullback.snd pB _, w s := (bcMap_snd pB _).symm }
    (fun s ↦ isPullback_bcMap pB _)
    (isLimitOfPreserves Scheme.Spec (isColimitRingCocone k A).op)

instance {s t : (Finset A)ᵒᵖ} (f : s ⟶ t) : IsAffineHom ((bcDiagram pB A).map f) :=
  isAffineHom_bcMap pB _

theorem compactSpace_bc [QuasiCompact pB] {T : Scheme.{0}} [CompactSpace T] (g : T ⟶ (Spec (.of k))) :
    CompactSpace ↥(pullback pB g) :=
  QuasiCompact.compactSpace_of_compactSpace (pullback.snd pB g)

instance [QuasiCompact pB] (s : (Finset A)ᵒᵖ) : CompactSpace ((bcDiagram pB A).obj s) :=
  compactSpace_bc pB _

instance [QuasiSeparated pB] (s : (Finset A)ᵒᵖ) : QuasiSeparatedSpace ((bcDiagram pB A).obj s) :=
  (quasiSeparated_iff_quasiSeparatedSpace (pullback.snd pB _)).mp inferInstance

def bcStr : bcDiagram pB A ⟶ (Functor.const _).obj ((Spec (.of k))) where
  app s := pullback.fst pB _ ≫ pB
  naturality s t f := by
    change bcMap pB _ ≫ pullback.fst pB _ ≫ pB = (pullback.fst pB _ ≫ pB) ≫ 𝟙 _
    rw [bcMap_fst_assoc, Category.comp_id]

variable {A} (pZ : Z ⟶ (Spec (.of k)))

theorem exists_fg_comp_eq [QuasiCompact pB] [QuasiSeparated pB] [LocallyOfFinitePresentation pZ]
    (φ : pullback pB (specMap (algebraMap k A)) ⟶ Z) (hφ : φ ≫ pZ = pullback.fst _ _ ≫ pB) :
    ∃ (R : Subalgebra k A) (ψ : pullback pB (specMap (algebraMap k R)) ⟶ Z),
      R.FG ∧ ψ ≫ pZ = pullback.fst _ _ ≫ pB ∧ bcMap pB R.val ≫ ψ = φ := by
  classical
  obtain ⟨s, ψ, h₁, h₂⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (bcDiagram pB A) (bcStr pB A) pZ (bcCone pB A) (isLimitBcCone pB A) φ (by
      ext s
      change bcMap pB _ ≫ pullback.fst pB _ ≫ pB = φ ≫ pZ
      rw [bcMap_fst_assoc, hφ])
  exact ⟨Algebra.adjoin k (s.unop : Set A), ψ, Subalgebra.fg_adjoin_finset _, h₂, h₁⟩

end General

theorem spMap_comp_eq {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {f : A →+* B} {g : B →+* C}
    {h : A →+* C} (e : g.comp f = h) : specMap g ≫ specMap f = specMap h := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, e]

theorem exists_factor {T L C : Type} [CommRing T] [CommRing L] [CommRing C] (f : T →+* C) (i : L →+* C)
    (hi : Function.Injective i) (h : ∀ t, f t ∈ i.range) : ∃ g : T →+* L, i.comp g = f := by
  let e : L ≃+* i.range := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun x y hxy => hi (congrArg Subtype.val hxy), i.rangeRestrict_surjective⟩
  refine ⟨e.symm.toRingHom.comp (f.codRestrict i.range h), RingHom.ext fun t => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨f t, h t⟩)

theorem exists_hom_descent {R₀ K C : Type} [CommRing R₀] [CommRing K] [CommRing C] (a : R₀ →+* C) (b : K →+* C)
    {X X₀ Y : Scheme.{0}} (f : X ⟶ (Spec (.of C))) (f₀ : X₀ ⟶ (Spec (.of R₀))) (q : Y ⟶ (Spec (.of K))) [QuasiCompact f₀] [QuasiSeparated f₀]
    [LocallyOfFinitePresentation q] (π : X ⟶ X₀) (φ : X ⟶ Y) (hp : IsPullback π f f₀ (specMap a))
    (hφ : φ ≫ q = f ≫ specMap b) :
    ∃ S : Finset C, ∀ (L : Type) [CommRing L] (i : L →+* C) (a' : R₀ →+* L) (b' : K →+* L),
      Function.Injective i → i.comp a' = a → i.comp b' = b → (∀ x ∈ S, x ∈ i.range) →
      ∀ (X₁ : Scheme.{0}) (f₁ : X₁ ⟶ (Spec (.of L))) (π₁ : X₁ ⟶ X₀) (j : X ⟶ X₁), π₁ ≫ f₀ = f₁ ≫ specMap a' → j ≫ π₁ = π →
        j ≫ f₁ = f ≫ specMap i → ∃ ψ : X₁ ⟶ Y, j ≫ ψ = φ ∧ ψ ≫ q = f₁ ≫ specMap b' := by
  let k : Subring C := a.range ⊔ b.range
  let a₀ : R₀ →+* k := a.codRestrict k fun x => (le_sup_left : _ ≤ k) ⟨x, rfl⟩
  let b₀ : K →+* k := b.codRestrict k fun x => (le_sup_right : _ ≤ k) ⟨x, rfl⟩
  have ea : specMap (algebraMap k C) ≫ specMap a₀ = specMap a := spMap_comp_eq rfl
  have eb : specMap (algebraMap k C) ≫ specMap b₀ = specMap b := spMap_comp_eq rfl
  let π' : X ⟶ pullback f₀ (specMap a₀) :=
    pullback.lift π (f ≫ specMap (algebraMap k C)) (by rw [Category.assoc, ea, hp.w])
  have hπ₁ : π' ≫ pullback.fst _ _ = π := pullback.lift_fst _ _ _
  have hπ₂ : π' ≫ pullback.snd _ _ = f ≫ specMap (algebraMap k C) := pullback.lift_snd _ _ _
  have hp' : IsPullback π' f (pullback.snd f₀ (specMap a₀)) (specMap (algebraMap k C)) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f₀ (specMap a₀)) (v₁₃ := f₀) (h₂₂ := specMap a₀) ?_ hπ₂
      (.of_hasPullback _ _)
    rw [hπ₁, ea]
    exact hp
  let φ' : X ⟶ pullback q (specMap b₀) :=
    pullback.lift φ (f ≫ specMap (algebraMap k C)) (by rw [Category.assoc, eb, hφ])
  have hφ₁ : φ' ≫ pullback.fst _ _ = φ := pullback.lift_fst _ _ _
  have hφ₂ : φ' ≫ pullback.snd _ _ = f ≫ specMap (algebraMap k C) := pullback.lift_snd _ _ _
  obtain ⟨T, ψ, ⟨s, rfl⟩, h₁, h₂⟩ := exists_fg_comp_eq (A := C) (pullback.snd f₀ (specMap a₀))
    (pullback.snd q (specMap b₀)) (hp'.isoPullback.inv ≫ φ')
    (by rw [Category.assoc, hφ₂, ← hπ₂, hp'.isoPullback_inv_fst_assoc])
  refine ⟨s, fun L _ i a' b' hi ha hb hs X₁ f₁ π₁ j w hj₁ hj₂ => ?_⟩
  have hk : k ≤ i.range := by
    refine sup_le ?_ ?_ <;> rintro _ ⟨x, rfl⟩
    · exact ⟨a' x, RingHom.congr_fun ha x⟩
    · exact ⟨b' x, RingHom.congr_fun hb x⟩
  obtain ⟨g, hg⟩ := exists_factor (Algebra.adjoin k (s : Set C)).val.toRingHom i hi (by
    rintro ⟨x, hx⟩
    change x ∈ i.range
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hs x hx
    | algebraMap r => exact hk r.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy)
  have hga : specMap g ≫ specMap (algebraMap k _) ≫ specMap a₀ = specMap a' := by
    rw [spMap_comp_eq rfl]
    exact spMap_comp_eq (RingHom.ext fun x => hi ((RingHom.congr_fun hg _).trans (RingHom.congr_fun ha x).symm))
  have hgb : specMap g ≫ specMap (algebraMap k _) ≫ specMap b₀ = specMap b' := by
    rw [spMap_comp_eq rfl]
    exact spMap_comp_eq (RingHom.ext fun x => hi ((RingHom.congr_fun hg _).trans (RingHom.congr_fun hb x).symm))
  have hg' := spMap_comp_eq hg
  let m₀ : X₁ ⟶ pullback f₀ (specMap a₀) :=
    pullback.lift π₁ (f₁ ≫ specMap g ≫ specMap (algebraMap k _)) (by
      rw [Category.assoc, Category.assoc, hga, w])
  have n₁ : m₀ ≫ pullback.fst _ _ = π₁ := pullback.lift_fst _ _ _
  have n₂ : m₀ ≫ pullback.snd _ _ = f₁ ≫ specMap g ≫ specMap (algebraMap k _) := pullback.lift_snd _ _ _
  let m : X₁ ⟶ pullback (pullback.snd f₀ (specMap a₀)) (specMap (algebraMap k (Algebra.adjoin k (s : Set C)))) :=
    pullback.lift m₀ (f₁ ≫ specMap g) (by rw [Category.assoc, n₂])
  have hm₁ : m ≫ pullback.fst _ _ = m₀ := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd _ _ = f₁ ≫ specMap g := pullback.lift_snd _ _ _
  have hjm₀ : j ≫ m₀ = π' := by
    apply pullback.hom_ext
    · rw [Category.assoc, n₁, hj₁, hπ₁]
    · rw [Category.assoc, n₂, reassoc_of% hj₂, reassoc_of% hg', spMap_algHom_comp, hπ₂]
  have hjm : j ≫ m = hp'.isoPullback.hom ≫ bcMap _ (Algebra.adjoin k (s : Set C)).val := by
    apply pullback.hom_ext
    · rw [Category.assoc, hm₁, hjm₀, Category.assoc, bcMap_fst, hp'.isoPullback_hom_fst]
    · rw [Category.assoc, hm₂, reassoc_of% hj₂, hg', Category.assoc, bcMap_snd,
        hp'.isoPullback_hom_snd_assoc]
  refine ⟨m ≫ ψ ≫ pullback.fst _ _, ?_, ?_⟩
  · rw [reassoc_of% hjm, reassoc_of% h₂, Iso.hom_inv_id_assoc, hφ₁]
  · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% h₁, reassoc_of% hm₁, reassoc_of% n₂, hgb]

end New.ModelDescent
