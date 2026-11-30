import Lib.General.Geometry.ProperModelCover
import Lib.Shimura.AbelianScheme.CMOrderCoefficients

/-!
# Proper-modification and order-action helpers for Weak Néron completed models

Self-contained helpers in `New.WeakNeron.Prereqs` generalizing `ProperModelCharts` /
`ProperModelCover` to arbitrary commutative / Noetherian base rings and exposing
`action_of_extensions` (zero edits to existing `Lib/` files, zero name collisions).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

namespace New.WeakNeron.Prereqs

private abbrev points {S T : Scheme.{0}} {b : T ⟶ S} {A : Over S} [AddObj A] {X : Over T} [AddObj X]
    {p : (Over.map b).obj X ⟶ A} (h : ModelDescent.AdditiveModelChange b p) {Y : Over T} :
    (Y ⟶ X) ≃+ ((Over.map b).obj Y ⟶ A) :=
  h.pointEquiv.toAddEquiv

private theorem cart {S T : Scheme.{0}} {b : T ⟶ S} {A : Over S} [AddObj A] {X : Over T} [AddObj X]
    {p : (Over.map b).obj X ⟶ A} (h : ModelDescent.AdditiveModelChange b p) :
    IsPullback p.left X.hom A.hom b :=
  h.isPullback

/-- Construct a `ModuleObj O A` structure on an abelian scheme `A / S` from extensions of the
scalar endomorphisms on a schematically dense base change. -/
theorem action_of_extensions {S T : Scheme.{0}} {b : T ⟶ S}
    [QuasiCompact b] [IsSchemeTheoreticallyDominant b] {O : Type} [Ring O]
    {A : Over S} [IsAbelianScheme A] {X : Over T} [AddObj X] [ModuleObj O X]
    {p : (Over.map b).obj X ⟶ A} (hp : ModelDescent.AdditiveModelChange b p)
    (f : O → (A ⟶ A)) (hf : ∀ c, p ≫ f c = (Over.map b).map (c • 𝟙 X) ≫ p) :
    ∃ _ : ModuleObj O A, IsGroupBaseChange (R := O) b p := by
  have extp (u v : A ⟶ A) (eq : p ≫ u = p ≫ v) : u = v := by
    have : IsSchemeTheoreticallyDominant p.left := .of_isPullback (cart hp).flip
    exact Over.OverMorphism.ext (ModelDescent.hom_ext_of_dominant A.hom (u.w.trans v.w.symm) p.left
      (congrArg CommaMorphism.left eq))
  have comp {Y : Over T} (x : Y ⟶ X) (c : O) :
      (points hp) x ≫ f c = (points hp) (c • x) := by
    change ((Over.map b).map x ≫ p) ≫ f c = (Over.map b).map (c • x) ≫ p
    rw [Category.assoc, hf, ← Category.assoc, ← Functor.map_comp, ModuleObj.comp_smul, Category.comp_id]
  have add {Y : Over T} (x y : (Over.map b).obj Y ⟶ A) (c : O) :
      (x + y) ≫ f c = x ≫ f c + y ≫ f c := by
    obtain ⟨x, rfl⟩ := (points hp).surjective x
    obtain ⟨y, rfl⟩ := (points hp).surjective y
    rw [← (points hp).map_add, comp, comp, comp, smul_add, (points hp).map_add]
  have additive (c : O) : IsAdditive (f c) := by
    apply isAdditive_of_universal
    have : Flat (A ⊗ A).hom := inferInstanceAs (Flat (pullback.fst A.hom A.hom ≫ A.hom))
    apply ModelDescent.over_ext b
    simp only [← Category.assoc, comp_add, add]
  have atId (c : O) : p ≫ f c = (points hp) (c • 𝟙 X) := hf c
  have idp : (points hp) (𝟙 X) = p := by change (Over.map b).map (𝟙 X) ≫ p = p; simp
  have one : f 1 = 𝟙 A := extp _ _ (by rw [atId, one_smul, idp, Category.comp_id])
  have zero : f 0 = 0 := extp _ _ (by rw [atId, zero_smul, map_zero, AddMonObj.comp_zero])
  have sum (c d : O) : f (c + d) = f c + f d := extp _ _ (by
    rw [atId, comp_add, atId, atId, add_smul, map_add])
  have mul (c d : O) : f (c * d) = f d ≫ f c := extp _ _ (by
    rw [atId, ← Category.assoc, atId, comp, mul_smul])
  let act : ModuleObj O A := {
    homModule Y := {
      smul c x := x ≫ f c
      one_smul x := by change x ≫ f 1 = x; rw [one, Category.comp_id]
      mul_smul c d x := by change x ≫ f (c * d) = (x ≫ f d) ≫ f c; rw [mul, Category.assoc]
      smul_zero c := by have := additive c; exact AddMonObj.zero_comp _
      smul_add c x y := by have := additive c; exact add_comp x y _
      zero_smul x := by change x ≫ f 0 = 0; rw [zero, AddMonObj.comp_zero]
      add_smul c d x := by change x ≫ f (c + d) = _; rw [sum, comp_add]; rfl }
    comp_smul _ _ _ := (Category.assoc _ _ _).symm }
  refine ⟨act, (cart hp), fun {Y} ↦ ⟨(points hp).map_add, ?_⟩⟩
  intro c x
  exact (comp x c).symm

private theorem isSchemeTheoreticallyDominant_toImage {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f] :
    IsSchemeTheoreticallyDominant f.toImage := by
  rw [isSchemeTheoreticallyDominant_iff]
  have : QuasiCompact (f.toImage ≫ f.imageι) := by rw [f.toImage_imageι]; infer_instance
  have : QuasiCompact f.toImage := QuasiCompact.of_comp f.toImage f.imageι
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : Y.affineOpens ↦ ⟨f.imageι ⁻¹ᵁ U.1, U.2.preimage f.imageι⟩) ?_ ?_
  · have := f.imageι.preimage_iSup (fun U : Y.affineOpens ↦ U.1)
    rw [← this, iSup_affineOpens_eq_top]
    simp
  · intro U
    rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply,
      ← RingHom.injective_iff_ker_eq_bot]
    exact f.toImage_app_injective U

private theorem exists_arithmetic_ambient {k : Type} [CommRing k] [Algebra.FiniteType ℤ k]
    {X : Scheme.{0}} [IsAffine X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    ∃ (P : Scheme.{0}) (s : P ⟶ Spec (.of k)) (i : X ⟶ P),
      Variety.HasProjEmbedding s ∧ IsImmersion i ∧ i ≫ s = f := by
  classical
  let B := Γ(X, ⊤)
  let b : CommRingCat.of k ⟶ B := Spec.preimage (X.isoSpec.inv ≫ f)
  have hb : Spec.map b = X.isoSpec.inv ≫ f := Spec.map_preimage _
  let := b.hom.toAlgebra
  have ft : LocallyOfFiniteType (Spec.map b) := by rw [hb]; infer_instance
  have : Algebra.FiniteType k B := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ft
  have finiteB : Algebra.FiniteType ℤ B := Algebra.FiniteType.trans (S := k) inferInstance inferInstance
  obtain ⟨t, ht⟩ := finiteB.out
  let v : Option t → B := fun j ↦ j.elim 1 Subtype.val
  obtain ⟨φ, hv⟩ := ProjSpace.exists_hom_mul_coordSection_eq (v := v) (i := none)
    (show IsUnit (v none) from isUnit_one)
  have hsur : Function.Surjective φ := by
    have htop : (⊤ : Subalgebra ℤ B) ≤ φ.hom.toIntAlgHom.range := by
      rw [← ht, Algebra.adjoin_le_iff]
      intro x hx
      exact ⟨ProjSpace.coordSection none (some (⟨x, hx⟩ : t)), by simpa [v] using hv (some ⟨x, hx⟩)⟩
    exact fun x ↦ htop (Algebra.mem_top : x ∈ (⊤ : Subalgebra ℤ B))
  have hφ : IsClosedImmersion (Spec.map φ) := IsClosedImmersion.spec_of_surjective φ hsur
  let c := (ProjSpace.isAffineOpen_chart (none : Option t)).fromSpec
  have hc : IsOpenImmersion c := (ProjSpace.isAffineOpen_chart (none : Option t)).isOpenImmersion_fromSpec
  have hj : IsImmersion (Spec.map φ ≫ c) :=
    IsImmersion.isImmersion_iff_exists.mpr ⟨_, Spec.map φ, c, hφ, hc, rfl⟩
  let j := X.isoSpec.hom ≫ Spec.map φ ≫ c
  let p : ProjSpace (Option t) ⨯ Spec (.of k) ⟶ Spec (.of k) := prod.snd
  have emb : Variety.HasProjEmbedding p := ⟨isProjEmbedding_projSpace (κ := Option t) (S := Spec (.of k))⟩
  have : IsImmersion j := @IsImmersion.comp _ _ _ X.isoSpec.hom (Spec.map φ ≫ c) inferInstance hj
  have hcomp : IsImmersion (prod.lift j f ≫ prod.fst) := by rw [prod.lift_fst]; infer_instance
  exact ⟨_, p, prod.lift j f, emb, IsImmersion.of_comp _ prod.fst, prod.lift_snd _ _⟩

/-- Relative affine space embeds in a projective scheme over any commutative base ring. -/
theorem exists_affine_projective_ambient {k : Type} [CommRing k] {X : Scheme.{0}} [IsAffine X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    ∃ (P : Scheme.{0}) (q : P ⟶ Spec (.of k)) (j : X ⟶ P),
      Variety.HasProjEmbedding q ∧ IsImmersion j ∧ j ≫ q = f := by
  classical
  let B := Γ(X, ⊤)
  let b : CommRingCat.of k ⟶ B := Spec.preimage (X.isoSpec.inv ≫ f)
  have hb : Spec.map b = X.isoSpec.inv ≫ f := Spec.map_preimage _
  let := b.hom.toAlgebra
  have ft : LocallyOfFiniteType (Spec.map b) := by rw [hb]; infer_instance
  have : Algebra.FiniteType k B := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ft
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType k B›
  let P := MvPolynomial (Fin n) ℤ
  let u := specMap (algebraMap ℤ k)
  let v := specMap (algebraMap ℤ P)
  have : LocallyOfFiniteType v := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℤ P))
  obtain ⟨Q, q, j, hq, hj, hjq⟩ := exists_arithmetic_ambient v
  let j' : pullback u v ⟶ pullback u q :=
    pullback.lift (pullback.fst u v) (pullback.snd u v ≫ j) (by rw [Category.assoc, hjq, pullback.condition])
  have h : IsPullback (pullback.snd u v) j' j (pullback.snd u q) := by
    apply IsPullback.of_bot _ (pullback.lift_snd _ _ _).symm (IsPullback.of_hasPullback u q).flip
    rw [show j' ≫ pullback.fst u q = pullback.fst u v from pullback.lift_fst _ _ _, hjq]
    exact (IsPullback.of_hasPullback u v).flip
  have : IsImmersion j' := MorphismProperty.of_isPullback h hj
  let θ := (φ.comp (MvPolynomial.algebraTensorAlgEquiv ℤ k).toAlgHom).toRingHom
  have hθ : Function.Surjective θ := hφ.comp (MvPolynomial.algebraTensorAlgEquiv ℤ k).surjective
  let c := Spec.map (CommRingCat.ofHom θ) ≫ (pullbackSpecIso ℤ k P).inv
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom θ)) := IsClosedImmersion.spec_of_surjective _ hθ
  have hc : IsClosedImmersion c := IsClosedImmersion.comp _ _
  let a := X.isoSpec.hom ≫ c ≫ j'
  have : IsImmersion a := inferInstanceAs (IsImmersion (X.isoSpec.hom ≫ c ≫ j'))
  let z := pullback.fst u q
  have hcz : c ≫ pullback.fst u v = Spec.map b := by
    rw [show c = _ from rfl, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
    congr 1
    ext x
    exact (φ.comp (MvPolynomial.algebraTensorAlgEquiv ℤ k).toAlgHom).commutes x
  have hf : a ≫ z = f := by
    change (X.isoSpec.hom ≫ c ≫ j') ≫ pullback.fst u q = f
    rw [Category.assoc, Category.assoc, show j' ≫ pullback.fst u q = _ from pullback.lift_fst _ _ _,
      hcz, hb, Iso.hom_inv_id_assoc]
  obtain ⟨hQ⟩ := hq
  exact ⟨_, z, a, ⟨hQ.of_isPullback (IsPullback.of_hasPullback u q).flip⟩, inferInstance, hf⟩

/-- An affine scheme of finite type over any commutative base ring immerses into a proper scheme. -/
theorem exists_affine_proper_ambient {k : Type} [CommRing k] {X : Scheme.{0}} [IsAffine X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    ∃ (P : Scheme.{0}) (q : P ⟶ Spec (.of k)) (j : X ⟶ P),
      IsProper q ∧ IsImmersion j ∧ j ≫ q = f := by
  obtain ⟨P, q, j, _, hi, hj⟩ := exists_affine_projective_ambient f
  exact ⟨P, q, j, inferInstance, hi, hj⟩

/-- An integral separated scheme of finite type over a Noetherian affine base admits a birational
projective proper modification. -/
theorem exists_integral_projective_modification {R : Type} [CommRing R] [IsNoetherianRing R]
    (X : Scheme.{0}) [IsIntegral X] (f : X ⟶ Spec (.of R)) [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (X' : Scheme.{0}) (_ : IsIntegral X') (π : X' ⟶ X), IsProper π ∧ Surjective π ∧
      ∃ (P : Scheme.{0}) (s : P ⟶ Spec (.of R)) (q : X' ⟶ P),
        Variety.HasProjEmbedding s ∧ IsImmersion q ∧ q ≫ s = π ≫ f ∧
        ∃ (U : X.Opens) (i : U.toScheme ⟶ X'), Nonempty U ∧ IsOpenImmersion i ∧ i ≫ π = U.ι := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hA : ∀ y : X, ∃ A : X.Opens, IsAffineOpen A ∧ y ∈ A := fun y ↦ by
    obtain ⟨A, h₁, h₂, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
    exact ⟨A, h₁, h₂⟩
  choose A₀ hA₀ hyA using hA
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun y ↦ (A₀ y : Set X))
    (fun y ↦ (A₀ y).isOpen) (fun y _ ↦ Set.mem_iUnion.2 ⟨y, hyA y⟩)
  let A : T → X.Opens := fun i ↦ A₀ i
  have hcov : ∀ y : X, ∃ i : T, y ∈ A i := fun y ↦ by
    obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ y))
    exact ⟨⟨i, hi⟩, h⟩
  have hA (i : T) := (have : IsAffine (A i).toScheme := hA₀ i
    exists_affine_projective_ambient ((A i).ι ≫ f))
  choose P₀ s₀ j hproper hj hjt using hA
  let U : X.Opens := Finset.univ.inf A
  have hUA : ∀ i, U ≤ A i := fun i ↦ Finset.inf_le (Finset.mem_univ i)
  have hU : genericPoint X ∈ U := by
    have : ∀ i, genericPoint X ∈ A i := fun i ↦
      ((genericPoint_spec X).mem_open_set_iff (A i).isOpen).2 ⟨i, trivial, hyA i⟩
    refine Finset.inf_induction (p := fun V : X.Opens ↦ genericPoint X ∈ V) trivial
      (fun _ h _ h' ↦ ⟨h, h'⟩) fun i _ ↦ this i
  let Q (i : T) : Over (Spec (.of R)) := Over.mk (s₀ i)
  have (i : T) : Variety.HasProjEmbedding (Q i).hom := hproper i
  have (i : T) : IsProper (Q i).hom := inferInstance
  let B : Over (Spec (.of R)) := ∏ᶜ Q
  let P := B.left
  let s := B.hom
  let p (i : T) : P ⟶ P₀ i := (Pi.π Q i).left
  have hp (i : T) : p i ≫ s₀ i = s := (Pi.π Q i).w
  let leg (i : T) : Over.mk (U.ι ≫ f) ⟶ Q i :=
    Over.homMk (X.homOfLE (hUA i) ≫ j i)
      (by change (_ ≫ j i) ≫ s₀ i = U.ι ≫ f; rw [Category.assoc, hjt, X.homOfLE_ι_assoc])
  let H : Over.mk (U.ι ≫ f) ⟶ B := Pi.lift leg
  let h := H.left
  have hs : h ≫ s = U.ι ≫ f := H.w
  have hh (i : T) : h ≫ p i = X.homOfLE (hUA i) ≫ j i :=
    congrArg (fun u : Over.mk (U.ι ≫ f) ⟶ Q i ↦ u.left) (Pi.lift_comp_π leg i)
  have : IsProper s := inferInstanceAs (IsProper (∏ᶜ Q).hom)
  choose ι N _ emb using fun i ↦ (Variety.hasProjEmbedding_iff (Q i).hom).mp (hproper i)
  have proj : Variety.HasProjEmbedding s := ⟨LineBundle.isProjEmbedding_pi (Pi.π Q) emb (Pi.hom_ext _ _)⟩
  let g : U.toScheme ⟶ pullback f s := pullback.lift U.ι h hs.symm
  have g₁ : g ≫ pullback.fst f s = U.ι := pullback.lift_fst _ _ _
  have g₂ : g ≫ pullback.snd f s = h := pullback.lift_snd _ _ _
  have : IsImmersion (g ≫ pullback.fst f s) := by rw [g₁]; infer_instance
  have : IsImmersion g := IsImmersion.of_comp g (pullback.fst f s)
  have : QuasiCompact (g ≫ pullback.fst f s) := by rw [g₁]; infer_instance
  have : QuasiCompact g := QuasiCompact.of_comp g (pullback.fst f s)
  have := isSchemeTheoreticallyDominant_toImage g
  have : IsReduced g.image := IsSchemeTheoreticallyDominant.isReduced g.toImage
  let π : g.image ⟶ X := g.imageι ≫ pullback.fst f s
  let q : g.image ⟶ P := g.imageι ≫ pullback.snd f s
  have hπ : g.toImage ≫ π = U.ι := by rw [g.toImage_imageι_assoc, g₁]
  have hq : g.toImage ≫ q = h := by rw [g.toImage_imageι_assoc, g₂]
  have hπq : π ≫ f = q ≫ s := by rw [Category.assoc, Category.assoc, pullback.condition]
  have key : ∀ i, (π ⁻¹ᵁ A i).ι ≫ q ≫ p i = π ∣_ A i ≫ j i := by
    intro i
    obtain ⟨σ, _, e₁, e₂⟩ := ModelDescent.exists_dominant_lift π (hUA i) g.toImage hπ
    have := hproper i
    refine ext_of_isDominant_of_isSeparated (s₀ i) ?_ σ ?_
    · rw [Category.assoc, Category.assoc, hp, ← hπq, Category.assoc (π ∣_ A i), hjt,
        morphismRestrict_ι_assoc]
    · rw [reassoc_of% e₁, reassoc_of% hq, hh, reassoc_of% e₂]
  have : ∀ i, IsImmersion (j i) := hj
  let V : ∀ i, (P₀ i).Opens := fun i ↦ (j i).coborderRange
  have hV : ∀ i (x : g.image), π x ∈ A i → (q ≫ p i) x ∈ V i := by
    intro i x hx
    have e : ((π ⁻¹ᵁ A i).ι ≫ q ≫ p i) ⟨x, hx⟩ = (π ∣_ A i ≫ j i) ⟨x, hx⟩ := by rw [key i]
    change ((π ⁻¹ᵁ A i).ι ≫ q ≫ p i) ⟨x, hx⟩ ∈ V i
    rw [e]
    exact subset_coborder ⟨_, rfl⟩
  let W : P.Opens := ⨆ i, p i ⁻¹ᵁ V i
  have hW : Set.range q ⊆ Set.range W.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    obtain ⟨i, hi⟩ := hcov (π x)
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hV i x hi⟩
  let q' : g.image ⟶ W.toScheme := IsOpenImmersion.lift W.ι q hW
  have hq' : q' ≫ W.ι = q := IsOpenImmersion.lift_fac _ _ _
  have hπq' : π ≫ f = q' ≫ W.ι ≫ s := by rw [reassoc_of% hq', hπq]
  have hcl : IsClosedImmersion (pullback.lift π q' hπq') := by
    let e : pullback f (W.ι ≫ s) ⟶ pullback f s :=
      pullback.lift (pullback.fst f (W.ι ≫ s)) (pullback.snd f (W.ι ≫ s) ≫ W.ι)
        (by rw [pullback.condition, Category.assoc])
    have e₁ : e ≫ pullback.fst f s = pullback.fst f (W.ι ≫ s) := pullback.lift_fst _ _ _
    have e₂ : e ≫ pullback.snd f s = pullback.snd f (W.ι ≫ s) ≫ W.ι := pullback.lift_snd _ _ _
    have : Mono e := by
      refine ⟨fun a b hab ↦ pullback.hom_ext ?_ ?_⟩
      · simpa only [Category.assoc, e₁] using congr($hab ≫ pullback.fst f s)
      · rw [← cancel_mono W.ι]
        simpa only [Category.assoc, e₂] using congr($hab ≫ pullback.snd f s)
    have he : pullback.lift π q' hπq' ≫ e = g.imageι := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, e₁, pullback.lift_fst]
      · rw [Category.assoc, e₂, pullback.lift_snd_assoc, hq']
    have : IsClosedImmersion (pullback.lift π q' hπq' ≫ e) := by rw [he]; infer_instance
    exact IsClosedImmersion.of_comp _ e
  let O : T → W.toScheme.Opens := fun i ↦ (W.ι ≫ p i) ⁻¹ᵁ V i
  have hO : iSup O = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 y.2
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩
  have hloc : ∀ i, IsClosedImmersion (q' ∣_ O i) := by
    intro i
    have hr : Set.range g.toImage ⊆ Set.range (q' ⁻¹ᵁ O i).ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      have hx : (g.toImage ≫ π) x ∈ A i := by
        rw [hπ]
        exact hUA i x.2
      change (q' ≫ W.ι ≫ p i) (g.toImage x) ∈ V i
      rw [reassoc_of% hq']
      exact hV i _ hx
    have hσ := IsOpenImmersion.lift_fac (q' ⁻¹ᵁ O i).ι g.toImage hr
    have : IsDominant (IsOpenImmersion.lift (q' ⁻¹ᵁ O i).ι g.toImage hr ≫ (q' ⁻¹ᵁ O i).ι) := by
      rw [hσ]; infer_instance
    have : IsDominant (IsOpenImmersion.lift (q' ⁻¹ᵁ O i).ι g.toImage hr) :=
      IsDominant.of_comp_of_isOpenImmersion _ (q' ⁻¹ᵁ O i).ι
    refine ModelDescent.isClosedImmersion_morphismRestrict f (W.ι ≫ s) π q' hπq' (A i) (O i)
      ((V i).ι ≫ s₀ i) ((W.ι ≫ p i) ∣_ V i) ?_ (j i).liftCoborder ?_
      (IsOpenImmersion.lift (q' ⁻¹ᵁ O i).ι g.toImage hr) (X.homOfLE (hUA i)) ?_ ?_
    · rw [morphismRestrict_ι_assoc, Category.assoc, hp]
    · rw [Scheme.Hom.liftCoborder_ι_assoc, hjt]
    · rw [← cancel_mono (V i).ι, Category.assoc, Category.assoc, Category.assoc,
        morphismRestrict_ι, Scheme.Hom.liftCoborder_ι, morphismRestrict_ι_assoc, reassoc_of% hσ,
        reassoc_of% hq', reassoc_of% hq, hh]
    · rw [X.homOfLE_ι, reassoc_of% hσ, hπ]
  have : IsClosedImmersion q' :=
    IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion) O hO hloc
  have : IsImmersion q := by rw [← hq']; infer_instance
  have : IsProper π := by infer_instance
  have : IsDominant U.ι := ⟨by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact U.isOpen.dense ⟨_, hU⟩⟩
  have : IsDominant (g.toImage ≫ π) := by rw [hπ]; infer_instance
  have : IsDominant π := IsDominant.of_comp g.toImage π
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have : IrreducibleSpace U.toScheme := inferInstanceAs (IrreducibleSpace U)
  have : IrreducibleSpace g.image := (irreducibleSpace_def _).mpr (by
    change IsIrreducible (Set.univ : Set g.image)
    rw [← g.toImage.denseRange.closure_range, ← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ U.toScheme).image g.toImage
      g.toImage.continuous.continuousOn).closure)
  exact ⟨g.image, isIntegral_of_irreducibleSpace_of_isReduced _, π, inferInstance,
    surjective_of_isDominant_of_isClosed_range π π.isClosedMap.isClosed_range,
    P, s, q, proj, inferInstance, hπq.symm, U, g.toImage, inferInstance, inferInstance, hπ⟩

/-- Integral proper modification over a Noetherian affine base. -/
theorem exists_integral_proper_modification {R : Type} [CommRing R] [IsNoetherianRing R]
    (X : Scheme.{0}) [IsIntegral X] (f : X ⟶ Spec (.of R)) [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (X' : Scheme.{0}) (_ : IsIntegral X') (π : X' ⟶ X), IsProper π ∧ Surjective π ∧
      ∃ (P : Scheme.{0}) (s : P ⟶ Spec (.of R)) (q : X' ⟶ P),
        IsProper s ∧ IsImmersion q ∧ q ≫ s = π ≫ f := by
  obtain ⟨Y, _, π, hπ, hs, P, s, q, _, hq, e, _⟩ := exists_integral_projective_modification X f
  exact ⟨Y, inferInstance, π, hπ, hs, P, s, q, inferInstance, hq, e⟩

/-- A proper integral scheme over a Noetherian affine base has a projective proper birational
cover via a specified common dense open. -/
theorem exists_birational_projective_cover {R : Type} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{0}} [IsIntegral X] (f : X ⟶ Spec (.of R)) [IsProper f] :
    ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (π : Y ⟶ X),
      IsProper π ∧ Surjective π ∧ Variety.HasProjEmbedding (π ≫ f) ∧
      ∃ (U : X.Opens) (i : U.toScheme ⟶ Y), Nonempty U ∧ IsOpenImmersion i ∧ i ≫ π = U.ι := by
  obtain ⟨Y, _, π, pr, sur, P, s, q, emb, im, e, U, i, ne, op, h⟩ :=
    exists_integral_projective_modification X f
  have : IsProper (q ≫ s) := e ▸ inferInstanceAs (IsProper (π ≫ f))
  have : IsProper q := IsProper.of_comp q s
  have : IsClosedImmersion q := .of_isPreimmersion q q.isClosedMap.isClosed_range
  obtain ⟨hL⟩ := emb
  exact ⟨Y, inferInstance, π, pr, sur, e ▸ ⟨hL.comp q⟩, U, i, ne, op, h⟩

end New.WeakNeron.Prereqs
