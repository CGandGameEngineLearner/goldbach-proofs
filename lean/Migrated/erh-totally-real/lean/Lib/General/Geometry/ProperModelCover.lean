import Lib.General.Geometry.ProperModelCharts
import Lib.General.Geometry.SerreTheorem

/-! # Proper covers for spreading over arithmetic rings

The graph closure of the common affine-chart map gives a proper cover.
Each covering scheme immerses in a proper ambient scheme, the finite product
of the ambient chart schemes. Adapted from the release proof of Chow's lemma in ChowLemmaQuasiProjective. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits
namespace New.ModelDescent
universe u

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

open Scheme.IdealSheafData in
theorem isReduced_subscheme_vanishingIdeal {X : Scheme.{u}} (Z : TopologicalSpace.Closeds X) :
    IsReduced (vanishingIdeal Z).subscheme := by
  have : ∀ U, IsReduced ((vanishingIdeal Z).subschemeCover.openCover.X U) := fun U => by
    refine (affine_isReduced_iff (.of (Γ(X, U.1) ⧸ (vanishingIdeal Z).ideal U))).mpr ?_
    refine (Ideal.isRadical_iff_quotient_reduced _).mp ?_
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  exact IsReduced.of_openCover _ (vanishingIdeal Z).subschemeCover.openCover

open Scheme.IdealSheafData in

open TopologicalSpace in
theorem isIntegral_subscheme_vanishingIdeal {X : Scheme.{0}} (Z : Closeds X)
    (h : IsIrreducible (Z : Set X)) :
    IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  have : IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme :=
    isReduced_subscheme_vanishingIdeal Z
  have hr : Set.range (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι = (Z : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have : IrreducibleSpace (Set.range (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι) :=
    Subtype.irreducibleSpace (by rw [hr]; exact h)
  let f := (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph
  have : IrreducibleSpace (Scheme.IdealSheafData.vanishingIdeal Z).subscheme :=
    Function.Surjective.irreducibleSpace f.symm.continuous f.symm.surjective
  exact isIntegral_of_irreducibleSpace_of_isReduced _

open TopologicalSpace in
theorem exists_integral_closed_cover :
    ∀ (X : Scheme.{0}) [IsNoetherian X], ∃ (n : ℕ) (Z : Fin n → Scheme.{0}) (j : ∀ i, Z i ⟶ X),
      (∀ i, IsIntegral (Z i) ∧ IsClosedImmersion (j i)) ∧ ∀ x : X, ∃ i, x ∈ Set.range (j i) := by
  intro X _
  have : Finite (irreducibleComponents X) :=
    (finite_irreducibleComponents_of_isNoetherian (X := X)).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (irreducibleComponents X)
  let C : Fin n → Closeds X := fun i =>
    ⟨(e.symm i).1, isClosed_of_mem_irreducibleComponents _ (e.symm i).2⟩
  refine ⟨n, fun i => (Scheme.IdealSheafData.vanishingIdeal (C i)).subscheme,
    fun i => (Scheme.IdealSheafData.vanishingIdeal (C i)).subschemeι,
    fun i => ⟨isIntegral_subscheme_vanishingIdeal (C i) (e.symm i).2.1, inferInstance⟩,
    fun x => ⟨e ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩, ?_⟩⟩
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  show x ∈ (e.symm (e _)).1
  rw [Equiv.symm_apply_apply]
  exact mem_irreducibleComponent

theorem exists_dominant_lift {X X' : Scheme.{0}} (π : X' ⟶ X) {U W : X.Opens} (h : U ≤ W)
    (t : U.toScheme ⟶ X') [IsDominant t] (ht : t ≫ π = U.ι) :
    ∃ σ : U.toScheme ⟶ (π ⁻¹ᵁ W).toScheme, IsDominant σ ∧ σ ≫ (π ⁻¹ᵁ W).ι = t ∧
      σ ≫ π ∣_ W = X.homOfLE h := by
  have hr : Set.range t ⊆ Set.range (π ⁻¹ᵁ W).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change π (t x) ∈ W
    rw [← Scheme.Hom.comp_apply, ht]
    exact h x.2
  have e := IsOpenImmersion.lift_fac (π ⁻¹ᵁ W).ι t hr
  refine ⟨IsOpenImmersion.lift (π ⁻¹ᵁ W).ι t hr, ?_, e, ?_⟩
  · have : IsDominant (IsOpenImmersion.lift (π ⁻¹ᵁ W).ι t hr ≫ (π ⁻¹ᵁ W).ι) := by
      rwa [e]
    exact IsDominant.of_comp_of_isOpenImmersion _ (π ⁻¹ᵁ W).ι
  · rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, reassoc_of% e, ht, X.homOfLE_ι]

theorem exists_lift_of_isDominant {D Y V A : Scheme.{0}} [IsReduced Y] (σ : D ⟶ Y) [IsDominant σ]
    (r : Y ⟶ V) (k : A ⟶ V) [IsClosedImmersion k] (a : D ⟶ A) (h : σ ≫ r = a ≫ k) :
    ∃ φ : Y ⟶ A, φ ≫ k = r := by
  have hl : pullback.lift σ a h ≫ pullback.fst r k = σ := pullback.lift_fst _ _ _
  have : IsDominant (pullback.lift σ a h ≫ pullback.fst r k) := by rw [hl]; infer_instance
  have : IsDominant (pullback.fst r k) := IsDominant.of_comp (pullback.lift σ a h) _
  have : Surjective (pullback.fst r k) :=
    surjective_of_isDominant_of_isClosed_range _ (pullback.fst r k).isClosedEmbedding.isClosed_range
  have : IsIso (pullback.fst r k) := isIso_of_isClosedImmersion_of_surjective _
  exact ⟨inv (pullback.fst r k) ≫ pullback.snd r k, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

theorem isClosedImmersion_morphismRestrict {S X B X' T D : Scheme.{0}} (f : X ⟶ S) [IsSeparated f]
    (u : B ⟶ S) [IsReduced X'] (π : X' ⟶ X) (b : X' ⟶ B) (hπb : π ≫ f = b ≫ u)
    [IsClosedImmersion (pullback.lift π b hπb)] (A : X.Opens) (O : B.Opens) (τ : T ⟶ S)
    (ρ : O.toScheme ⟶ T) (hρ : ρ ≫ τ = O.ι ≫ u) (k : A.toScheme ⟶ T) [IsClosedImmersion k]
    (hk : k ≫ τ = A.ι ≫ f) (σ : D ⟶ (b ⁻¹ᵁ O).toScheme) [IsDominant σ] (a : D ⟶ A.toScheme)
    (h₁ : σ ≫ b ∣_ O ≫ ρ = a ≫ k) (h₂ : a ≫ A.ι = σ ≫ (b ⁻¹ᵁ O).ι ≫ π) :
    IsClosedImmersion (b ∣_ O) := by
  obtain ⟨φ, hφ⟩ := exists_lift_of_isDominant σ (b ∣_ O ≫ ρ) k a h₁
  have hσφ : σ ≫ φ = a := by
    rw [← cancel_mono k, Category.assoc, hφ, h₁]
  have hφι : φ ≫ A.ι = (b ⁻¹ᵁ O).ι ≫ π := by
    refine ext_of_isDominant_of_isSeparated f ?_ σ ?_
    · rw [Category.assoc, Category.assoc, ← hk, reassoc_of% hφ, hρ, morphismRestrict_ι_assoc,
        hπb]
    · rw [reassoc_of% hσφ, h₂]
  have hc : (pullback.snd ρ k ≫ A.ι) ≫ f = (pullback.fst ρ k ≫ O.ι) ≫ u := by
    rw [Category.assoc, Category.assoc, ← hk, ← hρ, pullback.condition_assoc]
  let c : pullback ρ k ⟶ pullback f u := pullback.lift _ _ hc
  have c₁ : c ≫ pullback.fst f u = pullback.snd ρ k ≫ A.ι := pullback.lift_fst _ _ _
  have c₂ : c ≫ pullback.snd f u = pullback.fst ρ k ≫ O.ι := pullback.lift_snd _ _ _
  have : Mono c := by
    have : Mono (c ≫ pullback.snd f u) := by rw [c₂]; infer_instance
    exact mono_of_mono c (pullback.snd f u)
  let m : (b ⁻¹ᵁ O).toScheme ⟶ pullback ρ k := pullback.lift (b ∣_ O) φ hφ.symm
  have m₁ : m ≫ pullback.fst ρ k = b ∣_ O := pullback.lift_fst _ _ _
  have m₂ : m ≫ pullback.snd ρ k = φ := pullback.lift_snd _ _ _
  have hw : (b ⁻¹ᵁ O).ι ≫ pullback.lift π b hπb = m ≫ c := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, c₁, reassoc_of% m₂, hφι]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, c₂, reassoc_of% m₁,
        morphismRestrict_ι]
  have sq : IsPullback (b ⁻¹ᵁ O).ι m (pullback.lift π b hπb) c := by
    have hr : ∀ {Z : Scheme.{0}} (x : Z ⟶ X') (y : Z ⟶ pullback ρ k),
        x ≫ pullback.lift π b hπb = y ≫ c → Set.range x ⊆ Set.range (b ⁻¹ᵁ O).ι := by
      intro Z x y e
      have e' : x ≫ b = (y ≫ pullback.fst ρ k) ≫ O.ι := by
        have := congr($e ≫ pullback.snd f u)
        simpa only [Category.assoc, pullback.lift_snd, c₂] using this
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      change (x ≫ b) z ∈ O
      rw [e']
      exact ((y ≫ pullback.fst ρ k) z).2
    refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
      (fun s ↦ IsOpenImmersion.lift (b ⁻¹ᵁ O).ι s.fst (hr _ _ s.condition)) (fun s ↦ ?_)
      (fun s ↦ ?_) (fun s n h₃ _ ↦ ?_)⟩⟩
    · exact IsOpenImmersion.lift_fac _ _ _
    · rw [← cancel_mono c, Category.assoc, ← hw, IsOpenImmersion.lift_fac_assoc, s.condition]
    · rw [← cancel_mono (b ⁻¹ᵁ O).ι, IsOpenImmersion.lift_fac, h₃]
  have : IsClosedImmersion m := MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq ‹_›
  rw [← m₁]
  infer_instance

/-- An integral separated arithmetic scheme admits a proper surjective modification
immersed into a proper scheme over the base. -/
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
  let leg (i : T) : Over.mk (U.ι ≫ f) ⟶ Q i := Over.homMk (X.homOfLE (hUA i) ≫ j i) (by change (_ ≫ j i) ≫ s₀ i = U.ι ≫ f; rw [Category.assoc, hjt, X.homOfLE_ι_assoc])
  let H : Over.mk (U.ι ≫ f) ⟶ B := Pi.lift leg
  let h := H.left
  have hs : h ≫ s = U.ι ≫ f := H.w
  have hh (i : T) : h ≫ p i = X.homOfLE (hUA i) ≫ j i := congrArg (fun u : Over.mk (U.ι ≫ f) ⟶ Q i ↦ u.left) (Pi.lift_comp_π leg i)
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
  have hπq : π ≫ f = q ≫ s := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have key : ∀ i, (π ⁻¹ᵁ A i).ι ≫ q ≫ p i = π ∣_ A i ≫ j i := by
    intro i
    obtain ⟨σ, _, e₁, e₂⟩ := exists_dominant_lift π (hUA i) g.toImage hπ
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
    refine isClosedImmersion_morphismRestrict f (W.ι ≫ s) π q' hπq' (A i) (O i)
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

  have : Nonempty U := ⟨⟨_,hU⟩⟩
  have : IrreducibleSpace U.toScheme := inferInstanceAs (IrreducibleSpace U)
  have : IrreducibleSpace g.image := (irreducibleSpace_def _).mpr (by
    change IsIrreducible (Set.univ : Set g.image)
    rw [← g.toImage.denseRange.closure_range, ← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ U.toScheme).image g.toImage g.toImage.continuous.continuousOn).closure)
  exact ⟨g.image, isIntegral_of_irreducibleSpace_of_isReduced _, π, inferInstance, surjective_of_isDominant_of_isClosed_range π π.isClosedMap.isClosed_range,
    P, s, q, proj, inferInstance, hπq.symm,U,g.toImage,inferInstance,inferInstance,hπ⟩

/-- The ambient projective embedding yields a proper modification without chosen coordinates. -/
theorem exists_integral_proper_modification {R : Type} [CommRing R] [IsNoetherianRing R]
    (X : Scheme.{0}) [IsIntegral X] (f : X ⟶ Spec (.of R)) [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (X' : Scheme.{0}) (_ : IsIntegral X') (π : X' ⟶ X), IsProper π ∧ Surjective π ∧
      ∃ (P : Scheme.{0}) (s : P ⟶ Spec (.of R)) (q : X' ⟶ P),
        IsProper s ∧ IsImmersion q ∧ q ≫ s = π ≫ f := by
  obtain ⟨Y,_,π,hπ,hs,P,s,q,_,hq,e,_⟩ := exists_integral_projective_modification X f
  exact ⟨Y,inferInstance,π,hπ,hs,P,s,q,inferInstance,hq,e⟩


/-- An integral separated scheme of finite type over a noetherian affine base
has a proper surjective modification immersed in a proper ambient scheme. -/
theorem exists_proper_modification {R : Type} [CommRing R] [IsNoetherianRing R]
    (X : Scheme.{0}) [IsIntegral X] (f : X ⟶ Spec (.of R)) [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (X' : Scheme.{0}) (π : X' ⟶ X), IsProper π ∧ Surjective π ∧
      ∃ (P : Scheme.{0}) (s : P ⟶ Spec (.of R)) (q : X' ⟶ P),
        IsProper s ∧ IsImmersion q ∧ q ≫ s = π ≫ f := by
  obtain ⟨Y,_,π,h⟩ := exists_integral_proper_modification X f
  exact ⟨Y,π,h⟩

/-- A proper integral scheme over a noetherian affine base has a projective
proper cover that is birational via a specified common dense open. -/
theorem exists_birational_projective_cover {R : Type} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{0}} [IsIntegral X] (f : X ⟶ Spec (.of R)) [IsProper f] :
    ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (π : Y ⟶ X),
      IsProper π ∧ Surjective π ∧ Variety.HasProjEmbedding (π ≫ f) ∧
      ∃ (U : X.Opens) (i : U.toScheme ⟶ Y), Nonempty U ∧ IsOpenImmersion i ∧ i ≫ π = U.ι := by
  obtain ⟨Y,_,π,pr,sur,P,s,q,emb,im,e,U,i,ne,op,h⟩ := exists_integral_projective_modification X f
  have : IsProper (q ≫ s) := e ▸ inferInstanceAs (IsProper (π ≫ f))
  have : IsProper q := IsProper.of_comp q s
  have : IsClosedImmersion q := .of_isPreimmersion q q.isClosedMap.isClosed_range
  obtain ⟨hL⟩ := emb
  exact ⟨Y,inferInstance,π,pr,sur,e ▸ ⟨hL.comp q⟩,U,i,ne,op,h⟩

end New.ModelDescent
