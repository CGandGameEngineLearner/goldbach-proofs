import Lib.Shimura.AbelianScheme.Pairings
import Lib.Shimura.Uniformisation.HolomorphicFamilies

/-! # Products of abelian schemes and the square of a marked uniformisation

The projections of the product recover the two exponential maps.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory Filter
open scoped Topology

namespace New

section SquareAbelianScheme

variable {S : Scheme.{0}}

private lemma smooth_prod {A B : Over S} [iA : IsAbelianScheme A] [iB : IsAbelianScheme B] :
    Smooth (A ⊗ B).hom := by
  have h_pb : IsPullback (pullback.fst A.hom B.hom) (pullback.snd A.hom B.hom) A.hom B.hom :=
    IsPullback.of_hasPullback A.hom B.hom
  have h_fst_smooth : Smooth (pullback.fst A.hom B.hom) :=
    MorphismProperty.of_isPullback h_pb.flip iB.toSmooth
  exact MorphismProperty.comp_mem _ _ _ h_fst_smooth iA.toSmooth

private lemma nsmul_surjective_prod {A B : Over S} [iA : IsAbelianScheme A] [iB : IsAbelianScheme B]
    {m : ℕ} (hm : m ≠ 0) : Surjective (m • 𝟙 (A ⊗ B)).left := by
  have h_pb : IsPullback (pullback.fst A.hom B.hom) (pullback.snd A.hom B.hom) A.hom B.hom :=
    IsPullback.of_hasPullback A.hom B.hom
  have h_eq : (m • 𝟙 (A ⊗ B)).left =
      pullback.map A.hom B.hom A.hom B.hom (m • 𝟙 A).left (m • 𝟙 B).left (𝟙 S)
        (by simp) (by simp) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      have h1 : (m • 𝟙 (A ⊗ B)) ≫ fst A B = fst A B ≫ (m • 𝟙 A) := by
        rw [nsmul_comp, Category.id_comp, comp_nsmul, Category.comp_id]
      exact congrArg Over.Hom.left h1
    · rw [pullback.lift_snd]
      have h2 : (m • 𝟙 (A ⊗ B)) ≫ snd A B = snd A B ≫ (m • 𝟙 B) := by
        rw [nsmul_comp, Category.id_comp, comp_nsmul, Category.comp_id]
      exact congrArg Over.Hom.left h2
  rw [h_eq]
  let f₁ := pullback.map A.hom B.hom A.hom B.hom (m • 𝟙 A).left (𝟙 B.left) (𝟙 S)
    (by simp) (by simp)
  let f₂ := pullback.map A.hom B.hom A.hom B.hom (𝟙 A.left) (m • 𝟙 B).left (𝟙 S)
    (by simp) (by simp)
  have h1 : Surjective f₁ := by
    have hpb₁ : IsPullback f₁ (pullback.fst A.hom B.hom) (pullback.fst A.hom B.hom)
        (m • 𝟙 A).left :=
      IsPullback.of_right (by simpa [f₁] using h_pb.flip) (by simp [f₁]) h_pb.flip
    exact MorphismProperty.of_isPullback hpb₁.flip (iA.nsmul_surjective m hm)
  have h2 : Surjective f₂ := by
    have hpb₂ : IsPullback f₂ (pullback.snd A.hom B.hom) (pullback.snd A.hom B.hom)
        (m • 𝟙 B).left :=
      IsPullback.of_right (by simpa [f₂] using h_pb) (by simp [f₂]) h_pb
    exact MorphismProperty.of_isPullback hpb₂.flip (iB.nsmul_surjective m hm)
  have hcomp :
      pullback.map A.hom B.hom A.hom B.hom (m • 𝟙 A).left (m • 𝟙 B).left (𝟙 S)
        (by simp) (by simp) = f₁ ≫ f₂ := by
    apply pullback.hom_ext <;> simp [f₁, f₂]
  rw [hcomp]
  exact inferInstance

set_option warn.classDefReducibility false in
/-- The fibre product `A ⊗ B` of two abelian schemes over `S` is an abelian scheme over `S`. -/
noncomputable def IsAbelianScheme.prod {A B : Over S} [IsAbelianScheme A]
    [IsAbelianScheme B] : IsAbelianScheme (A ⊗ B) :=
  IsAbelianScheme.mk (toSmooth := smooth_prod) fun _ hm ↦ nsmul_surjective_prod hm

end SquareAbelianScheme

section SquareUniformisation

variable {O X ι : Type} [CommRing O] [ValuativeArc O] [Fintype X] [Finite ι]
  {A : Over (Spec ⟨O⟩)} [AddObj A] {N : LineBundle A.left ι}

private abbrev pairToFin2 (X : Type) : ((X → ℂ) × (X → ℂ)) ≃L[ℂ] (Fin 2 × X → ℂ) where
  toFun p ij := if ij.1 = 0 then p.1 ij.2 else p.2 ij.2
  invFun z := (fun x ↦ z (0, x), fun x ↦ z (1, x))
  left_inv p := by ext x <;> simp
  right_inv z := by
    ext ⟨i, x⟩
    fin_cases i <;> simp
  map_add' p q := by ext ⟨i, x⟩; fin_cases i <;> simp
  map_smul' c p := by ext ⟨i, x⟩; fin_cases i <;> simp
  continuous_toFun := by
    refine continuous_pi fun ⟨i, x⟩ ↦ ?_
    fin_cases i
    · exact (continuous_apply x).comp continuous_fst
    · exact (continuous_apply x).comp continuous_snd
  continuous_invFun :=
    Continuous.prodMk (continuous_pi fun x ↦ continuous_apply (0, x))
      (continuous_pi fun x ↦ continuous_apply (1, x))

/-- The canonical product uniformisation of `A ⊗ A` by `Fin 2 × X → ℂ` induced by a
uniformisation `U` of `A` by `X → ℂ` and a projective embedding `hemb : N.IsProjEmbedding A.hom`. -/
noncomputable def Uniformisation.square (U : Uniformisation A (X → ℂ))
    (hemb : N.IsProjEmbedding A.hom) :
    Uniformisation (A ⊗ A) (Fin 2 × X → ℂ) := by
  let e₀ : (Fin 2 × X → ℂ) →L[ℂ] (X → ℂ) :=
    (ContinuousLinearMap.fst ℂ _ _).comp (pairToFin2 X).symm.toContinuousLinearMap
  let e₁ : (Fin 2 × X → ℂ) →L[ℂ] (X → ℂ) :=
    (ContinuousLinearMap.snd ℂ _ _).comp (pairToFin2 X).symm.toContinuousLinearMap
  let expSq : (Fin 2 × X → ℂ) →+ (𝟙_ (Over (Spec ⟨O⟩)) ⟶ A ⊗ A) :=
    { toFun := fun z ↦ CartesianMonoidalCategory.lift (U.expMap (fun x ↦ z (0, x)))
        (U.expMap (fun x ↦ z (1, x)))
      map_zero' := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [lift_fst, AddMonObj.zero_comp]
          exact map_zero U.expMap
        · simp only [lift_snd, AddMonObj.zero_comp]
          exact map_zero U.expMap
      map_add' := fun z w ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [lift_fst, add_comp]
          exact map_add U.expMap (fun x ↦ z (0, x)) (fun x ↦ w (0, x))
        · simp only [lift_snd, add_comp]
          exact map_add U.expMap (fun x ↦ z (1, x)) (fun x ↦ w (1, x)) }
  let L_sq : Submodule ℤ (Fin 2 × X → ℂ) :=
    (U.lattice.prod U.lattice).map ((pairToFin2 X).toLinearEquiv.restrictScalars ℤ).toLinearMap
  have hmem_L (z : Fin 2 × X → ℂ) :
      z ∈ L_sq ↔ (fun x ↦ z (0, x)) ∈ U.lattice ∧ (fun x ↦ z (1, x)) ∈ U.lattice := by
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact ⟨by simpa [pairToFin2] using ha, by simpa [pairToFin2] using hb⟩
    · rintro ⟨h0, h1⟩
      exact ⟨(fun x ↦ z (0, x), fun x ↦ z (1, x)), ⟨h0, h1⟩, (pairToFin2 X).apply_symm_apply z⟩
  have h_disc : DiscreteTopology (L_sq : Set (Fin 2 × X → ℂ)) := by
    have hU_disc : DiscreteTopology (U.lattice : Set (X → ℂ)) :=
      inferInstanceAs (DiscreteTopology U.lattice)
    have h_prod : DiscreteTopology ((U.lattice.prod U.lattice : Submodule ℤ ((X → ℂ) × (X → ℂ))) :
        Set ((X → ℂ) × (X → ℂ))) := by
      have hset : ((U.lattice.prod U.lattice : Submodule ℤ ((X → ℂ) × (X → ℂ))) :
          Set ((X → ℂ) × (X → ℂ))) = (U.lattice : Set (X → ℂ)) ×ˢ (U.lattice : Set (X → ℂ)) := rfl
      rw [hset]
      exact (Homeomorph.Set.prod (U.lattice : Set (X → ℂ)) (U.lattice : Set (X → ℂ))).discreteTopology_iff.2
        inferInstance
    let h_homeo : ((U.lattice.prod U.lattice : Submodule ℤ ((X → ℂ) × (X → ℂ))) :
        Set ((X → ℂ) × (X → ℂ))) ≃ₜ (L_sq : Set (Fin 2 × X → ℂ)) :=
      (pairToFin2 X).toHomeomorph.image _ |>.trans (Homeomorph.setCongr rfl)
    exact h_homeo.discreteTopology_iff.1 h_prod
  have h_span : Submodule.span ℝ (L_sq : Set (Fin 2 × X → ℂ)) = ⊤ := by
    have h_prod_span : Submodule.span ℝ ((U.lattice.prod U.lattice : Submodule ℤ ((X → ℂ) × (X → ℂ))) :
        Set ((X → ℂ) × (X → ℂ))) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨a, b⟩ _
      have ha : a ∈ Submodule.span ℝ (U.lattice : Set (X → ℂ)) := by
        rw [IsZLattice.span_top (K := ℝ) (L := U.lattice)]; trivial
      have hb : b ∈ Submodule.span ℝ (U.lattice : Set (X → ℂ)) := by
        rw [IsZLattice.span_top (K := ℝ) (L := U.lattice)]; trivial
      have h1 : (a, (0 : X → ℂ)) ∈ Submodule.span ℝ ((U.lattice.prod U.lattice : Submodule ℤ _) : Set _) := by
        have h_img := Submodule.apply_mem_span_image_of_mem_span (LinearMap.inl ℝ (X → ℂ) (X → ℂ)) ha
        refine Submodule.span_mono ?_ h_img
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨hv, U.lattice.zero_mem⟩
      have h2 : ((0 : X → ℂ), b) ∈ Submodule.span ℝ ((U.lattice.prod U.lattice : Submodule ℤ _) : Set _) := by
        have h_img := Submodule.apply_mem_span_image_of_mem_span (LinearMap.inr ℝ (X → ℂ) (X → ℂ)) hb
        refine Submodule.span_mono ?_ h_img
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨U.lattice.zero_mem, hv⟩
      simpa using Submodule.add_mem _ h1 h2
    let fR : ((X → ℂ) × (X → ℂ)) →ₗ[ℝ] (Fin 2 × X → ℂ) :=
      ((pairToFin2 X).toLinearEquiv.restrictScalars ℝ).toLinearMap
    have h_eq_set : (L_sq : Set (Fin 2 × X → ℂ)) =
        fR '' ((U.lattice.prod U.lattice : Submodule ℤ _) : Set _) := rfl
    rw [h_eq_set, ← Submodule.map_span, h_prod_span, Submodule.map_top]
    exact LinearMap.range_eq_top.2 (pairToFin2 X).surjective
  haveI : IsZLattice ℝ L_sq := ⟨h_span⟩
  have h_fst_at (w : Fin 2 × X → ℂ) :
      atGeneric expSq w ≫ (fst A A).left = atGeneric U.expMap (e₀ w) := by
    change (toUnit (Over.mk ValuativeArc.genericPt) ≫ (expSq w ≫ fst A A)).left = _
    have h1 : expSq w ≫ fst A A = U.expMap (e₀ w) := lift_fst _ _
    rw [h1]
    rfl
  have h_snd_at (w : Fin 2 × X → ℂ) :
      atGeneric expSq w ≫ (snd A A).left = atGeneric U.expMap (e₁ w) := by
    change (toUnit (Over.mk ValuativeArc.genericPt) ≫ (expSq w ≫ snd A A)).left = _
    have h1 : expSq w ≫ snd A A = U.expMap (e₁ w) := lift_snd _ _
    rw [h1]
    rfl
  have h_hol : ∀ z : Fin 2 × X → ℂ, HolomorphicAt (atGeneric expSq) z := by
    intro z
    have : IsProper A.hom := hemb.isProper
    refine HasGermAt.of_jointly_mono ![fst A A, snd A A]
      (h_emb := Fin.forall_fin_two.mpr ⟨⟨hemb⟩, ⟨hemb⟩⟩)
      (h_proper := inferInstanceAs (IsProper (A ⊗ A).hom))
      (fun h_eq ↦ CartesianMonoidalCategory.hom_ext _ _ (h_eq 0) (h_eq 1))
      (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) (fun w ↦ Over.w (toUnit (Over.mk ValuativeArc.genericPt) ≫ expSq w))
    · have h0 : (fun w ↦ atGeneric expSq w ≫ (fst A A).left) = fun w ↦ atGeneric U.expMap (e₀ w) :=
        funext h_fst_at
      simpa only [Matrix.cons_val_zero, h0] using
        (U.holomorphicAt (e₀ z)).comp (e₀.analyticAt z)
    · have h1 : (fun w ↦ atGeneric expSq w ≫ (snd A A).left) = fun w ↦ atGeneric U.expMap (e₁ w) :=
        funext h_snd_at
      simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, h1] using
        (U.holomorphicAt (e₁ z)).comp (e₁.analyticAt z)
  exact
    { expMap := expSq
      lattice := L_sq
      surjective := fun f ↦ by
        obtain ⟨z₀, hz₀⟩ := U.surjective (f ≫ fst A A)
        obtain ⟨z₁, hz₁⟩ := U.surjective (f ≫ snd A A)
        refine ⟨pairToFin2 X (z₀, z₁), CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
        · simpa [expSq, pairToFin2, lift_fst] using hz₀
        · simpa [expSq, pairToFin2, lift_snd] using hz₁
      eq_zero_iff := fun z ↦ by
        rw [hmem_L]
        constructor
        · rintro ⟨h0, h1⟩
          apply CartesianMonoidalCategory.hom_ext
          · simp [expSq, lift_fst, (U.eq_zero_iff _).1 h0]
          · simp [expSq, lift_snd, (U.eq_zero_iff _).1 h1]
        · intro hz
          exact ⟨(U.eq_zero_iff _).2 (by simpa [expSq, lift_fst] using congrArg (· ≫ fst A A) hz),
            (U.eq_zero_iff _).2 (by simpa [expSq, lift_snd] using congrArg (· ≫ snd A A) hz)⟩
      immersive := fun z ↦ ⟨h_hol z, fun v hv ↦ by
        have h0 : IsFirstOrderConst (atGeneric U.expMap) (e₀ z) (e₀ v) := by
          have hc := hv.comp_hom (fst A A).left
          intro U_op s hU
          have hc' := hc U_op s (by dsimp only; rw [h_fst_at z]; exact hU)
          refine ⟨by rw [Category.assoc, h_fst_at z] at hc'; exact hc'.1, ?_⟩
          have h_fderiv : fderiv ℂ (fun w ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric expSq w ≫ (fst A A).left)) z v =
              fderiv ℂ (fun w ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap w)) (e₀ z) (e₀ v) := by
            have hcomp : (fun w ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric expSq w ≫ (fst A A).left)) =
                (fun u ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap u)) ∘ e₀ :=
              funext fun w ↦ congrArg (PointFn.ofSection s ⟨ℂ⟩) (h_fst_at w)
            rw [hcomp]
            have hdiff : DifferentiableAt ℂ (fun u ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap u)) (e₀ z) :=
              ((U.holomorphicAt (e₀ z) (PointFn.isRegularOn_ofSection s) hU).2).differentiableAt
            rw [fderiv_comp z hdiff (e₀.differentiableAt), ContinuousLinearMap.comp_apply, e₀.fderiv]
          have h2 := hc'.2
          dsimp only at h2
          rw [Category.assoc, h_fst_at z] at h2
          have h_fderiv' : (LinearMap.applyₗ v)
              (fderiv ℂ (fun w ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric expSq w ≫ (fst A A).left)) z).toLinearMap =
              (LinearMap.applyₗ (e₀ v))
                (fderiv ℂ (fun w ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap w)) (e₀ z)).toLinearMap :=
            h_fderiv
          rwa [h_fderiv'] at h2
        have h1 : IsFirstOrderConst (atGeneric U.expMap) (e₁ z) (e₁ v) := by
          have hc := hv.comp_hom (snd A A).left
          intro U_op s hU
          have hc' := hc U_op s (by dsimp only; rw [h_snd_at z]; exact hU)
          refine ⟨by rw [Category.assoc, h_snd_at z] at hc'; exact hc'.1, ?_⟩
          have h_fderiv : fderiv ℂ (fun w ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric expSq w ≫ (snd A A).left)) z v =
              fderiv ℂ (fun w ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap w)) (e₁ z) (e₁ v) := by
            have hcomp : (fun w ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric expSq w ≫ (snd A A).left)) =
                (fun u ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap u)) ∘ e₁ :=
              funext fun w ↦ congrArg (PointFn.ofSection s ⟨ℂ⟩) (h_snd_at w)
            rw [hcomp]
            have hdiff : DifferentiableAt ℂ (fun u ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap u)) (e₁ z) :=
              ((U.holomorphicAt (e₁ z) (PointFn.isRegularOn_ofSection s) hU).2).differentiableAt
            rw [fderiv_comp z hdiff (e₁.differentiableAt), ContinuousLinearMap.comp_apply, e₁.fderiv]
          have h2 := hc'.2
          dsimp only at h2
          rw [Category.assoc, h_snd_at z] at h2
          have h_fderiv' : (LinearMap.applyₗ v)
              (fderiv ℂ (fun w ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric expSq w ≫ (snd A A).left)) z).toLinearMap =
              (LinearMap.applyₗ (e₁ v))
                (fderiv ℂ (fun w ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap w)) (e₁ z)).toLinearMap :=
            h_fderiv
          rwa [h_fderiv'] at h2
        have hv0 : e₀ v = 0 := (U.immersive (e₀ z)).2 _ h0
        have hv1 : e₁ v = 0 := (U.immersive (e₁ z)).2 _ h1
        ext ⟨i, x⟩
        fin_cases i
        · exact congrFun hv0 x
        · exact congrFun hv1 x⟩
      universal := fun {W} _ γ hγ ↦ by
        let γ₀ : W →+ (𝟙_ (Over (Spec ⟨O⟩)) ⟶ A) :=
          { toFun := fun w ↦ γ w ≫ fst A A
            map_zero' := by simp
            map_add' := fun w₁ w₂ ↦ by simp [add_comp] }
        let γ₁ : W →+ (𝟙_ (Over (Spec ⟨O⟩)) ⟶ A) :=
          { toFun := fun w ↦ γ w ≫ snd A A
            map_zero' := by simp
            map_add' := fun w₁ w₂ ↦ by simp [add_comp] }
        have hγ₀ : HolomorphicAt (atGeneric γ₀) 0 := by
          intro U_op f hf hU
          have h_eq : ∀ w, atGeneric γ₀ w = atGeneric γ w ≫ (fst A A).left := fun w ↦ by
            change (toUnit (Over.mk ValuativeArc.genericPt) ≫ (γ w ≫ fst A A)).left = _
            rw [← Category.assoc]
            rfl
          have hf_pull : PointFn.IsRegularOn (fun B t ↦ f B (t ≫ (fst A A).left))
              ((fst A A).left ⁻¹ᵁ U_op) := fun {_ _} φ t ht ↦ by
            change f _ ((Spec.map φ ≫ t) ≫ (fst A A).left) = _
            rw [Category.assoc]
            exact hf φ (t ≫ (fst A A).left) (landsIn_preimage.1 ht)
          have h := hγ hf_pull (landsIn_preimage.2 (by rwa [← h_eq 0]))
          exact ⟨h.1.mono fun w hw ↦ by rw [h_eq w]; exact landsIn_preimage.1 hw,
            by simpa only [h_eq] using h.2⟩
        have hγ₁ : HolomorphicAt (atGeneric γ₁) 0 := by
          intro U_op f hf hU
          have h_eq : ∀ w, atGeneric γ₁ w = atGeneric γ w ≫ (snd A A).left := fun w ↦ by
            change (toUnit (Over.mk ValuativeArc.genericPt) ≫ (γ w ≫ snd A A)).left = _
            rw [← Category.assoc]
            rfl
          have hf_pull : PointFn.IsRegularOn (fun B t ↦ f B (t ≫ (snd A A).left))
              ((snd A A).left ⁻¹ᵁ U_op) := fun {_ _} φ t ht ↦ by
            change f _ ((Spec.map φ ≫ t) ≫ (snd A A).left) = _
            rw [Category.assoc]
            exact hf φ (t ≫ (snd A A).left) (landsIn_preimage.1 ht)
          have h := hγ hf_pull (landsIn_preimage.2 (by rwa [← h_eq 0]))
          exact ⟨h.1.mono fun w hw ↦ by rw [h_eq w]; exact landsIn_preimage.1 hw,
            by simpa only [h_eq] using h.2⟩
        obtain ⟨F₀, hF₀⟩ := U.universal γ₀ hγ₀
        obtain ⟨F₁, hF₁⟩ := U.universal γ₁ hγ₁
        refine ⟨(pairToFin2 X).toContinuousLinearMap.comp (F₀.prod F₁), fun w ↦ ?_⟩
        apply CartesianMonoidalCategory.hom_ext
        · simpa [expSq, pairToFin2, lift_fst, γ₀] using hF₀ w
        · simpa [expSq, pairToFin2, lift_snd, γ₁] using hF₁ w }

@[simp]
lemma Uniformisation.square_expMap_fst (U : Uniformisation A (X → ℂ))
    (hemb : N.IsProjEmbedding A.hom) (z : Fin 2 × X → ℂ) :
    (U.square hemb).expMap z ≫ fst A A = U.expMap (fun x ↦ z (0, x)) :=
  lift_fst _ _

@[simp]
lemma Uniformisation.square_expMap_snd (U : Uniformisation A (X → ℂ))
    (hemb : N.IsProjEmbedding A.hom) (z : Fin 2 × X → ℂ) :
    (U.square hemb).expMap z ≫ snd A A = U.expMap (fun x ↦ z (1, x)) :=
  lift_snd _ _

end SquareUniformisation

end New
