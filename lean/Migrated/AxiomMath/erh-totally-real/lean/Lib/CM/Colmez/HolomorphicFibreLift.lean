import Lib.Shimura.Uniformisation.HolomorphicFamilies

/-!
# Holomorphic families of points of a complex fibre

Let `X` be a scheme over an affine scheme `S`, `c` a complex point of `S`, and `Y = X ×_S Spec ℂ`
the fibre, with projection `p : Y ⟶ X`. A family `φ` of complex points of `Y`, all sections of
`Y ⟶ Spec ℂ`, is holomorphic at `w₀` (more generally: has a germ of class `Q`) as soon as the family
`φ · ≫ p` of points of `X` is (`New.HasGermAt.of_complexFibre`).

Proof: for an affine open `U` of `X` containing the point, `p ⁻¹ᵁ U` is affine and its ring of
sections is the push-out `Γ(X, U) ⊗_{Γ(S)} ℂ`, so every section over `p ⁻¹ᵁ U` is a finite sum of
products of a pulled-back section and a constant (`exists_sum_mul_of_isPushout`); conclude by
`HasGermAt.of_affine`.

This is the step from "holomorphic as a family of points of the integral model over the complex
base" to "holomorphic as a family of points of the complex fibre", needed to transport the
universal property of a uniformisation of the fibre (`New.Uniformisation.universal`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat TensorProduct

namespace New

/-- **Elements of a push-out of commutative rings** are finite sums of products `inl b * inr c`. -/
lemma exists_sum_mul_of_isPushout {A B C P : CommRingCat.{0}} {f : A ⟶ B} {g : A ⟶ C}
    {inl : B ⟶ P} {inr : C ⟶ P} (h : IsPushout f g inl inr) (x : P) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → B) (c : ι → C), x = ∑ i, inl (b i) * inr (c i) := by
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  have h' : IsPushout f g
      (ofHom (S := B ⊗[A] C) Algebra.TensorProduct.includeLeftRingHom)
      (ofHom (S := B ⊗[A] C) Algebra.TensorProduct.includeRight.toRingHom) :=
    CommRingCat.isPushout_tensorProduct A B C
  let e := h'.isoIsPushout _ _ h
  have h_inl (b : B) : e.hom (b ⊗ₜ[A] (1 : C)) = inl b :=
    congrArg (fun φ : B ⟶ P ↦ φ b) (h'.inl_isoIsPushout_hom _ _ h)
  have h_inr (c : C) : e.hom ((1 : B) ⊗ₜ[A] c) = inr c :=
    congrArg (fun φ : C ⟶ P ↦ φ c) (h'.inr_isoIsPushout_hom _ _ h)
  have h_surj : ∀ y : B ⊗[A] C, ∃ (ι : Type) (_ : Fintype ι) (b : ι → B) (c : ι → C),
      e.hom y = ∑ i, inl (b i) * inr (c i) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul b c =>
      refine ⟨Unit, inferInstance, fun _ ↦ b, fun _ ↦ c, ?_⟩
      rw [Finset.univ_unique, Finset.sum_singleton, ← h_inl, ← h_inr, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add y y' hy hy' =>
      obtain ⟨ι, _, b, c, h1⟩ := hy
      obtain ⟨ι', _, b', c', h2⟩ := hy'
      refine ⟨ι ⊕ ι', inferInstance, Sum.elim b b', Sum.elim c c', ?_⟩
      rw [map_add, h1, h2, Fintype.sum_sum_type]
      rfl
  obtain ⟨ι, hι, b, c, hbc⟩ := h_surj (e.inv x)
  refine ⟨ι, hι, b, c, ?_⟩
  rw [← hbc]
  exact (congrArg (fun φ : P ⟶ P ↦ φ x) e.inv_hom_id).symm

open Topology Filter PointFn Scheme

variable {T : Type*} [TopologicalSpace T] {Q : (T → ℂ) → Prop} {w₀ : T} [hQ : GermClass Q w₀]

/-- A section over `U`, seen on the open subscheme `U`, and back. -/
lemma exists_ι_appLE_eq {X : Scheme.{0}} (U : X.Opens) (b : Γ(U, ⊤)) :
    ∃ b₀ : Γ(X, U), U.ι.appLE U ⊤ (by simp) b₀ = b := by
  refine ⟨X.presheaf.map (homOfLE (le_of_eq U.ι_image_top.symm)).op b, ?_⟩
  rw [Scheme.Opens.ι_appLE]
  have h_id : X.presheaf.map (homOfLE (le_of_eq U.ι_image_top.symm)).op ≫
      X.presheaf.map (homOfLE (x := U.ι ''ᵁ ⊤) (le_of_eq U.ι_image_top)).op = 𝟙 _ := by
    rw [← Functor.map_comp]
    exact (congrArg X.presheaf.map (Subsingleton.elim _ _)).trans (X.presheaf.map_id _)
  exact congrArg (fun φ : Γ(U, ⊤) ⟶ Γ(U, ⊤) ↦ φ b) h_id

/-- **Holomorphy in a complex fibre.** Let `Y = X ×_S Spec ℂ` with `S` affine, and `φ` a family
of sections of `Y ⟶ Spec ℂ`. If the family `φ · ≫ p` of complex points of `X` has a germ of class
`Q` at `w₀`, so has `φ`. -/
theorem HasGermAt.of_complexFibre {X Y S : Scheme.{0}} [IsAffine S] {p : Y ⟶ X}
    {q : Y ⟶ Spec (CommRingCat.of ℂ)} {s : X ⟶ S} {c : Spec (CommRingCat.of ℂ) ⟶ S}
    (h : IsPullback p q s c) {φ : T → (Spec (CommRingCat.of ℂ) ⟶ Y)}
    (hq : ∀ w, φ w ≫ q = 𝟙 _) (hφ : HasGermAt Q (φ · ≫ p) w₀) : HasGermAt Q φ w₀ := by
  -- an affine open of `X` containing the point
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := (φ w₀ ≫ p) (IsLocalRing.closedPoint ℂ)) (U := ⊤) trivial
  have hxU' : LandsIn (φ w₀ ≫ p) U := landsIn_iff_mem.2 hxU
  -- the fibre square over `U`
  have h_pb : IsPullback (p ∣_ U) ((p ⁻¹ᵁ U).ι ≫ q) (U.ι ≫ s) c :=
    (isPullback_morphismRestrict p U).paste_vert h
  have : IsAffine U := hU
  have hU' : IsAffineOpen (p ⁻¹ᵁ U) := IsAffine.of_isPullback h_pb
  have h_push := isPushout_appTop_of_isPullback h_pb
  have h_near : ∀ᶠ w in 𝓝 w₀, LandsIn (φ w ≫ p) U :=
    (hφ (isRegularOn_ofSection (s := (0 : Γ(X, U)))) hxU').left
  refine HasGermAt.of_affine hU' h_near fun s' ↦ ?_
  -- `s'` is a finite sum of products of pulled-back sections and constants
  obtain ⟨ι, _, b, cc, hs'⟩ := exists_sum_mul_of_isPushout h_push
    ((p ⁻¹ᵁ U).ι.appLE (p ⁻¹ᵁ U) ⊤ (by simp) s')
  choose b₀ hb₀ using fun i ↦ exists_ι_appLE_eq U (b i)
  let P : T → ι → ℂ := fun w i ↦ ofSection (b₀ i) (CommRingCat.of ℂ) (φ w ≫ p)
  have hP (i : ι) : Q (P · i) := (hφ (isRegularOn_ofSection (s := b₀ i)) hxU').right
  let k : ι → ℂ := fun i ↦ ofSection (cc i) (CommRingCat.of ℂ) (𝟙 (Spec (CommRingCat.of ℂ)))
  obtain ⟨-, h_comp⟩ := hQ.comp hP
  refine h_comp (g := fun v ↦ ∑ i, v i * k i) (ContDiffAt.analyticAt (by fun_prop)) ?_
  filter_upwards [h_near] with w hw
  -- the point `φ w` factors through the open subscheme `p ⁻¹ᵁ U`
  have h_range : Set.range (φ w) ⊆ Set.range (p ⁻¹ᵁ U).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact hw trivial
  let t' : Spec (CommRingCat.of ℂ) ⟶ (p ⁻¹ᵁ U).toScheme := IsOpenImmersion.lift (p ⁻¹ᵁ U).ι (φ w) h_range
  have ht' : t' ≫ (p ⁻¹ᵁ U).ι = φ w := IsOpenImmersion.lift_fac _ _ _
  have h_top : LandsIn t' ⊤ := landsIn_top
  have h1 : ofSection s' (CommRingCat.of ℂ) (φ w) =
      ofSection ((p ⁻¹ᵁ U).ι.appLE (p ⁻¹ᵁ U) ⊤ (by simp) s') (CommRingCat.of ℂ) t' := by
    rw [ofSection_appLE (p ⁻¹ᵁ U).ι (by simp) s' h_top, ht']
  have h_inl (i : ι) : ofSection ((p ∣_ U).appTop (b i)) (CommRingCat.of ℂ) t' = P w i := by
    have h2 := ofSection_appLE (p ∣_ U) (U := ⊤) (W := ⊤) le_top (b i) h_top
    rw [← hb₀ i] at h2 ⊢
    rw [show (p ∣_ U).appTop = (p ∣_ U).appLE ⊤ ⊤ le_top from
      (Scheme.Hom.appLE_eq_app _).symm] 
    rw [h2, ofSection_appLE U.ι (by simp) (b₀ i) landsIn_top, Category.assoc,
      morphismRestrict_ι, ← Category.assoc, ht']
  have h_inr (i : ι) : ofSection (((p ⁻¹ᵁ U).ι ≫ q).appTop (cc i)) (CommRingCat.of ℂ) t' = k i := by
    have h2 := ofSection_appLE ((p ⁻¹ᵁ U).ι ≫ q) (U := ⊤) (W := ⊤) le_top (cc i) h_top
    rw [show ((p ⁻¹ᵁ U).ι ≫ q).appTop = ((p ⁻¹ᵁ U).ι ≫ q).appLE ⊤ ⊤ le_top from
      (Scheme.Hom.appLE_eq_app _).symm]
    rw [h2, ← Category.assoc, ht', hq]
  change ∑ i, P w i * k i = ofSection s' (CommRingCat.of ℂ) (φ w)
  rw [h1, hs', map_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, Pi.mul_apply, Pi.mul_apply, h_inl, h_inr]

end New
