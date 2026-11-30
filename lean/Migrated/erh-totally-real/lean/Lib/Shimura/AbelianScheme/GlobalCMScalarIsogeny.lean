import Lib.Shimura.AbelianScheme.CMScalarIsogeny

/-! # Isogenies of the full CM order over a global base -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField

namespace New.Variety

/-- Transpose a point of a base-changed group before or after applying a base-changed morphism. -/
theorem pointEquiv_pullback_map {S T : Scheme} {O : Type} [Ring O] (b : T ⟶ S)
    {A B : Over S} [AddObj A] [AddObj B] [ModuleObj O A] [ModuleObj O B] (f : A ⟶ B)
    {Z : Over T} (x : Z ⟶ (Over.pullback b).obj A) :
    (isGroupBaseChange_counit (O := O) (A := B) b).pointEquiv (x ≫ (Over.pullback b).map f) =
      (isGroupBaseChange_counit (O := O) (A := A) b).pointEquiv x ≫ f := by
  change (Over.map b).map (x ≫ (Over.pullback b).map f) ≫ (Over.mapPullbackAdj b).counit.app B = _
  have nat : (Over.map b).map ((Over.pullback b).map f) ≫ (Over.mapPullbackAdj b).counit.app B =
      (Over.mapPullbackAdj b).counit.app A ≫ f := (Over.mapPullbackAdj b).counit.naturality f
  rw [Functor.map_comp, Category.assoc, nat]
  exact (Category.assoc _ _ _).symm

/-- A quasi-finite surjective homomorphism of abelian schemes is an isogeny on any base.
Flatness may be checked after pulling the base back to each of its local rings. -/
theorem isIsogeny_of_globalQuasiFinite {S : Scheme} {A B : Over S} [IsAbelianScheme A] [IsAbelianScheme B]
    (f : A ⟶ B) [IsAdditive f] (hf : LocallyQuasiFinite f.left) (hs : Surjective f.left) : IsIsogeny f := by
  have : IsFinite f.left := .of_isProper_of_locallyQuasiFinite f.left
  have : Flat f.left := by
    apply Flat.of_stalkMap
    intro x
    let b := S.fromSpecStalk (A.hom x)
    let q := pullback.fst A.hom b
    let g := (Over.pullback b).map f
    have : LocallyQuasiFinite g.left := MorphismProperty.overPullbackMap b f hf
    have : Surjective g.left := MorphismProperty.overPullbackMap b f hs
    have hA := isGroupBaseChange_counit (O := ℤ) (A := A) b
    have hB := isGroupBaseChange_counit (O := ℤ) (A := B) b
    have point {T : Over _} (y : T ⟶ (Over.pullback b).obj A) :
        hB.pointEquiv (y ≫ g) = hA.pointEquiv y ≫ f := pointEquiv_pullback_map (O := ℤ) b f y
    have hg : IsAdditive g := by
      apply isAdditive_of_universal
      apply hB.pointEquiv.injective
      rw [hB.pointEquiv.map_add, point, point, point, hA.pointEquiv.map_add, add_comp]
    have : IsIsogeny g := @isIsogeny_of_locallyQuasiFinite (S.presheaf.stalk (A.hom x)) _
      (S.toLocallyRingedSpace.isLocalRing _) _ _ _ _ g hg ‹LocallyQuasiFinite g.left› ‹Surjective g.left›
    have : Flat (pullback.fst B.hom b) := inferInstanceAs (Flat (pullback.fst B.hom (S.fromSpecStalk _)))
    have hq : q ≫ f.left = g.left ≫ pullback.fst B.hom b := by simp [g, q, Over.pullback_map_left]
    have both : Flat (q ≫ f.left) := by rw [hq]; infer_instance
    have image : x ∈ Set.range q := by
      rw [show Set.range q = A.hom ⁻¹' Set.range b from Scheme.Pullback.range_fst _ _]
      exact ⟨_, Scheme.fromSpecStalk_closedPoint⟩
    obtain ⟨z, hz⟩ := image
    have flat := Flat.stalkMap (q ≫ f.left) z
    rw [Scheme.Hom.stalkMap_comp] at flat
    have bij : Function.Bijective (q.stalkMap z) :=
      ⟨stalkMap_injective_of_flat q z, Scheme.Hom.stalkMap_surjective q z⟩
    exact hz ▸ (RingHom.Flat.comp_iff_of_bijective_left bij).1 flat
  exact .mk

/-- The scalar isogenies over the local rings of the base glue to finite flat
isogenies of the given abelian scheme over the entire base. -/
theorem isIsogeny_globalOrderScalar {E : Type} [Field E] [NumberField E]
    {S : Scheme} (A : Over S) [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    (a : 𝓞 E) (ha : a ≠ 0) : IsIsogeny (a • 𝟙 A) := by
  let f := a • 𝟙 A
  let N := (Ideal.span {a}).absNorm
  have n0 : N ≠ 0 := by simpa [N]
  obtain ⟨c, hc⟩ : ∃ c : 𝓞 E, c * a = N := Ideal.mem_span_singleton'.mp (Ideal.span {a}).absNorm_mem
  have comp {b d : 𝓞 E} (h : d * b = N) :
      (N • 𝟙 A).left = (b • 𝟙 A).left ≫ (d • 𝟙 A).left := by
    simp [← Over.comp_left, smul_smul, h, Nat.cast_smul_eq_nsmul]
  have := isFinite_nsmul_id A n0
  have quasi : LocallyQuasiFinite (N • 𝟙 A).left := inferInstance
  have surj := IsAbelianScheme.nsmul_surjective (A := A) N n0
  rw [comp hc] at quasi
  rw [comp ((mul_comm a c).trans hc)] at surj
  have : LocallyQuasiFinite f.left := .of_comp _ (c • 𝟙 A).left
  have : Surjective f.left := .of_comp (c • 𝟙 A).left _
  exact isIsogeny_of_globalQuasiFinite f ‹_› ‹_›


/-- A linear map annihilating the scheme-theoretic kernel of an isogeny descends
uniquely to its target over the original base. -/
theorem existsUnique_linear_factor_of_isogeny {S : Scheme} {O : Type} [Ring O] {A B C : Over S}
    [AddObj A] [AddObj B] [AddObj C] [ModuleObj O A] [ModuleObj O B] [ModuleObj O C]
    (q : A ⟶ B) [IsIsogeny q] [IsLinear (R := O) q] (f : A ⟶ C) [IsLinear (R := O) f]
    (kill : ∀ {T : Over S} (x : T ⟶ A), x ≫ q = 0 → x ≫ f = 0) :
    ∃! t : B ⟶ C, IsLinear (R := O) t ∧ q ≫ t = f := by
  have sub {T : Over S} {x y : T ⟶ A} {v w : T ⟶ B} (hx : x ≫ q = v) (hy : y ≫ q = w) :
      (x-y) ≫ q = v-w := by rw [AddGrpObj.sub_comp, hx, hy]
  have cover : Presieve.singleton q.left ∈ Scheme.fpqcPrecoverage B.left := by simp
  obtain ⟨t, add, eqn⟩ := exists_hom_of_rel f (fun x y ↦ x ≫ q = y)
    (fun h eq ↦ by rw [Category.assoc, eq]) sub kill (.singleton q.left) cover
    fun T a h ↦ by cases h; exact ⟨Over.homMk (𝟙 _), rfl⟩
  have qt : q ≫ t = f := (eqn A (𝟙 A) q (Category.id_comp q)).trans (Category.id_comp f)
  have : Epi q.left := Flat.epi_of_flat_of_surjective _
  have : Epi q := Over.epi_of_epi_left _
  refine ⟨t, ⟨⟨fun a ↦ (cancel_epi q).mp ?_⟩, qt⟩, fun u hu ↦ (cancel_epi q).mp (hu.2.trans qt.symm)⟩
  rw [← Category.assoc, ModuleObj.comp_smul, Category.comp_id, ← IsLinear.smul_id_comp (f := q) a,
    Category.assoc, qt, IsLinear.smul_comp, Category.id_comp, ModuleObj.comp_smul, qt]

end New.Variety
