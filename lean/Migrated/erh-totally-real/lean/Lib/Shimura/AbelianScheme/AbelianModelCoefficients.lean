import Lib.General.Geometry.ProperModelCoefficients
import Lib.Shimura.AbelianScheme.SmoothGroupModel

/-! # A finite-type integral model of an abelian scheme

Once the smooth proper group law has descended, the images of all the
multiplication maps are closed. Each contains the dense image of the given
base change. Thus the native abelian-scheme condition costs no additional
coefficients, even in positive residue characteristic. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits
namespace New.ModelDescent

/-- Surjectivity of every nonzero multiplication descends from a dominant
cartesian additive comparison on a smooth proper group. -/
@[instance_reducible] def abelian_of_proper_additive_model {S T : Scheme.{0}} {b : T ⟶ S}
    [QuasiCompact b] [IsSchemeTheoreticallyDominant b]
    {G : Over T} [IsAbelianScheme G] {A : Over S} [AddObj A] [Smooth A.hom] [IsProper A.hom]
    {π : (Over.map b).obj G ⟶ A} (hp : AdditiveModelChange b π) : IsAbelianScheme A where
  toAddObj := inferInstance
  nsmul_surjective n hn := by
    have : QuasiCompact π.left := MorphismProperty.of_isPullback (P := @QuasiCompact) hp.isPullback.flip inferInstance
    have : IsSchemeTheoreticallyDominant π.left := .of_isPullback hp.isPullback.flip
    have idπ : hp.pointEquiv (𝟙 G) = π := by change (Over.map b).map (𝟙 G) ≫ π = π; simp
    have eqn : (n • 𝟙 G).left ≫ π.left = π.left ≫ (n • 𝟙 A).left := by
      have h : hp.pointEquiv (n • 𝟙 G) = π ≫ (n • 𝟙 A) := calc
        hp.pointEquiv (n • 𝟙 G) = n • hp.pointEquiv (𝟙 G) := map_nsmul _ _ _
        _ = n • π := by rw [idπ]
        _ = π ≫ (n • 𝟙 A) := by rw [comp_nsmul, Category.comp_id]
      exact congrArg CommaMorphism.left h
    have : IsDominant ((n • 𝟙 A).left) := by
      have : Surjective (n • 𝟙 G).left := IsAbelianScheme.nsmul_surjective n hn
      have : IsDominant (π.left ≫ (n • 𝟙 A).left) := by rw [← eqn]; infer_instance
      exact IsDominant.of_comp π.left _
    exact surjective_of_isDominant_of_isClosed_range _ (n • 𝟙 A).left.isClosedMap.isClosed_range

/-- Over any ring, the underlying abelian scheme descends to a finitely generated
subring. The comparison is cartesian and additive. -/
theorem exists_abelian_model_coefficients {V : Type} [CommRing V] (G : Over (Spec (.of V)))
    [IsAbelianScheme G] (F : Finset V) :
    ∃ (D : Subring V) (_ : Algebra.FiniteType ℤ D) (A : Over (Spec (.of D))) (_ : IsAbelianScheme A)
      (π : (Over.map (specMap D.subtype)).obj G ⟶ A),
      (F : Set V) ⊆ D ∧ AdditiveModelChange _ π := by
  obtain ⟨D, hD, A, act, π, hF, sm, sep, qc, hp⟩ := exists_smooth_additive_model G F
  have proper : IsProper (pullback.snd A.hom (specMap D.subtype)) := by
    rw [← hp.isPullback.isoPullback_inv_snd]; infer_instance
  obtain ⟨R, hR, pr⟩ := isProper_descends D V A.left A.hom sep inferInstance qc proper
  have : Algebra.FiniteType ℤ R := SmoothModel.finiteType_of_fg hD hR
  have : IsSchemeTheoreticallyDominant (specMap R.val.toRingHom) :=
    isSchemeTheoreticallyDominant_specMap _ Subtype.val_injective
  obtain ⟨u, hu, _⟩ := factor_linear_base_change (specMap R.val.toRingHom)
    (specMap (algebraMap D R)) (spMap_comp_eq rfl) hp
  have h := AdditiveModelChange.of_linear hu
  let A' := (Over.pullback (specMap (algebraMap D R))).obj A
  have : Smooth A'.hom := inferInstanceAs (Smooth (pullback.snd A.hom _))
  have : IsProper A'.hom := pr
  let ab := abelian_of_proper_additive_model h
  exact ⟨R.toSubring, inferInstance, A', ab, u,
    fun x hx ↦ R.algebraMap_mem (⟨x, hF hx⟩ : D), h⟩

/-- A finite free order acting on an abelian scheme descends on the same
cartesian fibre as the abelian group. -/
theorem exists_order_abelian_model_coefficients {V O ι : Type} [CommRing V]
    [CommRing O] [Fintype ι] (basis : Module.Basis ι ℤ O)
    (X : Over (Spec (.of V))) [IsAbelianScheme X] [ModuleObj O X] :
    ∃ (D : Subring V) (_ : Algebra.FiniteType ℤ D) (A : Over (Spec (.of D)))
      (_ : IsAbelianScheme A) (_ : ModuleObj O A)
      (π : (Over.map (specMap D.subtype)).obj X ⟶ A), IsGroupBaseChange (R := O) _ π := by
  obtain ⟨D, _, A, _, p, _, hp⟩ := exists_abelian_model_coefficients X ∅
  obtain ⟨R, fg, act, u, hu, _⟩ := exists_order_action_coefficients basis A hp
  have : Algebra.FiniteType ℤ R := SmoothModel.finiteType_of_fg inferInstance fg
  exact ⟨R.toSubring, inferInstance, _, inferInstance, act, u, hu⟩

end New.ModelDescent
