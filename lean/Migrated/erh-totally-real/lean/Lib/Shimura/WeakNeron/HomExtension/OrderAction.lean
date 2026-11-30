import Lib.Shimura.WeakNeron.HomExtension.Translation
import Lib.Shimura.WeakNeron.ProperModelPrereqs

/-! # Extending a full order action to the same abelian scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
namespace New.WeakNeron

variable {R K : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [Field K] [Algebra R K]
    {X Y : Over (Spec (.of K))} [AddObj X] [AddObj Y]

/-- An additive homomorphism on marked generic fibres extends uniquely to a
homomorphism of the given abelian schemes over the Henselian DVR. -/
theorem existsUnique_abelian_hom (hR : SH R K)
    {A B : Over (Spec (.of R))} [IsAbelianScheme A] [IsAbelianScheme B]
    {p : (Over.map (specMap (algebraMap R K))).obj X ⟶ A}
    {q : (Over.map (specMap (algebraMap R K))).obj Y ⟶ B}
    (hp : ModelDescent.AdditiveModelChange _ p) (hq : ModelDescent.AdditiveModelChange _ q)
    (f : X ⟶ Y) [IsAdditive f] :
    ∃! g : A ⟶ B, IsAdditive g ∧ p ≫ g = (Over.map (specMap (algebraMap R K))).map f ≫ q := by
  let M := GlueCompat.ofSquare A inferInstance inferInstance inferInstance hp.isPullback
  let N := GlueCompat.ofSquare B inferInstance inferInstance inferInstance hq.isPullback
  have hM : M.j = p.left := hp.isPullback.isoPullback_hom_fst
  have hN : N.j = q.left := hq.isPullback.isoPullback_hom_fst
  let : AddObj M.Y := IsAbelianScheme.toAddObj (A := A)
  let : AddObj N.Y := IsAbelianScheme.toAddObj (A := B)
  have : GeometricallyIntegral M.Y.hom := inferInstanceAs (GeometricallyIntegral A.hom)
  have : IsProper N.Y.hom := inferInstanceAs (IsProper B.hom)
  obtain ⟨g, hg, hu⟩ := HomExtension.existsUnique_hom hR M N p q hp hq hM.symm hN.symm f
  have hg' : p ≫ g = (Over.map (specMap (algebraMap R K))).map f ≫ q :=
    Over.OverMorphism.ext (by
      change p.left ≫ g.left = f.left ≫ q.left
      rwa [← hM, ← hN])
  have := hR.2.2.2
  have : IsSchemeTheoreticallyDominant (specMap (algebraMap R K)) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ (IsFractionRing.injective R K)
  have : IsLinear (R := ℤ) f := ⟨fun n => by simp [AddGrpObj.zsmul_comp]⟩
  have hgLin : IsLinear (R := ℤ) g := ModelDescent.isLinear_of_fibre_map hp hq f g hg'
  refine ⟨g, ⟨hgLin.toIsAddMonHom, hg'⟩, fun t ht => hu t ?_⟩
  rw [hM, hN]
  exact congrArg CommaMorphism.left ht.2

/-- The complete ring action extends over the Henselian DVR on the prescribed
abelian scheme, with the original generic-fibre map still linear. -/
theorem exists_order_action_of_proper (hR : SH R K) {O : Type} [Ring O] [ModuleObj O X]
    {A : Over (Spec (.of R))} [IsAbelianScheme A]
    {p : (Over.map (specMap (algebraMap R K))).obj X ⟶ A}
    (hp : ModelDescent.AdditiveModelChange _ p) :
    ∃ _ : ModuleObj O A, IsGroupBaseChange (R := O) (specMap (algebraMap R K)) p := by
  classical
  have := hR.2.2.2
  have : IsSchemeTheoreticallyDominant (specMap (algebraMap R K)) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ (IsFractionRing.injective R K)
  choose g hg using fun c : O => (existsUnique_abelian_hom hR hp hp (c • 𝟙 X)).exists
  exact Prereqs.action_of_extensions hp g fun c => (hg c).2

end New.WeakNeron
