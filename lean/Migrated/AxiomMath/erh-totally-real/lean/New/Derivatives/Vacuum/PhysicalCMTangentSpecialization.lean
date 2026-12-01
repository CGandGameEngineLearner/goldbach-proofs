import Lib.CM.Colmez.BaseChangeChart
import Lib.Shimura.AbelianScheme.CMArithmeticEigenbasis
import Lib.Shimura.AbelianScheme.CMSpreadLieChart
import Lib.Shimura.AbelianScheme.ParallelogramModelCoefficients
import Lib.Shimura.Uniformisation.LieChartDerivative
import New.Derivatives.Vacuum.PhysicalCMVariety

/-! # A number-field specialization with the tangent type of the physical CM variety -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Matrix New New.Space
namespace ERH.CMReduction

variable {E : Type} [Field E] [CMType E]

/-- The action on the ordered CM coordinates of the given half-ideal, with one
coordinate for each infinite place. -/
def cmTypeMatrix (E : Type) [Field E] [CMType E] (a : 𝓞 E) :
    Matrix (Fin (Fintype.card (InfinitePlace E))) (Fin (Fintype.card (InfinitePlace E))) ℂ :=
  diagonal fun j ↦ Φ ((Fintype.equivFin (InfinitePlace E)).symm j) (a : E)

/-- Specialize the arithmetic spread of the physical variety to an abelian
scheme over a number field. The order acts on its Lie chart through the same
ordered CM type as on the original exponential. -/
theorem exists_projective_numberField_cm_type {ι : Type} [Finite ι]
    (X : Over (Spec (.of ℂ))) [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    (L : LineBundle X.left ι) (emb : L.IsProjEmbedding X.hom) (par : L.picClass.ParallelogramLaw)
    (hd : SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) X.hom)
    (u : Uniformisation X (InfinitePlace E × Unit → ℂ))
    (action : ∀ (a : 𝓞 E) z, u.expMap (fun j ↦ Φ j.1 (a : E) * z j) = a • u.expMap z) :
    let g := Fintype.card (InfinitePlace E)
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
      (B : Over (Spec (.of K))) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 E) B),
      (∃ N : LineBundle B.left ι, N.IsProjEmbedding B.hom ∧ N.picClass.ParallelogramLaw) ∧ SmoothOfRelativeDimension g B.hom ∧ ∃ (W : B.left.Opens) (z : Fin g → Γ(B.left,W))
        (m : 𝓞 E → Matrix (Fin g) (Fin g) K) (Q : Matrix (Fin g) (Fin g) K),
        IsLieChart B (𝟙 _) W z m ∧ IsUnit Q ∧ ∀ a,
          (m a).map K.val.toRingHom * Q.map K.val.toRingHom =
            Q.map K.val.toRingHom * cmTypeMatrix E a := by
  classical
  intro g
  obtain ⟨D, _, A, _, _, π, N, hπ, hN, _, hpar⟩ :=
    ModelDescent.exists_projective_parallelogram_order_spread (RingOfIntegers.basis E) X L emb par
  have : IsSchemeTheoreticallyDominant (specMap D.subtype) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ Subtype.val_injective
  have dim := ModelDescent.relativeDimension_of_complex_fibre A hπ.isPullback
    hd
  obtain ⟨r, e, W, z, m, he, hchart⟩ := ModelDescent.exists_arithmetic_lie_chart
    (O := 𝓞 E) D.subtype A dim
  have hc := hchart e
  rw [he] at hc
  let F (a : 𝓞 E) : (InfinitePlace E × Unit → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ (Φ j.1 (a : E)) • ContinuousLinearMap.proj j
  obtain ⟨T, _, equiv⟩ := u.exists_lieChartDerivative
    (F := F) action hc hπ (by simp)
  let ord := Fintype.equivFin (InfinitePlace E)
  let reindex : (InfinitePlace E × Unit) ≃ Fin g := (Equiv.prodPUnit _).trans ord
  let change := (LinearEquiv.funCongrLeft ℂ ℂ reindex).trans T
  let U := LinearMap.toMatrix' change.toLinearMap
  have unitU : IsUnit U := LinearMap.isUnit_toMatrix'_iff.mpr ((Module.End.isUnit_iff _).mpr change.bijective)
  have compare (a : 𝓞 E) : (m a).map e * U = U * cmTypeMatrix E a := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    simp only [← Matrix.mulVec_mulVec, U, LinearMap.toMatrix'_mulVec]
    change (m a).map e *ᵥ T (v ∘ reindex) = T ((cmTypeMatrix E a *ᵥ v) ∘ reindex)
    rw [← equiv]
    apply congrArg T
    funext j
    change Φ j.1 (a : E) * v (ord j.1) = (cmTypeMatrix E a *ᵥ v) (ord j.1)
    simp [cmTypeMatrix, Matrix.mulVec_diagonal, ord]
  have alg (a : 𝓞 E) (i j : Fin g) : IsAlgebraic ℚ (cmTypeMatrix E a i j) := by
    by_cases h : i = j
    · subst j
      simp only [cmTypeMatrix, diagonal_apply_eq]
      apply IsAlgebraic.algHom ((Φ (ord.symm i)).toRatAlgHom)
      exact Algebra.IsAlgebraic.isAlgebraic _
    · simpa only [cmTypeMatrix, diagonal_apply_ne _ h] using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℂ))
  have hfinite : Algebra.FiniteType ℤ (Localization.Away r) :=
    (inferInstance : Algebra.FiniteType ℤ D).trans (inferInstance : Algebra.FiniteType D (Localization.Away r))
  obtain ⟨K, _, σ, V, hV, eqn⟩ := @CMReduction.exists_numberField_matrix_specialization
    (Localization.Away r) (𝓞 E) (Fin g) (inferInstance : CommRing (Localization.Away r))
    (by convert hfinite using 1; exact Subsingleton.elim _ _) _ _ e m (cmTypeMatrix E) alg U unitU compare
  let b := specMap (σ.comp (algebraMap D (Localization.Away r)))
  let B := (Over.pullback b).obj A
  let p := (Over.mapPullbackAdj b).counit.app A
  have hp := Variety.isGroupBaseChange_counit (O := 𝓞 E) (A := A) b
  have hbase : IsLieChart A (𝟙 _ ≫ b) W z (fun a ↦ (m a).map σ) := by
    rw [Category.id_comp]
    exact hchart σ
  have hz := IsLieChart.baseChange (s' := 𝟙 _) hp hbase
  exact ⟨K, inferInstance, B, inferInstance, inferInstance,
    ⟨N.pull p.left, hN.of_isPullback hp.isPullback, ModelDescent.parallelogram_base_change hp hpar⟩,
    (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback (CategoryTheory.IsPullback.of_hasPullback A.hom b) dim,
    p.left ⁻¹ᵁ W, New.pullChart p z, fun a ↦ (m a).map σ, V, hz, hV, eqn⟩

end ERH.CMReduction
