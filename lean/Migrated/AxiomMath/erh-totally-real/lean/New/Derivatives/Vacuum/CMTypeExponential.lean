import Lib.Shimura.Uniformisation.LieChartDerivative
import New.Derivatives.Vacuum.CubicalFibreUniformisationLinear

/-! # The exponential in a specified simultaneous eigenbasis of the tangent action -/

noncomputable section
open AlgebraicGeometry CategoryTheory New Matrix
namespace ERH.CMReduction

/-- On a projective number-field abelian scheme, a simultaneous eigenbasis of
the tangent matrices at a complex embedding produces an exponential with
exactly the given ordered action. -/
theorem exists_uniformisation_of_tangent_matrices {K O ι : Type} [Field K] [Ring O] [Finite ι]
    {d : ℕ} (σ : K →+* ℂ) (A : Over (Spec (.of K))) [IsAbelianScheme A] [ModuleObj O A]
    {L : LineBundle A.left ι} (emb : L.IsProjEmbedding A.hom) (hd : SmoothOfRelativeDimension d A.hom)
    {W : A.left.Opens} {z : Fin d → Γ(A.left,W)} {m : O → Matrix (Fin d) (Fin d) ℂ}
    (hz : IsLieChart A (specMap σ) W z m) (chars : O → Fin d → ℂ)
    (Q : Matrix (Fin d) (Fin d) ℂ) (unit : IsUnit Q)
    (eqn : ∀ a, m a * Q = Q * diagonal (chars a)) :
    let B := (Over.pullback (specMap σ)).obj A
    ∃ u : Uniformisation B (Fin d → ℂ), ∀ a v,
      u.expMap (fun i ↦ chars a i * v i) = a • u.expMap v := by
  classical
  intro B
  have base := Variety.isGroupBaseChange_counit (O := O) (A := A) (specMap σ)
  obtain ⟨u⟩ := (emb.of_isPullback base.isPullback).nonempty_uniformisation
    ((smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback base.isPullback hd)
  have h_lift (a : O) : ∃ F : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ),
      ∀ v, u.expMap (F v) = a • u.expMap v := by
    simpa using u.universal ((IsAddMonHom.addMonoidHom (a • 𝟙 B) _).comp u.expMap)
      (by simpa only [atGeneric_eq] using! (u.immersive 0).1.comp_hom _)
  choose F hF using h_lift
  obtain ⟨T, _, hT⟩ := u.exists_lieChartDerivative hF hz base (by simp)
  let Qe := Q.toLinearEquiv' unit.invertible
  let e := (Qe.trans T.symm).toContinuousLinearEquiv
  have he (v) : T (e v) = Q *ᵥ v := T.apply_symm_apply _
  refine ⟨u.ofLinearEquiv e, fun a v ↦ ?_⟩
  change u.expMap (e (fun i ↦ chars a i * v i)) = a • u.expMap (e v)
  rw [← hF]
  apply congrArg u.expMap
  apply T.injective
  rw [he, hT, he, mulVec_mulVec, eqn, ← mulVec_mulVec]
  exact congrArg Q.mulVec (funext fun i ↦ (mulVec_diagonal _ _ i).symm)

end ERH.CMReduction
