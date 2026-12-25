import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitBoundsAssembly.Export
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

noncomputable section
namespace ExplicitBounds.EffectiveInequalities.RationalAbc
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory (elimInrDep_2 aevalIdentityEqRename wittVectorEqAevalIdentity renameMemSubmoduleDep)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

omit [Fact p.Prime] in
private theorem mvPolynomialRename_7 :
    mvPolynomialInProof_118 p K r m = rename (elimInrDep_2 (Sum.inl : Fin 2 → EncodingVar r)
      (naturalInProof_37 := depInProof 2 (m + 1)) (dep := fun _ : EncodingVar r => m + 1) fun _ => rfl) :=
  aevalIdentityEqRename (p := p) _

private theorem wittVectorEqAevalIdentity_5 (i : Fin 2) :
    WittVector.map (mvPolynomialInProof_118 p K r m).toRingHom (aevalIdentity p (depInProof 2 (m + 1)) K i) =
      aevalIdentity p (fun _ : EncodingVar r => m + 1) K (.inl i) := by
  rw [mvPolynomialRename_7]
  exact wittVectorEqAevalIdentity _ i

private theorem mvPolynomialEqGrpOver (f : MvPolynomial (Fin 2) K) :
    mvPolynomialInProof_118 p K r m (grpOver p _ K f) = grpOver p _ K (rename Sum.inl f) := by
  have key : (mvPolynomialInProof_118 p K r m).comp (grpOver p (depInProof 2 (m + 1)) K) =
      (grpOver p (fun _ : EncodingVar r => m + 1) K).comp (rename Sum.inl) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, grpOver, grpOver, aeval_X, aeval_X, map_pow,
      ← wittVectorEqAevalIdentity_5 p K r m i, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

omit [Fact p.Prime] in
private theorem mvPolynomialMemSubmoduleDep_5 (τ : EncodingVar r → ℝ) (γ : ℝ) (P : idealMvPowerSeries K (depInProof 2 (m + 1)))
    (hP : P ∈ submoduleDep p _ K (fun i => τ (.inl i)) γ) : mvPolynomialInProof_118 p K r m P ∈ submoduleDep p _ K τ γ := by
  rw [mvPolynomialRename_7]
  exact renameMemSubmoduleDep (ω := τ) _ hP

end

theorem arithmeticInProof_103 : PrimePlaceCarrierCondition_2 := fun p _ K _ r m =>
  ⟨mvPolynomialMemSubmoduleDep_5 p K r m, mvPolynomialEqGrpOver p K r m⟩

end ExplicitBounds.EffectiveInequalities.RationalAbc
