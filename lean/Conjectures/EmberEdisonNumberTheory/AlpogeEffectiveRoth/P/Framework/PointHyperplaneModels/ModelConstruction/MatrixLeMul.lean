module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.SigTail
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.Approx
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.ExistsLift
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SupUnivEqISup

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {a₂ : Action (eventuallyFixingGL p) N}
open PointHyperplaneModel
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem existsNullCondition_5 (O : FamIsClosedIInterData K (eventuallyFixingGL p)) {ι : Type} (𝒢 : ι → PointHyperplaneModel O.a)
    (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) :
    ∃ (O₁ valuationSubringRatFunc_4 : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O₁.a) (j : SubAppZModLeComapData valuationSubringRatFunc_4.a O₁.a) (germInProof_17 : ι → PointHyperplaneModel valuationSubringRatFunc_4.a),
      SublatticeMemMemIsComplData valuationSubringRatFunc_4.a ∧ ∀ i, d.NullCondition (𝒢 i) ((germInProof_17 i).topNullCondition j) := by
  obtain ⟨O₁, d, comapBound, min⟩ := existsChainIsChain O (fun i => (𝒢 i).f 0) (fun i => (𝒢 i).h 0) fun i => (𝒢 i).antipodal
  let comapBound_17 : ι → PointHyperplaneModel O₁.a := fun i => (𝒢 i).map d (comapBound i)
  have h₁ : ∀ i k, Compatible (comapBound_17 i) (comapBound_17 k) := fun i k =>
    ((nullCondition_6 d (comapBound i)).topBoxCondition (nullCondition_6 d (comapBound k)) (h i k)).1
  obtain ⟨valuationSubringRatFunc_4, j, germInProof_17, eqv, cl, gen⟩ := eqvEqUniv O₁ comapBound_17
  refine ⟨O₁, valuationSubringRatFunc_4, d, j, germInProof_17, fun u hu => ?_, eqv⟩
  have fix : ∀ g, O₁.a.smul g (j.linearMapIff u) = j.linearMapIff u := fun g => by rw [← j.zModEq, hu]
  obtain ⟨O₂, c, V', grImpl, -⟩ := existsZModFix O₁ (j.linearMapIff u) fix
  have statement_eq_proof_type := min O₂ c fun i => (topDistIdentity grImpl (comapBound i) fun t =>
    fixFix (fun k => h₁ k i) (cl (u.step t)) fun g => congrArg (L2Filtration.step · t) (fix g)).1
  let 𝒰 : Set (valuationSubringRatFunc_4.M.Sub Unit) := {S | j.hom.app Unit S ∈ Set.range (d.app Unit)}
  have top : ⊤ ∈ 𝒰 := ⟨⊤, (d.app_top Unit).trans j.hom.appEqTop.symm⟩
  have vEqAdd : ∀ κ [Fintype κ], valuationSubringRatFunc_4.M.genClosure 𝒰 κ = Set.univ := fun κ _ => by
    refine Set.eq_univ_of_univ_subset ((gen κ).ge.trans (FiniteMassSubmoduleSystem.impMonoSubset ?_))
    rintro S ⟨i, t, ⟨v, -, e⟩ | ⟨φ, -, e⟩⟩
    exacts [⟨_, e.symm⟩, ⟨_, e.symm⟩]
  obtain ⟨φ, hφ⟩ := subIdentity_55 (j.valueNonnegPolynomialLe.trans c).toLaxHom top vEqAdd fun m n t A hA => by
    choose B hB using hA
    have e := congrFun statement_eq_proof_type ⟨m, n, t, B⟩
    simp only [supUnivEqISup, ZModSubAppLeComapData.trans, OrderHom.comp_coe, Function.comp_apply, hB] at e
    rw [← j.logLeNatAbs, FiniteMassSubmoduleSystem.appIdentity_14]
    simp only [SubmoduleSystem.Hom.appIdentity_6]
    exact e
  have logLeNatAbs : ∀ κ [Fintype κ] (A : valuationSubringRatFunc_4.M.Sub κ), FiniteMassSubmoduleSystem.rank (M := O₂.M) (φ.app κ A) = FiniteMassSubmoduleSystem.rank A :=
    fun κ _ A => by rw [hφ, FiniteMassSubmoduleSystem.LaxHom.rank_app]
  have linearMapIff : ∀ x, FiniteMassSubmoduleSystem.mapFiltration φ (logLeNatAbs Unit) x = c.linearMapIff (j.linearMapIff x) := fun x => L2Filtration.ext (funext fun t => hφ Unit _)
  exact ⟨O₂.M, φ, logLeNatAbs, V', linearMapIff u ▸ grImpl.topInProof, fun x => linearMapIff u ▸ linearMapIff x ▸ grImpl.comapBound _⟩
set_option linter.unusedVariables false in
theorem ZModTailDistSigData.matrixLeMul_5 (hM : M.mass = 1) (hc : SublatticeMemMemIsComplData a) {X : PointHyperplaneModel a} {ε ε' : ℝ} (Φ : ZModTailDistSigData X ε) (hΦ : Φ.DerivationIntermediateFieldCondition ε)
    (Ψ : ZModTailDistSigData X.evalIdentity_3 ε') : conePairing Φ.fromBlocksIdentity (a.smul (subgroupZMod_5 p 0 1) Ψ.fromBlocksIdentity) ≤ ε * radius Ψ.fromBlocksIdentity := by
  have hw := Ψ.rangeEqEq
  refine (matrixBound_99 hw Φ.isAlgClosedUnusedSectionVarsEq).trans ((Φ.matrixLeMul_6 hc hΦ (filterUpwardsGt hw)).trans ?_)
  exact mul_le_mul_of_nonneg_left ((subgroupZModGt hw).leOfSqLeSqSqNonnegLe.trans_eq (coneIdentity_4 _ _ _))
    ((abs_nonneg _).trans Φ.norm)

end ArithmeticProofFramework.ResidueGeometry
