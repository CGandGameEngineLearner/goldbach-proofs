module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.NumberFieldFinrankCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.DepSubalgebraEndDegreeDepData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.CardIdentity2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

namespace ClosedSubPurePureData
variable {M : FiniteMassSubmoduleSystem.{0} ℚ} {T : ClosedSubmoduleSystem} (b : ClosedSubPurePureData M T) {K : Type} [Field K] (r : T.DepSubalgebraEndDegreeDepData K)
  {ι κ : Type} [Fintype ι] [Fintype κ]

private def polynomialIdentity : M.Sub ι →o r.M.Sub ι := r.ρ.comp b.grpOver

private theorem zModIff (S : M.Sub ι) : b.grpOver S ∈ T.C ι := (b.pure S).1.1
private theorem aboveBound (S : M.Sub ι) : b.grpOver S ≤ T.o.pow ι := (b.pure S).1.2.1

private theorem polynomialIdentityIdentity_37 (S : M.Sub ι) : FiniteMassSubmoduleSystem.rank (b.polynomialIdentity r S) = FiniteMassSubmoduleSystem.rank S :=
  (r.hMem_5 _ (b.zModIff S) (b.aboveBound S)).trans (b.pure S).2

private theorem polynomialIdentityIdentity_3 (S : M.Sub ι) (S' : M.Sub κ) :
    b.polynomialIdentity r (S.directSum S' : M.Sub (ι ⊕ κ)) = (b.polynomialIdentity r S).directSum (b.polynomialIdentity r S') :=
  (congrArg r.ρ (b.directSumSubmodules S S')).trans (r.hBBound_3 _ (b.zModIff S) (b.aboveBound S) _ (b.zModIff S') (b.aboveBound S'))

private theorem polynomialIdentityBound (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (b.polynomialIdentity r S).map (intMatrixCast K t) ≤ b.polynomialIdentity r (S.map (intMatrixCast ℚ t)) ∧
    r.M.rel (b.polynomialIdentity r (S.map (intMatrixCast ℚ t))) ((b.polynomialIdentity r S).map (intMatrixCast K t)) ≤
      T.rel (b.grpOver (S.map (intMatrixCast ℚ t))) ((b.grpOver S).map t) := by
  have e : (b.polynomialIdentity r S).map (intMatrixCast K t) = r.ρ ((b.grpOver S).map t) := (r.matrixInProof_369 t _ (b.zModIff S) (b.aboveBound S)).symm
  rw [e]
  refine ⟨r.ρ.mono (b.map t S), ?_⟩
  exact (r.relIdentity_46 (b.zModIff _) (b.aboveBound _) (T.map_mem_C t _ (b.zModIff S)) ((b.map t S).trans (b.aboveBound _))).trans_le
    (T.relBound _ le_sup_left)

private theorem polynomialIdentityIdentity_39 {S S' : M.Sub ι} (h : b.grpOver (S ⊔ S') = b.grpOver S ⊔ b.grpOver S') :
    FiniteMassSubmoduleSystem.rank (b.polynomialIdentity r S ⊓ b.polynomialIdentity r S') = FiniteMassSubmoduleSystem.rank (S ⊓ S') := by
  have sup : b.polynomialIdentity r (S ⊔ S') = b.polynomialIdentity r S ⊔ b.polynomialIdentity r S' :=
    (congrArg r.ρ h).trans (r.hMem_7 _ (b.zModIff S) (b.aboveBound S) _ (b.zModIff S') (b.aboveBound S'))
  have mod := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (b.polynomialIdentity r S) (b.polynomialIdentity r S')
  rw [← sup, b.polynomialIdentityIdentity_37, b.polynomialIdentityIdentity_37, b.polynomialIdentityIdentity_37] at mod
  linarith [FiniteMassSubmoduleSystem.rank_sup_add_rank_inf S S']

private theorem submoduleSystemSub_24 (v : Matrix ι κ ℤ) (U : κ → M.Sub Unit) :
    FiniteMassSubmoduleSystem.rank (M := r.M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun j => intMatrixCast K v j i) (b.polynomialIdentity r (U i))) =
      T.localRank (SubmoduleSystem.Sub.isUnitGtElim v fun i => b.grpOver (U i)) := by
  have mem := ClosedSubmoduleSystem.submoduleSystemMembership_2 v fun i => b.zModIff (U i)
  have le : (SubmoduleSystem.Sub.isUnitGtElim v fun i => b.grpOver (U i)) ≤ T.o.pow ι := Finset.sup_le fun i _ =>
    (b.map (Matrix.of fun j _ => v j i) (U i)).trans (b.aboveBound _)
  rw [← r.hMem_5 _ mem le, r.submoduleSystemIdentity_13 v fun i => ⟨b.zModIff _, b.aboveBound _⟩, FiniteMassSubmoduleSystem.submoduleSystemIdentity_7]
  rfl
end ClosedSubPurePureData

namespace PowerInvariantGaussianModel.LocalImpl
variable {Z : PowerInvariantGaussianModel} {P : ℕ} [hP : Fact P.Prime] (D : Z.LocalImpl P) (r : D.R.T.DepSubalgebraEndDegreeDepData (ZMod P))

private theorem actInProof_4 {a : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) r.M}
    (ha : ∀ g S, (a.hom g).app Unit (D.grpOverPrimes_2.polynomialIdentity r S) = D.grpOverPrimes_2.polynomialIdentity r ((Z.massRep.act.hom g).app Unit S)) :
    Z.massRep.SubSubgroupEquivTopPairData r.M (D.grpOverPrimes_2.polynomialIdentity r) a where
  logLeNatAbs := D.grpOverPrimes_2.polynomialIdentityIdentity_37 r
  top := (congrArg r.ρ (D.grpOverPrimes_2.subIdentity_2 Z.rep.mass)).trans r.topIdentity_14
  act := ha
  pair _ _ hx hx' β β' := D.grpOverPrimes_2.polynomialIdentityIdentity_39 r (D.stepIdentity_28 hP.out hx hx' β β')
  power c _ _ _ _ v x β hx := by
    obtain ⟨w, rfl⟩ : ∃ w, intMatrixCast (ZMod P) w = v :=
      ⟨fun j i => (ZMod.intCast_surjective (v j i)).choose,
        Matrix.ext fun j i => (ZMod.intCast_surjective (v j i)).choose_spec⟩
    refine (D.grpOverPrimes_2.submoduleSystemSub_24 r w _).trans (Eq.trans ?_ (D.grpOverPrimes_2.submoduleSystemSub_24 r w _).symm)
    have pow := fun i => D.hGrpOverIdentity_3 _ (β i) (c.ofFnInProof (hx i)).1
    have sum := fun i => D.hGrpOverIdentity_3 _ (β i) (c.ofFnInProof (hx i)).2
    exact (congrArg (fun V => D.R.T.localRank (SubmoduleSystem.Sub.isUnitGtElim w V)) (funext pow)).trans
      ((D.submoduleSystemIdentity_18 hP.out c w x β hx).trans (congrArg (fun V => D.R.T.localRank (SubmoduleSystem.Sub.isUnitGtElim w V)) (funext sum)).symm)

theorem zMod_81 : Nonempty (NumberFieldFinrankCondition Z.massRep D.grpOverPrimes_2 (ZMod P)) := by
  obtain ⟨r⟩ := D.R.T.zMod_102 P (D.subgroupEquivProd hP.out)
  obtain ⟨a, hZModIntCastSurjective, hZModIntCastSurjective_2⟩ := r.subEqApp ZMod.intCast_surjective D.act
  have act : ∀ g ι [Fintype ι] (S : Z.M.Sub ι),
      (a.hom g).app ι (D.grpOverPrimes_2.polynomialIdentity r S) = D.grpOverPrimes_2.polynomialIdentity r ((Z.massRep.act.hom g).app ι S) := fun g ι _ S =>
    (hZModIntCastSurjective_2 g ι _ (D.grpOverPrimes_2.zModIff S) (D.grpOverPrimes_2.aboveBound S)).trans (congrArg r.ρ (D.actIdentity_2 hP.out g S))
  exact ⟨{ res := (D.actInProof_4 r (a := ⟨a, hZModIntCastSurjective⟩) fun g => act g Unit).cardIdentity
           red := D.grpOverPrimes_2.polynomialIdentity r
           finrankBoundPolynomialIdentity := D.grpOverPrimes_2.polynomialIdentityIdentity_37 r
           polynomialIdentityMemResidueField _ _ _ := rfl
           polynomialIdentityEqFinrankBound g ι _ S := (act g ι S).symm
           polynomialIdentityIdentity_3 := D.grpOverPrimes_2.polynomialIdentityIdentity_3 r
           polynomialIdentityBound := D.grpOverPrimes_2.polynomialIdentityBound r }⟩
end PowerInvariantGaussianModel.LocalImpl

end ArithmeticProofFramework
