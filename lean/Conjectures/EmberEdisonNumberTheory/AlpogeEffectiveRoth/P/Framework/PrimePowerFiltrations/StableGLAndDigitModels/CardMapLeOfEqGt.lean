module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.LabDist
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Isomorphic
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.OffPar
import all Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Congr

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.InftyIsDenseTheory
open RadialMetricAction IsCompleteCAT0 ResidueGeometry RenamingSupportSingleSubsetTheory
variable {p : ℕ} [Fact p.Prime]

section Curves
variable {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {N : Finset (OnePoint (PrimeFieldClosure p))} {z z' : OnePoint (PrimeFieldClosure p) → M.F}

theorem precInProof {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, RadialMetricAction.IdealIndRenameBindData n n' (z v)) (s) :
    RadialMetricAction.IdealIndRenameBindData n n' (frobeniusLimit p N z s) :=
  (L2Filtration.IsOpposite.sEqStep hn _).1 (onePointLab p N z s hn fun v hvImpl => (L2Filtration.IsOpposite.sEqStep hn _).2 (hk v hvImpl))

theorem toNatIdentity {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, RadialMetricAction.IdealIndRenameBindData n n' (z v))
    (a : OnePoint (PrimeFieldClosure p) → ℝ≥0) (s) :
    frobeniusLimit p N (fun v => z v ⊞₂ a v • n) s = frobeniusLimit p N z s ⊞₂ (∑ v ∈ N, a v) • n :=
  sumIdentity_6 p N z s hn (fun v hvImpl => (L2Filtration.IsOpposite.sEqStep hn _).2 (hk v hvImpl)) a

theorem partInductionOnGt {P : Set M.F} (hP : SmulBoxSpanDisjointUnionRightData P) {x : OnePoint (PrimeFieldClosure p) → M.F}
    {φ : OnePoint (PrimeFieldClosure p) → M.F → ℝ} (hz : ∀ v ∈ N, z v ∈ P) (hx : ∀ v, CharZeroCondition_2 P (x v) (φ v)) {y : M.F}
    (hy : CharZeroCondition_2 P y fun u => ∑ v ∈ N, φ v u) (s) : frobeniusLimit p N (fun v => z v ⊞₂ x v) s = frobeniusLimit p N z s ⊞₂ y := by
  classical
  have part : ∀ D ⊆ N, ∃ y, CharZeroCondition_2 P y (fun u => ∑ v ∈ D, φ v u) ∧
      frobeniusLimit p N (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = frobeniusLimit p N z s ⊞₂ y := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, CharZeroCondition_2.aevalIff hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y, hy, e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', topInProof, par⟩ := (hx a).lamEqFinrankIdentity
      have mem : ∀ v ∈ N, (if v ∈ D then z v ⊞₂ x v else z v) ∈ P := fun v hvImpl => by
        split_ifs
        exacts [hP.box _ (hz v hvImpl) _ (hx v).mem, hz v hvImpl]
      have one := toNatIdentity topInProof (fun v hvImpl => par _ (mem v hvImpl)) (fun v => if v = a then 1 else 0) s
      rw [Finset.sum_ite_eq', ite_eq_left (hD (Finset.mem_insert_self a D)), one_smul] at one
      refine ⟨y ⊞₂ x a, (hy.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← RadialMetricAction.IdealIndRenameBindData.elimInProof topInProof (precInProof topInProof (fun v hvImpl => par _ (hz v hvImpl)) s) (par y hy.mem), ← e, ← one]
      refine rangeConditionOnePointEq p _ _ _ _ fun v _ => ?_
      by_cases hvImpl : v = a
      · simp [hvImpl, ha]
      · simp [hvImpl]
  obtain ⟨y', hy', e⟩ := part N subset_rfl
  rw [hy.isomorphicImpl hy' fun _ _ => rfl, ← e]
  exact rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => (ite_eq_left hvImpl).symm

theorem submoduleIdentity_37 (h : ∀ s ∉ N, frobeniusLimit p N z s = frobeniusLimit p N z' s) : submoduleInProof_34 p N z = submoduleInProof_34 p N z' := by
  have off : ∀ᶠ s in cofinite, s ∉ N := N.eventually_cofinite_notMem
  have prod : ∀ r, (∀ s ∉ N, radius (frobeniusLimit p N z s) = r) → conePairing (submoduleInProof_34 p N z) (submoduleInProof_34 p N z') = r ^ 2 := fun r hr =>
    tendsto_nhds_unique ((submoduleInProof_34 p N z).tendstoGtMatrix (submoduleInProof_34 p N z')) (tendsto_const_nhds.congr' (off.mono fun s hs => by
      simp only [submoduleIdentity_2, ← h s hs, matrixEqPow, hr s hs]))
  have left := prod _ fun s _ => (submoduleIdentity_7 p N z s).symm
  have right := prod _ fun s hs => (congrArg radius (h s hs)).trans (submoduleIdentity_7 p N z' s).symm
  refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_)
  rw [integrableOnEqIoi]
  linarith

theorem memMapLeftInverseInvFunGt (C : Finset (OnePoint (ZMod p))) (z : OnePoint (PrimeFieldClosure p) → M.F) (s) :
    frobeniusLimit p (C.map (onePointEmbedding p)) z (onePointEmbedding p s) = fibZMod p C (fun v => z (onePointEmbedding p v)) s :=
  rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => by
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hvImpl
    rw [Function.leftInverse_invFun (onePointEmbedding p).injective]
end Curves

variable {W : ResidueGaussianGeometry p} {j : ℕ}

theorem actGt_5 (σ : mixedRenamingGroup) (N) (z : OnePoint (PrimeFieldClosure p) → W.M.F) (s) :
    σ • frobeniusLimit p N z s = frobeniusLimit p N (fun v => σ • z v) s :=
  (appRangeCondition p _ _ _ (W.act.hom σ) (W.rank_act σ Unit)).symm

variable [W.IsDense] {g : stableGLModPow p j} {β : OnePoint (PrimeFieldClosure p) → ℕ →₀ ℝ} {z : OnePoint (PrimeFieldClosure p) → W.M.F}

theorem sumMembership_26 {d : ℕ} {N : Finset (OnePoint (PrimeFieldClosure p))} (hz : ∀ v ∈ N, RangeImageTopCondition d g (β v) (z v)) (s) :
    RangeImageTopCondition d g (∑ v ∈ N, β v) (frobeniusLimit p N z s) := by
  obtain ⟨I, on, hI⟩ := powNotMemI fun v hvImpl => (hz v hvImpl).1
  refine iffSubmoduleSizeRangeImage.2 ⟨⟨I, fun a I' ha hd => ?_, hI⟩,
    precInProof (submoduleSize_3 _) (fun v hvImpl => (iffSubmoduleSizeRangeImage.1 (hz v hvImpl)).2.1) s, fun σ hσ => ?_⟩
  · rw [actGt_5]
    exact rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => on v hvImpl a I' ha hd
  · rw [← partInductionOnGt evalIffSmul_3 (fun v hvImpl => zMembership_5 (on v hvImpl) hI g) (fun v => sumGt submoduleSubfieldZMod_4 g (β v))
      (sumGt_3 submoduleSubfieldZMod_4 g N β), actGt_5]
    exact rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => (iffSubmoduleSizeRangeImage.1 (hz v hvImpl)).2.2 σ hσ

variable {D : PrimeDigitModel W} {η l : ℝ} (h : ResidueGeometry.IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
include h hG

theorem sumMembership_9 {N : Finset (OnePoint (PrimeFieldClosure p))} (hz : ∀ v ∈ N, AtTopMatrixCondition G g (β v) (z v)) (s) :
    AtTopMatrixCondition G g (∑ v ∈ N, β v) (frobeniusLimit p N z s) := by
  filter_upwards [(eventually_all_finset N).2 hz, subgroupSubsetRange g (∑ v ∈ N, β v)] with d a b
  have prec := sumMembership_26 (fun v hvImpl => (a v hvImpl).1) s
  refine ⟨prec, le_antisymm (matrixBound_32 h hG b.1 b.2 prec) ?_⟩
  rw [matrixIdentity_204 h hG b.1, ← Finset.sum_congr rfl fun v hvImpl => (a v hvImpl).2, matrixIdentity]
  simpa only [matrixIdentity (coordBoxSum G d)] using matrixBound_6 p N z s (coordBoxSum G d)

theorem memMapOfMemGt (O : LiftingModel D η l G) {C : Finset (OnePoint (ZMod p))}
    (hz : ∀ v ∈ C.map (onePointEmbedding p), AtTopMatrixCondition G g (β v) (z v)) (s : OnePoint (ZMod p)) :
    O.embed (frobeniusLimit p (C.map (onePointEmbedding p)) z (onePointEmbedding p s)) = frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => O.embed (z v)) (onePointEmbedding p s) := by
  rw [memMapLeftInverseInvFunGt, memMapLeftInverseInvFunGt]
  exact labEqCard h hG O.T C (fun v hvImpl => hz _ (Finset.mem_map_of_mem _ hvImpl)) s

theorem cardMapLeOfEqGt (O : LiftingModel D η l G) {C : Finset (OnePoint (ZMod p))} (h3 : 3 ≤ C.card)
    (hz : ∀ v ∈ C.map (onePointEmbedding p), AtTopMatrixCondition G g (β v) (z v)) {s} (hs : s ∉ C.map (onePointEmbedding p)) :
    O.embed (frobeniusLimit p (C.map (onePointEmbedding p)) z s) = frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => O.embed (z v)) s := by
  refine distCardLeAntisymmGt p _ z O.T.embed (by rwa [Finset.card_map]) hs (le_of_eq ?_)
  rw [sqEqSqValueNonnegEq p _ _ s (onePointEmbedding p OnePoint.infty), sqEqSqValueNonnegEq p _ z s (onePointEmbedding p OnePoint.infty),
    ← memMapOfMemGt h hG O hz, O.matrixIdentityEq_2]

end ArithmeticProofFramework.PrimePowerModules.InftyIsDenseTheory
