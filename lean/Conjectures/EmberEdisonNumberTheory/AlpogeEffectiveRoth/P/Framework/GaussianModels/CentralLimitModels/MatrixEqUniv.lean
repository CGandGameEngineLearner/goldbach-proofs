module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.PowerInvariantGaussianModel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.MeasureEqProd

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]

theorem isProbabilityMeasureInProof_4 (hm : totalRank L = 1) (x y : L2Filtration L) : IsProbabilityMeasure (jointRankMeasure x y) :=
  isProbabilityMeasure_iff_real.2 (by rw [measureIdentity_5, hm])

theorem posNNRealGt {t : ℝ≥0} (ht : t ≠ 0) (x y : L2Filtration L) :
    jointRankMeasure (t • x) (t • y) = (jointRankMeasure x y).map fun z => (t : ℝ) • z :=
  measureIdentity _ _ fun a b => by
    have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), stepBoundInProof ht, stepBoundInProof ht,
      ← jointRankMeasure_Ici_prod_Ici]
    congr 1
    ext z
    simp only [mem_preimage, mem_prod, mem_Ici, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_le_iff₀' pos]

theorem measureIdentity_30 (hm : totalRank L = 1) : jointRankMeasure (0 : L2Filtration L) 0 = Measure.dirac 0 :=
  measureIdentity _ _ fun a b => by
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_Ici.prod measurableSet_Ici), stepEqBot, stepEqBot]
    by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0 <;>
      simp [indicator, ha, hb, CompleteRankLattice.val_bot, Prod.le_def, ← hm, totalRank]
end L2Filtration

namespace RepresentedGaussianModel
variable (P : RepresentedGaussianModel) {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}

instance (x x' : PartitionPath MixedAlphabetIndex) : IsProbabilityMeasure (L2Filtration.jointRankMeasure (P.F x) (P.F x')) :=
  L2Filtration.isProbabilityMeasureInProof_4 (L := P.M.Sub Unit) P.rep.mass _ _

theorem moveIdentity_30 (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (g : renamingGroup MixedAlphabetIndex) :
    L2Filtration.jointRankMeasure (P.F (x.move g.1)) (P.F (x'.move g.1)) = L2Filtration.jointRankMeasure (P.F x) (P.F x') := by
  obtain ⟨act, logLeNatAbs, step⟩ := P.rep.subEqApp aevalIffImpMap P.model P.gen
  refine L2Filtration.measureIdentity _ _ fun a b => ?_
  rw [L2Filtration.jointRankMeasure_Ici_prod_Ici, ← step g x a hx, ← step g x' b hx']
  exact (logLeNatAbs g Unit _).symm.trans (congrArg FiniteMassSubmoduleSystem.rank ((act.hom g).appIdentity _ _))

theorem evalIffIdentity_21 (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I) (c : ℕ) {w : ℝ} (hw : 0 < w) :
    L2Filtration.jointRankMeasure (P.F ((x.mvPolynomialIffAeval_2 c).dilate w)) (P.F ((x'.mvPolynomialIffAeval_2 c).dilate w)) =
      (L2Filtration.jointRankMeasure (P.F x) (P.F x')).map fun z => w • z := by
  lift w to ℝ≥0 using hw.le
  have ne : w ≠ 0 := (NNReal.coe_pos.1 hw).ne'
  obtain ⟨g, -, -, hg⟩ := moveIdentity_5 c I
  rw [P.rep.evalIffEqScaleRoots aevalIffImpMap P.model ⟨_, hx.mvPolynomialIffAeval_2 c⟩ ne, P.rep.evalIffEqScaleRoots aevalIffImpMap P.model ⟨_, hx'.mvPolynomialIffAeval_2 c⟩ ne,
    L2Filtration.posNNRealGt ne, hg x hx, hg x' hx', P.moveIdentity_30 ⟨I, hx⟩ ⟨I, hx'⟩]

theorem prodIdentity_67 {I' : Finset MixedAlphabetIndex} {y y' : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I) (hy : y.IsFiltrationOn I')
    (hy' : y'.IsFiltrationOn I') (hd : Disjoint I I') : L2Filtration.jointRankMeasure (P.F (x.add y)) (P.F (x'.add y')) =
      ((L2Filtration.jointRankMeasure (P.F x) (P.F x')).prod (L2Filtration.jointRankMeasure (P.F y) (P.F y'))).map fun p => p.1 + p.2 := by
  have step : ∀ {A : Finset MixedAlphabetIndex} {z : PartitionPath MixedAlphabetIndex}, z.IsFiltrationOn A → ∀ a,
      SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration P.F A) Unit ((P.F z).step a) := fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [P.add _ _ _ _ hx hy hd, P.add _ _ _ _ hx' hy' hd]
  exact FiniteMassSubmoduleSystem.Indep.prodIdentity_7 (P.prod.pEqZero hd) (SubmoduleSystem.submoduleSystemGt _) (SubmoduleSystem.submoduleSystemGt _) P.rep.mass (step hx) (step hy)
    (step hx') (step hy')

theorem evalIffEqMeasure (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I) {J : Type} [Fintype J] [DecidableEq J] {c : J → ℕ}
    (hc : Function.Injective c) {w : J → ℝ} (hw : ∀ k, 0 < w k) (s : Finset J) :
    L2Filtration.jointRankMeasure (P.F (PartitionPath.mprInProof s fun k => (x.mvPolynomialIffAeval_2 (c k)).dilate (w k)))
        (P.F (PartitionPath.mprInProof s fun k => (x'.mvPolynomialIffAeval_2 (c k)).dilate (w k))) =
      (Measure.pi fun _ : J => L2Filtration.jointRankMeasure (P.F x) (P.F x')).map fun ω => ∑ k ∈ s, w k • ω k := by
  have disjointSpan : ∀ {k k'}, k ≠ k' → Disjoint (I.image (MixedAlphabetIndex.supIdentity (c k))) (I.image (MixedAlphabetIndex.supIdentity (c k'))) := fun ne => by
    simp only [Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
    exact ne (hc (MixedAlphabetIndex.supIdentityIff e).1).symm
  have on : ∀ {z : PartitionPath MixedAlphabetIndex}, z.IsFiltrationOn I → ∀ s : Finset J, (PartitionPath.mprInProof s fun k => (z.mvPolynomialIffAeval_2 (c k)).dilate (w k)).IsFiltrationOn
      (s.biUnion fun k => I.image (MixedAlphabetIndex.supIdentity (c k))) := fun hz s =>
    PartitionPath.biUnionInProof s _ _ (fun k _ => (hz.mvPolynomialIffAeval_2 _).evalIff (hw k)) fun _ _ _ _ ne => disjointSpan ne
  induction s using Finset.induction_on with
  | empty =>
    rw [PartitionPath.emptyEqAevalIff, PartitionPath.emptyEqAevalIff, P.rep.zero,
      L2Filtration.measureIdentity_30 (L := P.M.Sub Unit) P.rep.mass]
    simp
  | insert k s hk ih =>
    rw [PartitionPath.insertIdentity, PartitionPath.insertIdentity, measureEqProd _ w hk, ← ih, ← P.evalIffIdentity_21 hx hx' (c k) (hw k)]
    exact P.prodIdentity_67 ((hx.mvPolynomialIffAeval_2 _).evalIff (hw k)) ((hx'.mvPolynomialIffAeval_2 _).evalIff (hw k)) (on hx s) (on hx' s)
      ((Finset.disjoint_biUnion_right _ _ _).2 fun k' hk' => disjointSpan fun e => hk (e ▸ hk'))
end RepresentedGaussianModel

theorem PosMoveAddData.matrixEqUniv_3 (W : PosMoveAddData) (x : PartitionPath MixedAlphabetIndex) :
    W.matrixInProof_44 x = PartitionPath.mprInProof Finset.univ fun c : W.s => (x.mvPolynomialIffAeval_2 c).dilate (W.w c) := by
  funext t
  simp only [PosMoveAddData.matrixInProof_44, PartitionPath.mprInProof, Finset.univ_eq_attach]
  rw [Finset.sup_attach W.s fun c => (x.mvPolynomialIffAeval_2 c).dilate (W.w c) t,
    Finset.inf_attach W.s fun c => (x.mvPolynomialIffAeval_2 c).dilate (W.w c) t]

end ArithmeticProofFramework
