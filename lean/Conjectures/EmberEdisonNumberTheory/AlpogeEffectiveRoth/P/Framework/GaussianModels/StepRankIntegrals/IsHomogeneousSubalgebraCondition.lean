module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.TendstoGtDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.TendstoGtAtTop
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.MatrixEqInl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.ExistsSubmoduleEval
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.TendstoGtStep

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.CongrDistLimUnderTheory
open RadialMetricAction PartitionPath RealValuedLattice

variable {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}

theorem aevalIffIdentity_12 (k : ℕ) : (zero : PartitionPath MixedAlphabetIndex).pull k = zero := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [pull, zero, F, ht, ite_true]
  · simp only [pull, zero, F, ht, ite_false, ite_self]
    rfl

theorem pullInProof_2 (hx : x.IsNonnegativeFiltration) (k : ℕ) : (x.pull k).IsNonnegativeFiltration := let ⟨_, h⟩ := hx.1; (pullSubmoduleCard k hx h).1

theorem leTotalImp (h : x.IsFiltrationOn I) : OnCommonChain I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun le => sup_le_sup_right (h.mono le) _)
    fun le => sup_le_sup_right (h.mono le) _⟩

theorem tendstoGtPull_3 (hx : x.IsNonnegativeFiltration) : Tendsto (fun k => (x.pull k).norm) atTop (𝓝 x.norm) := by
  obtain ⟨I, h⟩ := hx.1
  have lim := (tendstoGtSubmoduleCard hx hx (leTotalImp h)).sqrt
  simpa only [← h.normEqValuationBound, fun k => (pullSubmoduleCard k hx h).2.normEqValuationBound.symm, Real.sqrt_sq (PartitionPath.normNonneg _)] using lim

theorem subLeSum_7 {M : FiniteMassSubmoduleSystem.{0} ℚ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (U V : κ → M.Sub Unit) : |FiniteMassSubmoduleSystem.rank (columnSpan v U) - FiniteMassSubmoduleSystem.rank (columnSpan v V)| ≤ ∑ i, rankDistance (U i) (V i) := by
  have mulMemOfReal : ∀ U V : κ → M.Sub Unit, FiniteMassSubmoduleSystem.rank (columnSpan v U) - FiniteMassSubmoduleSystem.rank (columnSpan v V) ≤ ∑ i, rankDistance (U i) (V i) :=
    fun U V => (FromColsISupSumTheory.subLeRel v U V).trans (Finset.sum_le_sum fun i _ => by
      rw [relIdentity_2]; exact le_add_of_nonneg_right (relNonneg _ _))
  exact abs_sub_le_iff.2 ⟨mulMemOfReal U V, by simpa only [supCommInfCommEq] using mulMemOfReal V U⟩

variable (m : GaussianSeedModel BinaryIndex)

def limUnderAtTop_4 (x : PartitionPath MixedAlphabetIndex) : m.M.F := limUnder atTop fun k => m.F (x.pull k)

theorem tendstoGtPull (hx : x.IsNonnegativeFiltration) : Tendsto (fun k => m.F (x.pull k)) atTop (𝓝 (limUnderAtTop_4 m x)) :=
  haveI := L2Filtration.completeSpace (L := m.M.Sub Unit)
  (m.cauchySeqGtPull hx).tendsto_limUnder

theorem aevalIffIdentity_17 : limUnderAtTop_4 m zero = m.F zero :=
  tendsto_nhds_unique (tendstoGtPull m leTopImpMap.zero) (by simpa only [aevalIffIdentity_12] using tendsto_const_nhds)

theorem stepEqNorm_2 (hx : x.IsNonnegativeFiltration) (ne : x ≠ zero) (b : ℝ) : val ((limUnderAtTop_4 m x).step b) = gaussianRealReal x.norm b := by
  have pos : x.norm ≠ 0 := fun e => ne (hx.1.normIff_4.1 e)
  refine L2Filtration.stepIdentity_36 (L := m.M.Sub Unit) m.mass (tendstoGtPull m hx)
    (continuous_iff_continuousAt.2 fun c =>
      (continuousAtGt_2 pos c).comp (continuousAt_const.prodMk continuousAt_id)) (fun c => ?_) b
  refine ((continuousAtGt_2 pos c).tendsto.comp
    ((tendstoGtPull_3 hx).prodMk_nhds tendsto_const_nhds)).congr fun k => ?_
  exact (m.rep.stepEqNorm leTopImpMap m.uniformMordellCountSharpIffRoot (pullInProof_2 hx k) c).symm

structure IsHomogeneousSubalgebraCondition (y : ℕ → PartitionPath BinaryIndex) (x : PartitionPath MixedAlphabetIndex) : Prop where
  chain : x.IsNonnegativeFiltration
  tendsto : Tendsto (fun k => m.F (y k)) atTop (𝓝 (limUnderAtTop_4 m x))
  zero : x = zero → ∀ k, y k = zero

theorem pullGt (hx : x.IsNonnegativeFiltration) : IsHomogeneousSubalgebraCondition m (fun k => x.pull k) x :=
  ⟨hx, tendstoGtPull m hx, fun e k => e ▸ aevalIffIdentity_12 k⟩

variable {m} in
theorem IsHomogeneousSubalgebraCondition.tendstoGtStep_2 {y : ℕ → PartitionPath BinaryIndex} (h : IsHomogeneousSubalgebraCondition m y x) (b : ℝ) :
    Tendsto (fun k => rankDistance ((m.F (y k)).step b) ((limUnderAtTop_4 m x).step b)) atTop (𝓝 0) := by
  by_cases e : x = PartitionPath.zero
  · simpa only [h.zero e, e, aevalIffIdentity_17, valueEqZero_30] using tendsto_const_nhds
  refine L2Filtration.tendstoGtStep_9 (L := m.M.Sub Unit) m.mass h.tendsto ?_
  simp only [stepEqNorm_2 m h.chain e]
  exact (continuousAtGt_2 (fun n => e (h.chain.1.normIff_4.1 n)) b).comp
    (continuousAt_const.prodMk continuousAt_id)

theorem equivGtPull {κ : Type} [Finite κ] {x : κ → PartitionPath MixedAlphabetIndex} (hx : ∀ i, (x i).IsNonnegativeFiltration)
    {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} (hg : IsRenaming g) : ∃ h : ℕ → Equiv.Perm (SampleSpace BinaryIndex),
      (∀ k, IsRenaming (h k)) ∧ ∀ i, IsHomogeneousSubalgebraCondition m (fun k => ((x i).pull k).move (h k)) ((x i).move g) := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', on⟩ := polynomialNeNum x fun i => (hx i).1
  obtain ⟨h, supportEqAlgebraMap, lim⟩ := m.tendstoGtDist_9 (hI.mono (Finset.subset_union_left (s₂ := I')))
  have chain := fun i => leTopImpMap.move (hx i) ⟨I, hI⟩
  refine ⟨h, supportEqAlgebraMap, fun i => ⟨chain i, (tendstoGtPull m (chain i)).congr_dist
    (lim _ (hx i) ((on i).elimConditionMonoFinite Finset.subset_union_right)), fun e k => ?_⟩⟩
  have : x i = PartitionPath.zero := by
    rw [← (hx i).1.normIff_4, ← (hx i).1.moveEqNorm ⟨I, hI⟩, (chain i).1.normIff_4, e]
  rw [this, aevalIffIdentity_12, aevalIffIdentity_2]

theorem tendstoGtStep_15 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {x : κ → PartitionPath MixedAlphabetIndex}
    {y : κ → ℕ → PartitionPath BinaryIndex} (h : ∀ i, IsHomogeneousSubalgebraCondition m (y i) (x i)) (a : κ → ℝ) :
    Tendsto (fun k => FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (m.F (y i k)).step (a i))) atTop
      (𝓝 (FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (limUnderAtTop_4 m (x i)).step (a i)))) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => subLeSum_7 v _ _) ?_)
  simpa using tendsto_finsetSum Finset.univ fun i _ => (h i).tendstoGtStep_2 (a i)

theorem moveEqStep_2 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → PartitionPath MixedAlphabetIndex) (a : κ → ℝ)
    (g : Equiv.Perm (SampleSpace MixedAlphabetIndex)) (hx : ∀ i, (x i).IsNonnegativeFiltration) (hg : IsRenaming g) :
    FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (limUnderAtTop_4 m ((x i).move g)).step (a i)) =
      FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (limUnderAtTop_4 m (x i)).step (a i)) := by
  obtain ⟨h, supportEqAlgebraMap, approx⟩ := equivGtPull m hx hg
  exact tendsto_nhds_unique ((tendstoGtStep_15 m v approx a).congr fun k =>
    m.move v _ a (h k) (fun i => pullInProof_2 (hx i) k) (supportEqAlgebraMap k))
    (tendstoGtStep_15 m v (fun i => pullGt m (hx i)) a)

theorem tendstoGt_8 {ι : Type} [Fintype ι] (w : submoduleInProof_72 ℚ ({x : PartitionPath MixedAlphabetIndex // x.IsNonnegativeFiltration} × ℝ) ι) :
    Tendsto (fun k => FiniteMassSubmoduleSystem.rank (M := m.M) (w.eval (subInProof_62 PartitionPath.IsNonnegativeFiltration fun x => m.F (x.pull k)))) atTop
      (𝓝 (FiniteMassSubmoduleSystem.rank (M := m.M) (w.eval (subInProof_62 PartitionPath.IsNonnegativeFiltration (limUnderAtTop_4 m))))) := by
  obtain ⟨l, evalBoundInProof⟩ := w.existsSub_6.{0}
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => (subBound (L := m.M.Sub ι) _ _).trans (evalBoundInProof _ _ _)) ?_)
  simpa [subInProof_62] using tendsto_list_sum l fun a _ => (pullGt m a.1.2).tendstoGtStep_2 a.2

theorem normIdentity_50 {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I : Finset N} {x x' : PartitionPath N}
    (hc : OnCommonChain I x x') : x.norm ^ 2 = entropyProfilePairing I x x ∧ x.norm * (entropyProfilePairing I x x' / x.norm) = entropyProfilePairing I x x' ∧
      (entropyProfilePairing I x x' / x.norm) ^ 2 + √(entropyProfilePairing I x' x' - (entropyProfilePairing I x x' / x.norm) ^ 2) ^ 2 = entropyProfilePairing I x' x' := by
  have root : √(entropyProfilePairing I x x) = x.norm := by rw [← hc.1.normEqValuationBound, Real.sqrt_sq x.normNonneg]
  exact root ▸ powIdentity_56 (hc.1.normEqValuationBound ▸ sq_nonneg _) (hc.2.1.normEqValuationBound ▸ sq_nonneg _) (valuationBoundBound_3 hc.1 hc.2.1)

theorem tendstoGtPull_2 (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration) (hc : OnCommonChain I x x') :
    Tendsto (fun k => entropyProfilePairing (MixedAlphabetIndex.submoduleCard_2 k I) (x.pull k) (x'.pull k) / (x.pull k).norm) atTop
      (𝓝 (entropyProfilePairing I x x' / x.norm)) := by
  by_cases e : x.norm = 0
  · have zero : ∀ k, (x.pull k).norm = 0 := fun k => by
      rw [(pullInProof_2 hx k).1.normIff_4, hx.1.normIff_4.1 e, aevalIffIdentity_12]
    simpa only [e, zero, div_zero] using tendsto_const_nhds
  · exact (tendstoGtSubmoduleCard hx hx' hc).div (tendstoGtPull_3 hx) e

theorem hxLaw : HasGaussianChainLaw PartitionPath.IsNonnegativeFiltration (limUnderAtTop_4 m) := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  have law : ∀ k, L2Filtration.jointRankMeasure (m.F (x.pull k)) (m.F (x'.pull k)) = measureInProof_5 _ _ _ := fun k =>
    have h := normIdentity_50 (submoduleCardPull k hx hx' hc)
    L2Filtration.measureIdentity _ _ fun a b => (realIdentity_2 _ _ _ a b).trans (m.normal _ _ _ (pullInProof_2 hx k)
      (pullInProof_2 hx' k) (submoduleCardPull k hx hx' hc) _ _ _ h.1 h.2.1 h.2.2 a b).symm
  obtain ⟨h₁, h₂, h₃⟩ := normIdentity_50 hc
  rw [← realIdentity_2, linearCombinationEq (hp.trans h₁.symm) (hq.trans h₂.symm) (hr.trans h₃.symm),
    ← FiniteMassSubmoduleSystem.subCardEq, ← L2Filtration.jointRankMeasure_Ici_prod_Ici]
  congr 1
  refine leAntisymmContEq (l := atTop) (fun k => L2Filtration.jointRankMeasure (m.F (x.pull k)) (m.F (x'.pull k)))
    (fun a b => ?_) fun f hf bound => ?_
  · have word := tendstoGt_8 m ((submoduleInProof_72.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [submoduleInProof_72.eval, subInProof_62] at word
    simp only [L2Filtration.jointRankMeasure_Ici_prod_Ici]
    exact word
  · have hHxIdentity_5 := tendstoGtPull_2 hx hx' hc
    simp only [law]
    exact tendstoGtAtTop_31 (tendstoGtPull_3 hx) hHxIdentity_5
      ((tendstoGtSubmoduleCard hx' hx' (leTotalImp hc.2.1)).sub (hHxIdentity_5.pow 2)).sqrt hf bound

theorem tendstoNhdsUniqueHxEq (I I' : Finset MixedAlphabetIndex) (x x' : PartitionPath MixedAlphabetIndex) (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration) (on : x.IsFiltrationOn I)
    (hcovInProof : x'.IsFiltrationOn I') (hd : Disjoint I I') : limUnderAtTop_4 m (x.add x') = limUnderAtTop_4 m x ⊞₂ limUnderAtTop_4 m x' := by
  refine tendsto_nhds_unique (tendstoGtPull m (leTopImpMap.add hx hx' on hcovInProof hd))
    (((continuousGt.tendsto _).comp ((tendstoGtPull m hx).prodMk_nhds (tendstoGtPull m hx'))).congr fun k => ?_)
  rw [pullIdentity_5]
  exact (m.add _ _ _ _ (pullInProof_2 hx k) (pullInProof_2 hx' k) (pullSubmoduleCard k hx on).2 (pullSubmoduleCard k hx' hcovInProof).2
    (disjointSubmoduleCard k hd k)).symm

theorem stepPull : IndependentRanksMultiply PartitionPath.IsNonnegativeFiltration (limUnderAtTop_4 m) := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := existsSubmoduleEval hS
  obtain ⟨w', rfl, hcovInProof⟩ := existsSubmoduleEval hT
  obtain ⟨v, hvImpl⟩ := w.subEqEval w'
  have step : ∀ k {A : Finset MixedAlphabetIndex} (x : PartitionPath MixedAlphabetIndex) (a : ℝ), x.IsNonnegativeFiltration → x.IsFiltrationOn A →
      (m.F (x.pull k)).step a ∈ stepSubspacesOn PartitionPath.IsNonnegativeFiltration m.F (MixedAlphabetIndex.submoduleCard_2 k A) :=
    fun k _ x a hx hA => ⟨_, a, pullInProof_2 hx k, (pullSubmoduleCard k hx hA).2, rfl⟩
  have lim := tendstoGt_8 m v
  rw [hvImpl m.M.toSubmoduleSystem] at lim
  refine tendsto_nhds_unique (lim.congr fun k => ?_) ((tendstoGt_8 m w).mul (tendstoGt_8 m w'))
  rw [hvImpl m.M.toSubmoduleSystem]
  exact m.prod _ _ (disjointSubmoduleCard k hd k) _ _ (on _ _ _ (step k)) (hcovInProof _ _ _ (step k))

end ArithmeticProofFramework.CongrDistLimUnderTheory
