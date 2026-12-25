module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.RepresentedGaussianModel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.ChainLiftValidData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

namespace GaussianSeedModel
variable (m : GaussianSeedModel MixedAlphabetIndex)
theorem existsAtTopTendsto : ∃ (J : ColumnFunctional MixedAlphabetIndex) (Δ : ℕ → ColumnFunctional MixedAlphabetIndex), m.IsAdmissibleSubringCondition J ∧ GaussianFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration J Δ :=
  ⟨_, _, fun _ _ => (LeOfTendstoOfTendstoCongrTheory.atTopInProof_12 m).tendsto, LeOfTendstoOfTendstoCongrTheory.atTopGt_3 m (𝒰 := (hyperfilter ℕ).map Nat.cast)
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)⟩

private def integralIdentityCoeffIdentity (f : ColumnFunctional MixedAlphabetIndex) (x x' : PartitionPath MixedAlphabetIndex) (ϑ : ℝ) : ℝ :=
  (f (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ) + (f (FilteredColumnSystem.twoColumnTest x' x ϑ) - ϑ)

private theorem distIdentity_86 {I I' : Finset MixedAlphabetIndex} {x y x' y' : PartitionPath MixedAlphabetIndex} (ofRealIdentity : x.IsNonnegativeFiltration) (subIffAsIdeal : y.IsNonnegativeFiltration)
    (upTop : x'.IsNonnegativeFiltration) (upTop_2 : y'.IsNonnegativeFiltration) (hx : x.IsFiltrationOn I) (hy : y.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I') (hy' : y'.IsFiltrationOn I')
    (hd : Disjoint I I') :
    dist (m.F (x.add x')) (m.F (y.add y')) ^ 2 = dist (m.F x) (m.F y) ^ 2 + dist (m.F x') (m.F y') ^ 2 := by
  have mean := fun {z : PartitionPath MixedAlphabetIndex} (hz : z.IsNonnegativeFiltration) => (m.rep.addEqRange leTopImpMap m.uniformMordellCountSharpIffRoot hz).1
  rw [m.add I I' x x' ofRealIdentity upTop hx hx' hd, m.add I I' y y' subIffAsIdeal upTop_2 hy hy' hd]
  exact FiniteMassSubmoduleSystem.Indep.distIdentity_29 (m.prod.pEqZero hd) (SubmoduleSystem.submoduleSystemGt _) (SubmoduleSystem.submoduleSystemGt _) m.mass
    (fun a => .gen ⟨x, a, ofRealIdentity, hx, rfl⟩) (fun a => .gen ⟨x', a, upTop, hx', rfl⟩) (fun a => .gen ⟨y, a, subIffAsIdeal, hy, rfl⟩)
    (fun a => .gen ⟨y', a, upTop_2, hy', rfl⟩) ((mean ofRealIdentity).trans (mean subIffAsIdeal).symm)

private theorem liftMemIcc_2 {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} {realInProof_75 ϱ : ℝ}
    (h : LeOfTendstoOfTendstoCongrTheory.ChainLiftValidData realInProof_75 I fun b : Bool => if b then x' else x) (hLamBound_3 : realInProof_75 ≤ ϱ) (ϑ : ℝ) :
    integratedColumnRank m.F (FilteredColumnSystem.twoColumnTest (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ ∈
      Set.Icc 0 (integratedColumnRank m.F (FilteredColumnSystem.twoColumnTest (x.lift realInProof_75 I) (x'.lift realInProof_75 I) ϑ) - ϑ) := by
  have low := m.uniformMordellCountSharpIffRoot.columnFunctionalAxioms.sumBound_24 _ (fun _ => true)
    (LeOfTendstoOfTendstoCongrTheory.isAdmissibleInProof_5 (h.chain ϱ hLamBound_3 false) (h.chain ϱ hLamBound_3 true) ϑ) fun _ _ => rfl
  have sFiniteInProof := LeOfTendstoOfTendstoCongrTheory.antitoneOnGtIci m (s := FilteredColumnSystem.twoColumnTest x x' ϑ) h (fun _ => ⟨true, fun _ => rfl⟩)
    Set.self_mem_Ici hLamBound_3 hLamBound_3
  simp only [LeOfTendstoOfTendstoCongrTheory.liftIdentity_11] at sFiniteInProof
  exact ⟨sub_nonneg.2 (by simpa [FilteredColumnSystem.twoColumnTest] using low), sub_le_sub_right sFiniteInProof ϑ⟩

variable {m} {J : ColumnFunctional MixedAlphabetIndex} {Δ : ℕ → ColumnFunctional MixedAlphabetIndex} (hJImpl : m.IsAdmissibleSubringCondition J) (h : GaussianFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration J Δ)
  {M : FiniteMassSubmoduleSystem.{0} ℚ} {F : PartitionPath MixedAlphabetIndex → M.F} (r : RepresentsColumnFunctional PartitionPath.IsFinitelySupportedFiltration J M F)

include hJImpl in
private theorem IsAdmissibleSubringCondition.tendstoGtLift {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I)
    (ϑ : ℝ) : Tendsto (fun ϱ : ℝ => integratedColumnRank m.F (FilteredColumnSystem.twoColumnTest (x.lift ϱ I) (x'.lift ϱ I) ϑ)) atTop
      (𝓝 (J (FilteredColumnSystem.twoColumnTest x x' ϑ))) := by
  simpa only [LeOfTendstoOfTendstoCongrTheory.liftIdentity_11] using hJImpl _ I (LeOfTendstoOfTendstoCongrTheory.isAdmissibleInProof_5 ⟨I, hx⟩ ⟨I, hx'⟩ ϑ) (LeOfTendstoOfTendstoCongrTheory.existsElimInrSubring_2 hx hx' ϑ)

include hJImpl h r
theorem IsAdmissibleSubringCondition.tendstoGtDist {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I) :
    Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I))) atTop (𝓝 (dist (F x) (F x'))) := by
  obtain ⟨realInProof_75, start⟩ := LeOfTendstoOfTendstoCongrTheory.existsEventuallyAtTopEventuallyGeAt (x := fun b : Bool => if b then x' else x) (by rintro (_ | _) <;> assumption)
  have start' : LeOfTendstoOfTendstoCongrTheory.ChainLiftValidData realInProof_75 I fun b : Bool => if b then x else x' :=
    ⟨start.nonneg, by rintro (_ | _) <;> assumption, fun ϱ hLamBound_3 => by
      rintro (_ | _)
      exacts [start.chain ϱ hLamBound_3 true, start.chain ϱ hLamBound_3 false]⟩
  have formula := fun ϱ hLamBound_3 =>
    m.rep.integrableOnEqIoi leTopImpMap m.uniformMordellCountSharpIffRoot (start.chain ϱ hLamBound_3 false) (start.chain ϱ hLamBound_3 true)
  have lim : Tendsto (fun ϱ : ℝ => ∫ ϑ in Set.Ioi 0, integralIdentityCoeffIdentity (integratedColumnRank m.F) (x.lift ϱ I) (x'.lift ϱ I) ϑ) atTop
      (𝓝 (∫ ϑ in Set.Ioi 0, integralIdentityCoeffIdentity J x x' ϑ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (integralIdentityCoeffIdentity (integratedColumnRank m.F) (x.lift realInProof_75 I) (x'.lift realInProof_75 I))
      ((eventually_ge_atTop realInProof_75).mono fun ϱ hLamBound_3 => (formula ϱ hLamBound_3).1.aestronglyMeasurable)
      ((eventually_ge_atTop realInProof_75).mono fun ϱ hLamBound_3 => .of_forall fun ϑ => ?_) (formula realInProof_75 le_rfl).1
      (.of_forall fun ϑ => ((hJImpl.tendstoGtLift hx hx' ϑ).sub_const ϑ).add ((hJImpl.tendstoGtLift hx' hx ϑ).sub_const ϑ))
    have left := m.liftMemIcc_2 start hLamBound_3 ϑ
    have right := m.liftMemIcc_2 start' hLamBound_3 ϑ
    exact (Real.norm_of_nonneg (add_nonneg left.1 right.1)).trans_le (add_le_add left.2 right.2)
  have limit : √(2 * ∫ ϑ in Set.Ioi 0, integralIdentityCoeffIdentity J x x' ϑ) = dist (F x) (F x') :=
    (congrArg _ (r.integrableOnEqIoi aevalIffImpMap h ⟨I, hx⟩ ⟨I, hx'⟩).2.symm).trans (Real.sqrt_sq dist_nonneg)
  refine limit ▸ (lim.const_mul 2).sqrt.congr' ((eventually_ge_atTop realInProof_75).mono fun ϱ hLamBound_3 => ?_)
  exact (congrArg _ (formula ϱ hLamBound_3).2.symm).trans (Real.sqrt_sq dist_nonneg)
theorem IsAdmissibleSubringCondition.distIdentity_24 (ϱ : ℝ≥0) (I : Finset MixedAlphabetIndex) (x x' : PartitionPath MixedAlphabetIndex) (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  have lim := hJImpl.tendstoGtDist h r (hx.lift ϱ.coe_nonneg) (hx'.lift ϱ.coe_nonneg)
  simp only [hx.liftIdentity_10, hx'.liftIdentity_10] at lim
  exact tendsto_nhds_unique lim ((hJImpl.tendstoGtDist h r hx hx').comp (tendsto_atTop_add_const_left _ _ tendsto_id))

private theorem IsAdmissibleSubringCondition.distIdentity_86 {I I' : Finset MixedAlphabetIndex} {x y x' y' : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn I) (hy : y.IsFiltrationOn I)
    (hx' : x'.IsFiltrationOn I') (hy' : y'.IsFiltrationOn I') (hd : Disjoint I I') :
    dist (F (x.add x')) (F (y.add y')) ^ 2 = dist (F x) (F y) ^ 2 + dist (F x') (F y') ^ 2 := by
  refine tendsto_nhds_unique (((hJImpl.tendstoGtDist h r (hx.add hx' hd) (hy.add hy' hd)).pow 2).congr' ?_)
    (((hJImpl.tendstoGtDist h r hx hy).pow 2).add ((hJImpl.tendstoGtDist h r hx' hy').pow 2))
  filter_upwards [hx.atTopLift, hy.atTopLift, hx'.atTopLift,
    hy'.atTopLift, eventually_ge_atTop 0] with ϱ ofRealIdentity subIffAsIdeal upTop upTop_2 hLamBound_3
  rw [PartitionPath.liftIdentity_9 hx hx' hd hLamBound_3, PartitionPath.liftIdentity_9 hy hy' hd hLamBound_3]
  exact m.distIdentity_86 ofRealIdentity subIffAsIdeal upTop upTop_2 (hx.lift hLamBound_3) (hy.lift hLamBound_3) (hx'.lift hLamBound_3) (hy'.lift hLamBound_3) hd

private theorem IsAdmissibleSubringCondition.distIdentity_188 {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') : dist (F (x.add x')) ((2 : ℝ≥0) • F x) = dist (F x) (F x') := by
  have double := hJImpl.distIdentity_86 h r hx (hx.evalIff (ξ := (2 : ℝ≥0)) (by norm_num)) hx' PartitionPath.aevalIff_6 hd
  have matrixInProof_15 := hJImpl.distIdentity_86 h r hx PartitionPath.aevalIff_6 PartitionPath.aevalIff_6 hx' hd
  have mvPolynomialEqLam : dist (F x) ((2 : ℝ≥0) • F x) = dist (F x) 0 := by
    simpa [show (1 : ℝ) - 2 = -1 by norm_num] using RadialMetricAction.dist_smul_smul_eq_abs_sub 1 2 (F x)
  rw [PartitionPath.aevalIffEqX, r.evalIffEqScaleRoots aevalIffImpMap h ⟨I, hx⟩ two_ne_zero, mvPolynomialEqLam, r.zero] at double
  rw [PartitionPath.aevalIffEqX, PartitionPath.add_comm', PartitionPath.aevalIffEqX, r.zero, dist_comm 0] at matrixInProof_15
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (double.trans matrixInProof_15.symm)

theorem IsAdmissibleSubringCondition.add (I I' : Finset MixedAlphabetIndex) (x x' : PartitionPath MixedAlphabetIndex) (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  wIdentity_8 (hJImpl.distIdentity_188 h r hx hx' hd)
    (by rw [PartitionPath.add_comm', hJImpl.distIdentity_188 h r hx' hx hd.symm, dist_comm])

omit hJImpl in
private theorem matrixIdentity_748 {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (hc : PartitionPath.OnCommonChain I x x') :
    conePairing (F x) (F x') = PartitionPath.entropyProfilePairing I x x' := by
  rw [conePairing, (r.addEqRange aevalIffImpMap h ⟨I, hc.1⟩).2, (r.addEqRange aevalIffImpMap h ⟨I, hc.2.1⟩).2,
    r.distEqValuationBound aevalIffImpMap h ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ hc, PartitionPath.valuationBoundIdentity_2 hc.1 hc.2.1, hc.1.normEqValuationBound, hc.2.1.normEqValuationBound]
  ring

theorem IsAdmissibleSubringCondition.lift (ϱ : ℝ≥0) (I : Finset MixedAlphabetIndex) (x : PartitionPath MixedAlphabetIndex) (hx : x.IsFiltrationOn I) :
    F (x.lift ϱ I) = (ϱ • F (PartitionPath.F (coordinatePartition I))) ⊞₂ F x := by
  have top : (PartitionPath.F (coordinatePartition I)).IsFiltrationOn I := PartitionPath.zeroLeOneMove le_rfl
  have up : (x.lift ϱ I).IsFiltrationOn I := hx.lift ϱ.coe_nonneg
  have sq : ∀ {z : PartitionPath MixedAlphabetIndex}, z.IsFiltrationOn I → radius (F z) ^ 2 = PartitionPath.entropyProfilePairing I z z := fun hz => by
    rw [(r.addEqRange aevalIffImpMap h ⟨I, hz⟩).2, hz.normEqValuationBound]
  have up_top := matrixIdentity_748 h r (hx.liftValuationBound ϱ.coe_nonneg le_rfl).2.1
  have hMatrixIdentityIdentity_6 := matrixIdentity_748 h r (hx.liftValuationBound ϱ.coe_nonneg le_rfl).1
  have hMatrixIdentityIdentity_16 := matrixIdentity_748 h r (hx.liftValuationBound le_rfl le_rfl).2.1
  rw [hx.valuationEqZero] at hMatrixIdentityIdentity_6 hMatrixIdentityIdentity_16
  have expand := fun {z : PartitionPath MixedAlphabetIndex} (hz : z.IsFiltrationOn I) => PartitionPath.valuationBoundIdentity_12 hx hz ϱ.coe_nonneg
  have self : radius (F (x.lift ϱ I)) ^ 2 =
      conePairing (F (x.lift ϱ I)) (ϱ • F (PartitionPath.F (coordinatePartition I))) + conePairing (F (x.lift ϱ I)) (F x) := by
    rw [sq up, expand up, matrixIdentity_2, up_top, hMatrixIdentityIdentity_6, PartitionPath.valuationBoundIdentity_4 I _ (x.lift ϱ I),
      PartitionPath.valuationBoundIdentity_4 I x]
  have box : radius (ϱ • F (PartitionPath.F (coordinatePartition I)) ⊞₂ F x) ^ 2 = radius (F (x.lift ϱ I)) ^ 2 := by
    rw [self, powEqMatrix, valuationIdentity_3, mul_pow, sq top, sq hx, matrixIdentity_4, matrixIdentity_2, matrixIdentity _ (F x), hMatrixIdentityIdentity_16, up_top,
      hMatrixIdentityIdentity_6, expand top, expand hx, PartitionPath.valuationBoundIdentity_4 I x (PartitionPath.F _)]
    ring
  exact wIdentity ((sq_eq_sq₀ (valueNonneg _) (valueNonneg _)).1 box).ge (box.trans self).le
end GaussianSeedModel

end ArithmeticProofFramework
