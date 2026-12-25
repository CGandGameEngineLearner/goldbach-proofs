module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.BinaryGaussianModel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.DensLeOneAbsLeMaxAbsAbsTheory
universe u

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I : Finset N} {x : PartitionPath N}

private theorem valueNonneg_43 (I : Finset N) (Y : SamplePartition N) : 0 ≤ partitionEntropy I Y :=
  Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) (by exact_mod_cast Finset.dens_le_one))

private theorem valueNonneg_53 (I : Finset N) (x : PartitionPath N) : 0 ≤ PartitionPath.entropyProfilePairing I x x :=
  intervalIntegral.integral_nonneg (valueNonneg_43 _ _) fun _ _ => mul_self_nonneg _

omit [DecidableEq N] in
private theorem leTotalImp (h : x.IsFiltrationOn I) : PartitionPath.OnCommonChain I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun e => sup_le_sup_right (h.mono e) _) fun e => sup_le_sup_right (h.mono e) _⟩

theorem valueEqZero_158 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {Q : PartitionPath N → Prop} {F : PartitionPath N → M.F}
    (h : HasGaussianChainLaw Q F) (hx : Q x) (hI : x.IsFiltrationOn I) : (F x).firstMoment = 0 := by
  set p := √(PartitionPath.entropyProfilePairing I x x)
  have sq : p ^ 2 = PartitionPath.entropyProfilePairing I x x := Real.sq_sqrt (valueNonneg_53 I x)
  have law : (F x).rankMeasure = (gaussianReal 0 1).map fun z => p * z := L2Filtration.measureExtOfIciEq _ fun a => by
    have corner := h I x x hx hx (leTotalImp hI) p p 0 sq (by rw [← sq, pow_two]) (by simp [sq]) a a
    have distBound_4 : {z : ℝ × ℝ | a ≤ p * z.1 ∧ a ≤ p * z.1 + 0 * z.2} = {z | a ≤ p * z} ×ˢ Set.univ := by
      ext
      simp
    rw [inf_idem, bivariateGaussianTail, distBound_4, measureReal_prod_prod, probReal_univ, mul_one] at corner
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, FiniteMassSubmoduleSystem.subCardEq, corner]
    rfl
  rw [L2Filtration.firstMoment, law, integral_map (by fun_prop) (by fun_prop), integral_const_mul, integral_id_gaussianReal, mul_zero]

end ArithmeticProofFramework.FlatRealization.DensLeOneAbsLeMaxAbsAbsTheory
