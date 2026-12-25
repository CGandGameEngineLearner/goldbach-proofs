import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LevelDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.EvalGt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.IndependenceAndRenaming.LogLeLevel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.DegIdentityTopIdentityGt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.GaussianGeometry
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

open scoped NNReal BigOperators
noncomputable section

set_option maxRecDepth 100000
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

private theorem arithmeticEq_10 {F' : Type} [Field F'] (B : GaussianGeometry F') (g : subgroupEquiv)
    {S : B.M.Sub Unit} (hS : (B.act.hom g).app Unit S = S) : B.actFiltration g (L2Filtration.ofLatticeElement S) = L2Filtration.ofLatticeElement S := by
  refine L2Filtration.ext (funext fun c => ?_)
  rw [GaussianGeometry.stepEqAct, L2Filtration.stepEqBot_2]
  split_ifs
  · simp
  · exact hS
  · simp

private theorem powBoundInProof_1641 {q w : ℝ} (hq : 2 ≤ q) (hw : w ≤ q) :
    w * (1 / q ^ 32 + 1 / q ^ 60) ≤ (1 / q ^ 15) ^ 2 := by
  have hq₀ : 0 < q := by linarith
  have h₁ : 1 / q ^ 60 ≤ 1 / q ^ 32 :=
    one_div_pow_le_one_div_pow_of_le (by linarith) (by norm_num)
  have h₂ : q * (2 / q ^ 32) = 2 / q ^ 31 := by field_simp
  have h₃ : (1 / q ^ 15) ^ 2 = q / q ^ 31 := by field_simp
  calc w * (1 / q ^ 32 + 1 / q ^ 60) ≤ q * (2 / q ^ 32) :=
        mul_le_mul hw (by linarith [show 2 / q ^ 32 = 1 / q ^ 32 + 1 / q ^ 32 by ring])
          (by positivity) hq₀.le
    _ ≤ (1 / q ^ 15) ^ 2 := by
        rw [h₂, h₃]
        gcongr

private theorem addIdentityNegAddRevEq_2 {L : Type*} [CompleteRankLattice L] (u v : L2Filtration L) :
    u.shiftByNegFirstMoment ⊞₂ v.shiftByNegFirstMoment = (u ⊞₂ v).shiftByNegFirstMoment := by
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq, L2Filtration.natAbsIdentity_2,
    RadialMetricAction.boxMidIdentityEq, L2Filtration.natAbsIdentity, L2Filtration.addIdentity, neg_add_rev]

private theorem addBound_684 {A : ArithmeticGaussianGeometry} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    radius (y ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T).shiftByNegFirstMoment ≤ radius y.shiftByNegFirstMoment + k := by
  have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.mass
  have h₁ : radius (L2Filtration.ofLatticeElement T) ≤ 1 := by
    have h₂ := (L2Filtration.leTopOrdNonnegLe T).trans_eq hm
    rw [← L2Filtration.powIdentity_5] at h₂
    nlinarith [valueNonneg (L2Filtration.ofLatticeElement T)]
  have h₃ := (L2Filtration.rBound_2 hm (L2Filtration.ofLatticeElement T)).trans h₁
  rw [← addIdentityNegAddRevEq_2, L2Filtration.eqOrNeFieldSimpEq]
  have h₄ : radius (y.shiftByNegFirstMoment ⊞₂ (k : ℝ≥0) • (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment) ≤
      radius y.shiftByNegFirstMoment + radius ((k : ℝ≥0) • (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment) := by
    simpa [RadialMetricAction.radius] using RadialMetricAction.distBound y.shiftByNegFirstMoment ((k : ℝ≥0) • (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment) 0 0
  rw [valuationIdentity_3, NNReal.coe_natCast] at h₄
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

namespace DepPrimesMatrixDepData.IterateClass
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}
  (V : a.IterateClass)

private theorem lamLeMul (h : K.AddBoundPowBoundLevelLamLevelData) (k casesZero ny : ℝ) (hk₁ : K.logFinrank_3 4 ≤ k)
    (hk₂ : k ≤ 2 * K.logFinrank_3 4) (hnx : casesZero ≤ K.Q * K.levelLam) (hny : ny ≤ casesZero + k) :
    K.logFinrank_3 10 * ny +
        (K.Q : ℝ) ^ 11 * K.levelLam * (K.logFinrank_3 60 + k / (K.Q : ℝ) ^ 15 + K.level.dimCondition_2)
            +
        K.logFinrank_3 40 + 2 * K.logFinrank_3 9 * K.levelLam + k ^ 2 / 2 +
        K.logFinrank_3 10 * (2 * casesZero + k) + 1 / (K.Q : ℝ) ^ 60 ≤
      k * K.logFinrank_3 3 := by
  have hlev := h.levelLamPos
  have hk₀ : 0 ≤ k := (h.logFinrankPos 4).le.trans hk₁
  have e₁ : (K.Q : ℝ) ^ 11 * K.logFinrank_3 60 = K.logFinrank_3 49 := h.logFinrankIdentity rfl
  have e₂ : (K.Q : ℝ) ^ 11 * K.logFinrank_3 19 = K.logFinrank_3 8 := h.logFinrankIdentity rfl
  have e₃ : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.logFinrank_3 19 := by
    rw [div_le_iff₀ (h.powStrictBound_3 15)]
    have : (K.Q : ℝ) ^ 15 * K.logFinrank_3 19 = K.logFinrank_3 4 := h.logFinrankIdentity rfl
    linarith
  have e₄ : K.levelLam * K.level.dimCondition_2 ≤ K.logFinrank_3 60 := by
    rw [LevelLevelData.logFinrankEqLevelLam, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left h.trace.1 hlev.le
  have f₁ := mul_le_mul_of_nonneg_left e₃ (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.levelLam)
  have f₂ := mul_le_mul_of_nonneg_left e₄ (h.powStrictBound_3 11).le
  have f₃ : (K.Q : ℝ) ^ 11 * K.levelLam * (2 * K.logFinrank_3 19) =
      2 * K.levelLam * K.logFinrank_3 8 := by
    rw [← e₂]; ring
  have f₄ : (K.Q : ℝ) ^ 11 * K.levelLam * (K.logFinrank_3 60 + k / (K.Q : ℝ) ^ 15 +
      K.level.dimCondition_2) =
      K.levelLam * ((K.Q : ℝ) ^ 11 * K.logFinrank_3 60) +
        (K.Q : ℝ) ^ 11 * K.levelLam * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.levelLam * K.level.dimCondition_2) := by ring
  have hRenameIdentityIdentity := (h.logFinrankPos 10).le
  have a₁ := mul_le_mul_of_nonneg_left hny hRenameIdentityIdentity
  have a₂ := mul_le_mul_of_nonneg_left hnx hRenameIdentityIdentity
  have a₃ : K.logFinrank_3 10 * (K.Q * K.levelLam) = K.logFinrank_3 9 * K.levelLam := by
    rw [← h.logFinrankIdentity_4 9]; ring
  have a₄ := mul_le_mul_of_nonneg_left hk₂ hk₀
  have b₁ : 1 / (K.Q : ℝ) ^ 60 ≤ K.logFinrank_3 60 := by
    rw [LevelLevelData.logFinrankEqLevelLam]; gcongr; exact h.oneLeLevelLam
  have c₁ := mul_le_mul_of_nonneg_left (h.logFinrankBound (show 3 < 4 by norm_num)) hk₀
  have c₂ := mul_le_mul_of_nonneg_left (h.logFinrankBound (show 3 < 10 by norm_num)) hk₀
  have c₃ := mul_le_mul_of_nonneg_left (h.logFinrankBound (by norm_num : 8 < 9)) hlev.le
  have c₄ := mul_le_mul_of_nonneg_left (h.logFinrankBound (by norm_num : 7 < 8)) hlev.le
  have diagonalInProof_6 := mul_le_mul_of_nonneg_left (h.logFinrankBound (by norm_num : 7 < 49)) hlev.le
  have c₆ := h.logFinrankBound (show 7 < 40 by norm_num)
  have hComputableGt_3 := h.logFinrankBound (show 7 < 49 by norm_num)
  have hLevel := h.logFinrankBound (show 7 < 60 by norm_num)
  have hMapOfNatIdentity : K.logFinrank_3 7 ≤ K.levelLam * K.logFinrank_3 7 :=
    le_mul_of_one_le_left (h.logFinrankPos 7).le h.oneLeLevelLam
  have p₁ : K.logFinrank_3 4 * K.logFinrank_3 3 = K.logFinrank_3 7 * K.levelLam :=
    K.logFinrankIdentity_3 4 3
  have p₂ := mul_le_mul_of_nonneg_right hk₁ (h.logFinrankPos 3).le
  have hLevelLamEqMulNonneg : 0 ≤ K.levelLam * K.logFinrank_3 7 := mul_nonneg hlev.le (h.logFinrankPos 7).le
  rw [f₄, e₁]
  linarith

theorem evalLeLevel (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (x : submoduleInProof_6 (G.DepTightData dep (ι → ℤ)))
    (hx : x.ForAllDataInProof a.DepConditionCondition_24) (hw : subalgebraMvPolynomial_2 x ≤ K.Q) :
    A.IsStepGenerated (x.eval V.subInProof_29) ∧ -d.deg (x.eval V.subInProof_29) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧
      ∀ N : ℕ, DependsOnRenamingTheory.NatDegreeBoundedDegreeCondition_2 K.level a.frame ((N : ℝ≥0) • L2Filtration.ofLatticeElement (x.eval V.subInProof_29))
        (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ) := by
  have hc : subalgebraMvPolynomial_2 x * (3 + 1) ≤ K.Q ^ 9 := by
    have := h.powBoundInProof_56 (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at this
    nlinarith
  have hc' : ((subalgebraMvPolynomial_2 x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨injectiveWord, hdegImpl, B, hB, hDepGtIdentity⟩ := DepPrimesMatrixDepData.HasFDerivAtFderivCondition.eval h hs V.subInProof_29 V.primesSubmoduleMatrix_2 _ _ x
    (hx.mono fun i hi => (V.levelInProof_8 h hs i hi).1) hc
  have hfix := a.evalGt_22 V.primesSubmoduleMatrix_2 x fun i =>
    a.levelIsExact i.y i.s i.t (V.level i.s i.t i.β)
  refine ⟨injectiveWord, ?_, fun N => ⟨B, hB.trans (by gcongr; exact h.valueNonneg_10), fun P hP logHeightInProof_8 E hE => ?_⟩⟩
  · nlinarith [h.valuePos_12]
  obtain ⟨realInProof_31, hd⟩ := hDepGtIdentity P hP logHeightInProof_8
  refine ⟨(N : ℝ≥0) • L2Filtration.ofLatticeElement (x.eval fun i => V.primesSubmoduleMatrix_2 i P E), fun g hg => ?_, ?_⟩
  · change (A.res P).actFiltration g _ = _
    rw [GaussianGeometry.subgroupEquivNatAbsEq, arithmeticEq_10 _ g (hfix P hP realInProof_31 E hE.1 g hg)]
  · rw [ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity, ArithmeticGaussianGeometry.resEqRed_2, NNReal.coe_natCast, div_eq_mul_one_div]
    gcongr
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [L2Filtration.InfEqLeftStepTheory.distIdentity_19]
    exact (hd E hE).trans (powBoundInProof_1641 (by linarith [h.starPosAddBoundLe])
      (by exact_mod_cast hw))

theorem degLogLeMatrix (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (ω : ι → ℝ≥0)
    (p : A.X a.q) (x : submoduleInProof_6 (G.DepTightData dep (ι → ℤ))) (hω : ∀ l, ω l ≤ 1) (hp : (A.pl a.q).integralIdentity p = 0)
    (logInProof_154 : LevelConditionDepCondition K a.q a.Λ a.frame ω p) (hx : x.ForAllDataInProof a.DepConditionCondition_24) (hw : subalgebraMvPolynomial_2 x ≤ K.Q) :
    PrimesStepTheory.degLog d a.q p (x.eval V.subInProof_29) ≤
      K.J * conePairing (L2Filtration.ofLatticeElement (x.eval V.subInProof_29)).shiftByNegFirstMoment (V.rep 0 fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)).shiftByNegFirstMoment +
        K.logFinrank_3 3 * K.J := by
  obtain ⟨-, hrp, -, hnx, hDx⟩ := V.rep_spec 0 (fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.repInProof_3 0 (fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β))
  generalize V.rep 0 (fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) = y at hrp hnx hDx hfin ⊢
  obtain ⟨hPointSubmoduleBound, hNatDegreeIdentity_2, hLam_21⟩ := V.evalLeLevel h hs x hx hw
  generalize x.eval V.subInProof_29 = T at hPointSubmoduleBound hNatDegreeIdentity_2 hLam_21 ⊢
  obtain ⟨hk₁, hk₂, hk₀, sqrtInProof_22⟩ := h.logFinrankBound_3
  generalize ⌈K.logFinrank_3 4⌉₊ = k at hk₁ hk₂ hk₀ sqrtInProof_22
  have hQ : 1 ≤ K.Q ^ 10 := h.oneLePow_3 10
  have hlowImpl : K.level.NumberFieldLogHeightCondition_3 y := (hrp.1.monoMulLeMulRight h hQ).low h
  have hind := LevelLevelData.valuePosPrimeGe h k hPointSubmoduleBound hNatDegreeIdentity_2 sqrtInProof_22 hrp.1
  have hLevelEqLow : K.level.NumberFieldLogHeightCondition_3 ((k : ℝ≥0) • L2Filtration.ofLatticeElement T) := hind.1.low h
  obtain ⟨hdist, hb⟩ := logInProof_154 y (hrp.mono h (h.logFinrankBound_2 (by norm_num)) (by norm_num) hQ)
  obtain ⟨-, -, -, -, -, -, -, -, -, shiftInProof_6, -, -, primesCondition_5, -⟩ :=
    DependsOnRenamingTheory.lawLocSubMass submoduleConditionLocMeasure maxConditionCardCondition SubalgebraDifferentiableOnCondition.leRflHyPrimes
  have hπ : 0 ≤ K.π := h.arithmeticOrder.1.le
  have hμ := h.valueNonneg_10
  have hLevelIdentity_2 := primesCondition_5 K.level a.frame y _ _ _ (K.logFinrank_3 60) (10 * K.π) K.μ (hrp.levelInProof h) le_rfl
    (by push_cast; linarith) (by simp)
  have hLevelIdentity_3 := primesCondition_5 K.level a.frame _ _ _ _ (k / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (hLam_21 k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.level.rootAck_2 ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (h.powBoundInProof_37 (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (h.powBoundInProof_51 9) hμ
    linarith [h.lamBinEntropy_2.2.1]
  have hsh := primesCondition_5 K.level a.frame _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (shiftInProof_6 K.level a.frame y _ _ _ _ _ _ hLevelIdentity_2 hLevelIdentity_3 hlowImpl hLevelEqLow) le_rfl le_rfl hm
  have htop := a.top _ _ hind.2
    (add_nonneg (add_nonneg (h.logFinrankPos 60).le (by positivity)) (Real.sqrt_nonneg _)) hsh
  have hValueEqZero_15 : k ≤ K.level.dimCondition :=
    sqrtInProof_22.trans ((Nat.le_mul_of_pos_left _ (h.oneLePow_3 60)).trans h.low.1)
  have hubImpl := degLogLeLog d K.level.finrankFinrankPos_2.box K.level.hOneLeDimCondition hValueEqZero_15 hfin hlowImpl.2.1
      hPointSubmoduleBound a.integralIdentity hp
    h.valuePos_3.le (h.logFinrankPos 10).le hdist (hb y) htop hDx
  have hC : K.level.rootAck * (K.level.dimCondition : ℝ) * Real.log (2 * K.level.dimCondition) ≤
      K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR : (1 : ℝ) ≤ K.level.dimCondition := by exact_mod_cast K.level.hOneLeDimCondition
    have differentiableOnEqExp : Real.log (2 * K.level.dimCondition) ≤ 2 * K.level.dimCondition :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.level.rootAck * (K.level.dimCondition : ℝ) * Real.log (2 * K.level.dimCondition)
        ≤ K.level.rootAck * K.level.dimCondition * (2 * K.level.dimCondition) :=
          mul_le_mul_of_nonneg_left differentiableOnEqExp (mul_nonneg K.level.finrankFinrankPos_2.nonneg (by linarith))
      _ = 2 * K.level.rootAck * (K.level.dimCondition : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.powLeAdd
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (lamLeMul h k _ _ hk₁ hk₂ hnx
    (addBound_684 y T k)) h.valuePos_3.le
  have htrImpl : √(8 * (K.level.dimCondition : ℝ) * K.level.η) = K.level.dimCondition_2 := rfl
  rw [htrImpl] at hubImpl
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hk₀ : (0 : ℝ) < k)
  linarith

end DepPrimesMatrixDepData.IterateClass

end ExplicitBounds.PrimeLevels
