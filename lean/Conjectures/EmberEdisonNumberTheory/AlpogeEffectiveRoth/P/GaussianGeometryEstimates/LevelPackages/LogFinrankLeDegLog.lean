import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.DegLogLeMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.SubmoduleCondition

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

private theorem oneBound_281 (A : ArithmeticGaussianGeometry) (q : Nat.Primes) (T : A.M.Sub Unit) :
    radius (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment ≤ 1 := by
  have hm := (A.pl q).totalRank_eq_one
  refine (L2Filtration.rBound_2 hm (L2Filtration.ofLatticeElement T)).trans ((sq_le_one_iff₀ (valueNonneg _)).1 ?_)
  exact (L2Filtration.powIdentity_5 T).trans_le ((L2Filtration.leTopOrdNonnegLe T).trans_eq hm)

private theorem degLogBound {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {q : Nat.Primes} {p : A.X q}
    (hp : (A.pl q).integralIdentity p = 0) {T T' : A.M.Sub Unit} (hdegImpl : d.deg T' = d.deg T) :
    PrimesStepTheory.degLog d q p T - Real.log (q : ℕ) * (√(RealValuedLattice.rankDistance T T') * dist p L2Point.o) ≤
        PrimesStepTheory.degLog d q p T' := by
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 ((PrimesStepTheory.sumCongrMatrixBound.lipschitz A d q p p hp
      hp).2.2.1 T T')).2
    (Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le))
  rw [mul_sub] at hb
  simp only [PrimesStepTheory.degLog, hdegImpl]
  linarith

private theorem logLeMul_7 {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {K : LevelLevelData d n}
    (h : K.AddBoundPowBoundLevelLamLevelData) {q : Nat.Primes} {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.levelLam * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.logFinrank_3 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rwa [div_pow, one_pow, ← pow_mul]
  have differentiableOnEqExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hQ := (h.powStrictBound_3 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.levelLam * K.J) :=
        mul_le_mul hs hr (mul_nonneg differentiableOnEqExp hr0) (by positivity)
    _ = K.logFinrank_3 7 * K.J := by
        rw [K.logFinrankEqLevelLam, show (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q :     ℝ) ^ 7 by ring]
        field_simp

private theorem powBoundInProof_1890 {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι] {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    {a : DepPrimesMatrixDepData K dep τ} (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) {T T' : A.M.Sub Unit}
    {U : primesSubmodule A n (matrixInProof_2 dep)} (hT : a.HasFDerivAtFderivCondition T U (1 / (K.Q : ℝ) ^ 32) 3)
    (hT' : a.HasFDerivAtFderivCondition T' U (1 / (K.Q : ℝ) ^ 32) 3) : RealValuedLattice.rankDistance T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := h.powBoundInProof_56 (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have relIndexInProof_2 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (h.powStrictBound_3 32) (h.powBoundInProof_81 (by norm_num))
  have hPowBound_74 := h.powBoundInProof_113 zero_le_one (i := 30) (j := 32) (by norm_num)
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := by positivity
  linarith [hT.powBoundInProof_464 h hs hT' hc]

namespace DepPrimesMatrixDepData.IterateClass
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}
  (V : a.IterateClass)

theorem degLogLeLogFinrank (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (z : ι → ℤ)
    (x : submoduleInProof_6 (G.DepTightData dep (ι → ℤ))) (hz : a.NatAbsMinCondition z) (hx : x.ForAllDataInProof a.DepConditionCondition_24)
    (hw : subalgebraMvPolynomial_2 x ≤ K.Q) : a.degLog z (x.eval V.subInProof_29) ≤ K.logFinrank_3 2 * K.J := by
  obtain ⟨injectiveWord, hdegImpl, hLevelFrame⟩ := V.evalLeLevel h hs x hx hw
  set T := x.eval V.subInProof_29
  set g := a.move z
  set y : A.M.F := ((1 : ℕ) : ℝ≥0) • L2Filtration.ofLatticeElement T
  have hy : K.ArithmeticHyperbolicCondition_9 y := (LevelLevelData.valuePosPrimeGe h 1 injectiveWord hdegImpl h.matrixZModEqPow
    ((LevelLevelData.aevalIffZeroMul h).mono h zero_le_one)).1
  have hsh : DependsOnRenamingTheory.NatDegreeBoundedDegreeCondition_2 K.level a.frame (g⁻¹ • y) (1 / (K.Q : ℝ) ^ 15) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    refine locZModFinrankIdentity K.level a.hElimGt.1 (a.imageIdentity_2 z hz) ?_
    refine DependsOnRenamingTheory.submoduleCondition_9 maxConditionCardCondition K.level a.frame y _ _ _ _ _ _ (hLevelFrame 1)
      (by norm_num) (by linarith [h.arithmeticOrder.1]) ?_
    exact mul_le_mul_of_nonneg_right (h.powBoundInProof_81 (by norm_num)) h.valueNonneg_10
  have htop := a.top _ _ (hy.smul h g⁻¹) (by positivity) hsh
  have hΛ : (A.pl a.q).integralIdentity (g • a.Λ) = 0 := (A.integralIdentityIdentity_3 a.q g a.Λ).1.trans a.integralIdentity
  have hSpanGtWithLp := (PrimesStepTheory.sumCongrMatrixBound.evalIdentity_25 A d a.q g a.Λ).2.2.1 _ (hy.smul h g⁻¹).1
  rw [show A.toGaussianGeometry.actFiltration g (g⁻¹ • y) = y from smul_inv_smul g y,
    (PrimesStepTheory.sumCongrMatrixBound.succBoxMem A d a.q _ hΛ).1] at hSpanGtWithLp
  have hn : radius (g⁻¹ • y).shiftByNegFirstMoment ≤ 1 := by
    rw [LevelLevelData.levelEq_2 g⁻¹ hy.1, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3]
    simpa using oneBound_281 A a.q T
  have hJImpl := h.valuePos_3
  have e₁ : K.logFinrank_3 10 * K.J * radius (g⁻¹ • y).shiftByNegFirstMoment ≤ K.logFinrank_3 10 * K.J :=
    mul_le_of_le_one_right (mul_pos (h.logFinrankPos 10) hJImpl).le hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.levelLam * K.J * (1 / (K.Q : ℝ) ^ 15) = K.logFinrank_3 4 * K.J := by
    have := (h.powStrictBound_3 4).ne'
    rw [K.logFinrankEqLevelLam, show (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 11 * (K.Q : ℝ) ^ 4 by ring]
    field_simp
  have e₃ : K.logFinrank_3 10 + K.logFinrank_3 4 + K.logFinrank_3 40 ≤ K.logFinrank_3 2 := by
    linarith [h.logFinrankBound_2 (i := 4) (j := 10) (by norm_num),
      h.logFinrankBound_2 (i := 4) (j := 40) (by norm_num),
      h.logFinrankBound (i := 2) (j := 4) (by norm_num), h.logFinrankPos 4]
  have e₄ := mul_le_mul_of_nonneg_right e₃ hJImpl.le
  simp only [Nat.cast_one, NNReal.coe_one, one_mul] at hSpanGtWithLp
  change PrimesStepTheory.degLog d a.q (g • a.Λ) T ≤ _
  linarith

theorem logFinrankLeDegLog (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ)
    (z : ι → ℤ) (x : G.DepTightData dep (ι → ℤ)) (hz : a.NatAbsMinCondition z) (hx : a.DepConditionCondition_24 x)
    (hcaseImpl : x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ ExpCondition_19 K a.q a.naturalInProof_13 x.y)) :
    -(K.logFinrank_3 2 * K.J) ≤ a.degLog z (V.subInProof_29 x) := by
  obtain ⟨hxa, hW⟩ := hx
  set T₀ := (V.rep x.s x.t).step (V.level x.s x.t x.β)
  have depCondition_7 : -(K.logFinrank_3 4 * K.J) ≤ PrimesStepTheory.degLog d a.q a.Λ T₀ := V.hLe_43 _ _ _
      hW.1
  have hadm0 : a.NatAbsMinCondition 0 := fun l => by
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have honeImpl : ∀ T, PrimesStepTheory.subInProof_99 A (a.move 0) T = T := fun T => by
    rw [a.aevalIffIdentity_2]
    exact A.act.one Unit T
  have htrImpl := V.repStep h hs
  have hT0Impl := htrImpl (a.move 0) 0 x.s x.t (V.level x.s x.t x.β) hW (a.imageIdentity_2 0 hadm0)
  simp only [honeImpl] at hT0Impl
  have hinv : ∀ g : subgroupEquiv, PrimesStepTheory.degLog d a.q (g • a.Λ) (PrimesStepTheory.subInProof_99 A g T₀) =
      PrimesStepTheory.degLog d a.q a.Λ T₀ :=
    fun g => (PrimesStepTheory.sumCongrMatrixBound.evalIdentity_25 A d a.q g a.Λ).2.1 T₀ hT0Impl.1.1
  have hdegImpl : ∀ g : subgroupEquiv, d.deg (PrimesStepTheory.subInProof_99 A g T₀) = d.deg T₀ :=
      fun g => d.act g T₀ hT0Impl.1.1
  have hJImpl := h.valuePos_3
  have hsum : K.logFinrank_3 4 + K.logFinrank_3 7 + K.logFinrank_3 10 ≤ K.logFinrank_3 2 := by
    linarith [h.logFinrankBound_2 (i := 4) (j := 7) (by norm_num),
      h.logFinrankBound_2 (i := 4) (j := 10) (by norm_num),
      h.logFinrankBound (i := 2) (j := 4) (by norm_num), h.logFinrankPos 4]
  have hMulLeMulOfNonnegRightIdentity_33 := mul_le_mul_of_nonneg_right hsum hJImpl.le
  have h7 := mul_pos (h.logFinrankPos 7) hJImpl
  have h10Impl := mul_pos (h.logFinrankPos 10) hJImpl
  change -(K.logFinrank_3 2 * K.J) ≤ PrimesStepTheory.degLog d a.q (a.move z • a.Λ)
      (PrimesStepTheory.subInProof_99 A (a.move x.y) T₀)
  rcases hcaseImpl with hy | ⟨hy, hst⟩ | ⟨hz0Impl, hsmImpl⟩
  · rw [hy, hinv]
    linarith
  · rw [hy, honeImpl]
    have hd := powBoundInProof_1890 h hs ((htrImpl (a.move z) z x.s x.t (V.level x.s x.t x.β) hW
      (a.imageIdentity_2 z hz)).2 hst) (hT0Impl.2 hst)
    have hc := degLogBound d ((A.integralIdentityIdentity_3 a.q (a.move z) a.Λ).1.trans a.integralIdentity)
      (hdegImpl (a.move z)).symm
    rw [hinv] at hc
    have hdist : dist (a.move z • a.Λ) L2Point.o = dist a.Λ L2Point.o := by
      calc dist (a.move z • a.Λ) L2Point.o
          = dist (a.move z • a.Λ) (a.move z • (L2Point.o : A.X a.q)) := by
            rw [(A.integralIdentityIdentity_3 a.q (a.move z) L2Point.o).2]
        _ = dist a.Λ L2Point.o := dist_smul _ _ _
    have hm := logLeMul_7 h hd (r := dist (a.move z • a.Λ) L2Point.o) dist_nonneg
      (by rw [hdist]; exact a.evalBoundInProof)
    linarith
  · rw [hz0Impl, a.aevalIffIdentity_2, one_smul]
    obtain ⟨g, hSmall_11, hoff⟩ := a.small x.y hsmImpl
    have hd := powBoundInProof_1890 h hs (htrImpl g x.y x.s x.t (V.level x.s x.t x.β) hW hoff).1
      (htrImpl (a.move x.y) x.y x.s x.t (V.level x.s x.t x.β) hW (a.imageIdentity_2 x.y hxa)).1
    have hc := degLogBound d a.integralIdentity ((hdegImpl (a.move x.y)).trans (hdegImpl g).symm)
    have hm := logLeMul_7 h hd (r := dist a.Λ L2Point.o) dist_nonneg a.evalBoundInProof
    have homogeneousComponentMemMove := (abs_le.1 ((PrimesStepTheory.sumCongrMatrixBound.lipschitz A d a.q a.Λ (g • a.Λ) a.integralIdentity
      ((A.integralIdentityIdentity_3 a.q g a.Λ).1.trans a.integralIdentity)).1 (PrimesStepTheory.subInProof_99 A g T₀))).1
    rw [hinv, dist_comm] at homogeneousComponentMemMove
    linarith

end DepPrimesMatrixDepData.IterateClass

end ExplicitBounds.PrimeLevels
