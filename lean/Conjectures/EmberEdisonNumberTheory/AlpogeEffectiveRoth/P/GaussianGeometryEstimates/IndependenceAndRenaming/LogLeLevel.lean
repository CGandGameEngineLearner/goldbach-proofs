import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.NumFactorialBoundRootAckLevelData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.IndependenceAndRenaming.StepCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.SupIdentityBoxEq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InlBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SchemeSetting
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.CompStep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.SumCongrMatrixBound

open scoped NNReal
noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

private theorem addIdentityNegAddRevEq {L : Type*} [CompleteRankLattice L] (u v : L2Filtration L) : u.shiftByNegFirstMoment ⊞₂ v.shiftByNegFirstMoment = (u ⊞₂ v).shiftByNegFirstMoment := by
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq, L2Filtration.natAbsIdentity_2,
    RadialMetricAction.boxMidIdentityEq, L2Filtration.natAbsIdentity, L2Filtration.addIdentity, neg_add_rev]

private theorem powBoundInProof_301 {a v e s k δ : ℝ} (a0 : 0 ≤ a) (e0 : 0 ≤ e)
    (e1 : e ≤ 1) (mvPolynomialInProof : 0 ≤ k) (δ0 : 0 ≤ δ) (hv2Impl : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s))
    (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have hvImpl : v ≤ a + k * e := by nlinarith [mul_nonneg mvPolynomialInProof e0, mul_le_mul_of_nonneg_left hcs mvPolynomialInProof]
  have castHomIdentity : k * e ≤ k := mul_le_of_le_one_right mvPolynomialInProof e1
  have he2Impl : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have hOneLeMul_7 : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem degLogLeLog {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {C J δ X Y : ℝ} {q : Nat.Primes}
    {Λ p : A.X q} {x : A.M.F} {T : A.M.Sub Unit} {R k : ℕ} (hC : d.LogPrimesLogCondition C) (hR : 1 ≤ R)
    (hk : k ≤ R) (hx : A.IsFiniteStepGenerated x) (hxR : BinaryForms.IsIntegerStepWithin x R) (hT : A.IsStepGenerated T)
    (hΛ : (A.pl q).integralIdentity Λ = 0) (hp : (A.pl q).integralIdentity p = 0) (hJImpl : 0 ≤ J) (hδ : 0 ≤ δ)
    (hdist : Real.log (q : ℕ) * dist p Λ ≤ J * (radius x.shiftByNegFirstMoment + δ))
    (logInProof_154 : Real.log (q : ℕ) * (A.pl q).b x Λ + J * conePairing x.shiftByNegFirstMoment x.shiftByNegFirstMoment - δ * J * radius x.shiftByNegFirstMoment ≤
      Real.log (q : ℕ) * (A.pl q).b x p)
    (hX : -PrimesStepTheory.logInProof_34 d q Λ (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T) ≤ X) (hY :
        PrimesStepTheory.logInProof_34 d q Λ x ≤ Y) :
    k * PrimesStepTheory.degLog d q p T ≤ X + Y + C * R * Real.log (2 * R) +
      J * (k * conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment + (k : ℝ) ^ 2 / 2 + δ * (2 * radius x.shiftByNegFirstMoment + k)) := by
  rw [matrixEqPow] at logInProof_154
  set V := x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T
  have hIR : BinaryForms.IsIntegerStepWithin ((k : ℝ≥0) • L2Filtration.ofLatticeElement T) R :=
    ((Ultralimits.InfLeSupIsModularLatticeTheory.ceilNonposCastOne T).smul k).mono (by simpa using hk)
  have prodMulDistribHprod := (PrimesStepTheory.sumCongrMatrixBound.succBoxMem A d q p hp).2 C x _ R hC hR hx ((ArithmeticGaussianGeometry.IsFiniteStepGenerated.adjoinEqTop
      hT).smul _) hxR hIR
  rw [(PrimesStepTheory.sumCongrMatrixBound.succBoxMem A d q p hp).1 T (k : ℝ≥0), NNReal.coe_natCast] at prodMulDistribHprod
  have hlip := (abs_le.1 ((PrimesStepTheory.sumCongrMatrixBound.lipschitz A d q p Λ hp hΛ).2.1 V)).1
  have hxp : PrimesStepTheory.logInProof_34 d q p x = PrimesStepTheory.logInProof_34 d q Λ x + Real.log q * ((A.pl
      q).b x Λ - (A.pl q).b x p) := by
    unfold PrimesStepTheory.logInProof_34; ring
  have e1 : radius (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment ≤ 1 := by
    simpa using FromColsSubTheory.rBound_2 (Ultralimits.InfLeSupIsModularLatticeTheory.ceilNonposCastOne (M := A.M) T)
  have hv2Impl : radius V.shiftByNegFirstMoment ^ 2 = radius x.shiftByNegFirstMoment ^ 2 + (k : ℝ) ^ 2 * radius (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment ^ 2 +
      2 * ((k : ℝ) * conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment) := by
    rw [← addIdentityNegAddRevEq, L2Filtration.eqOrNeFieldSimpEq, powEqMatrix, valuationIdentity_3, matrixIdentity_2, matrixIdentity x.shiftByNegFirstMoment,
      NNReal.coe_natCast, mul_pow]
  have hcs : conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment ≤ radius (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment * radius x.shiftByNegFirstMoment :=
    (le_abs_self _).trans (matrixLeMul _ _)
  have key := mul_le_mul_of_nonneg_left (powBoundInProof_301 (valueNonneg _)
    (valueNonneg _) e1 (Nat.cast_nonneg k) hδ hv2Impl hcs) hJImpl
  have hRangeNotMem := mul_le_mul_of_nonneg_left hdist (valueNonneg V.shiftByNegFirstMoment)
  linarith

private theorem explicitBoundsEq_5 {A : ArithmeticGaussianGeometry} (g : subgroupEquiv) (T : A.M.Sub Unit) :
    A.toGaussianGeometry.actFiltration g (L2Filtration.ofLatticeElement T) = L2Filtration.ofLatticeElement (PrimesStepTheory.subInProof_99 A g T) := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [A.toGaussianGeometry.stepEqAct]
  simp only [L2Filtration.stepEqBot_2]
  split_ifs <;> simp [PrimesStepTheory.subInProof_99]

private theorem natAbsEq_2 {A : ArithmeticGaussianGeometry} (g : subgroupEquiv) (y : A.M.F) :
    A.toGaussianGeometry.actFiltration g y.shiftByNegFirstMoment = (A.toGaussianGeometry.actFiltration g y).shiftByNegFirstMoment := by
  change A.toGaussianGeometry.actFiltration g (y.shift (-y.firstMoment)) =
    (A.toGaussianGeometry.actFiltration g y).shift (-(A.toGaussianGeometry.actFiltration g y).firstMoment)
  rw [A.toGaussianGeometry.natAbsIdentity_3, A.toGaussianGeometry.subgroupEquivMatrixEq]

private theorem sIdentity_38 {A : ArithmeticGaussianGeometry} (g : subgroupEquiv) (S : A.M.Sub Unit) :
    PrimesStepTheory.subInProof_99 A g (PrimesStepTheory.subInProof_99 A g⁻¹ S) = S := by
  simp only [PrimesStepTheory.subInProof_99]
  rw [← A.act.mul g g⁻¹ Unit S, mul_inv_cancel, A.act.one]

theorem logLeLevel {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {J c toFunFinsupp eL eg : ℝ} {q : Nat.Primes}
    {Λ p : A.X q} {g : subgroupEquiv} {x x' : A.M.F} {S K : A.M.Sub Unit} (hS : A.IsStepGenerated S) (hK : A.IsStepGenerated K)
    (hp : (A.pl q).integralIdentity p = 0) (hJImpl : 0 ≤ J) (hSK : (S ⊔ K) ⊓ x.step c ≤ K) (hSLeStep : S ≤ x'.step 0)
    (hU : ∀ T, T = S ⊔ K ∨ T = S ⊓ K → PrimesStepTheory.degLog d q p T ≤ J * conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment
        + toFunFinsupp)
    (hL : ∀ T, PrimesStepTheory.degLog d q Λ T + J * conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment - eL ≤
        PrimesStepTheory.degLog d q p T)
    (hg : Real.log (q : ℕ) * dist (g • p) p ≤ eg) :
    PrimesStepTheory.logInProof_60 A q S K ≤ J * c * RealValuedLattice.rel S K - PrimesStepTheory.degLog d q (g • Λ) S -
        PrimesStepTheory.degLog d q Λ K + 4 + 2 * toFunFinsupp +
      2 * eL + eg + J * (dist (g • x) x + 2 * dist x x') := by
  have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.mass
  have extInProof_4 := sIdentity_38 g S
  have hS' : A.IsStepGenerated (PrimesStepTheory.subInProof_99 A g⁻¹ S) := hS.arithmeticActionImpl g⁻¹
  have hsup := (PrimesStepTheory.sumCongrMatrixBound.primesInProof_12 A d q p S K hS hK).2
  have hEvalIdentityIdentity_3 := (PrimesStepTheory.sumCongrMatrixBound.evalIdentity_25 A d q g p).2.1 _ hS'
  have hEvalIdentityIdentity_2 := (PrimesStepTheory.sumCongrMatrixBound.evalIdentity_25 A d q g Λ).2.1 _ hS'
  rw [extInProof_4] at hEvalIdentityIdentity_3 hEvalIdentityIdentity_2
  have hgp : (A.pl q).integralIdentity (g • p) = 0 := by rw [(A.integralIdentityIdentity_3 q g p).1]; exact hp
  have t2 := (abs_le.1 ((PrimesStepTheory.sumCongrMatrixBound.lipschitz A d q (g • p) p hgp hp).1 S)).2
  have e1 (T : A.M.Sub Unit) : conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment = conePairing (L2Filtration.ofLatticeElement T) x - val T * x.firstMoment := by
    rw [L2Filtration.matrixIdentity_23 hm, L2Filtration.matrixIdentityEq]
  have eSImpl : conePairing (L2Filtration.ofLatticeElement (PrimesStepTheory.subInProof_99 A g⁻¹ S)).shiftByNegFirstMoment x.shiftByNegFirstMoment = conePairing (L2Filtration.ofLatticeElement S) (g • x) - val S
      * x.firstMoment := by
    rw [← A.toGaussianGeometry.matrixIdentity_34 g, natAbsEq_2, natAbsEq_2, explicitBoundsEq_5, extInProof_4, L2Filtration.matrixIdentity_23 hm, L2Filtration.matrixIdentityEq,
      A.toGaussianGeometry.subgroupEquivMatrixEq]
    rfl
  have existsDerivation_6 := L2Filtration.matrixLeMul_2 (le_sup_right : K ≤ S ⊔ K) hSK
  have matrixMembership_6 := L2Filtration.mulLeMatrix_2 (inf_le_left : S ⊓ K ≤ S) hSLeStep
  have n1 := matrixLeDist (L2Filtration.ofLatticeElement S) x' x
  have n2Impl := matrixLeDist (L2Filtration.ofLatticeElement (S ⊓ K)) x x'
  have toNNRealSubmodule := matrixLeDist (L2Filtration.ofLatticeElement S) x (g • x)
  have b1Impl := ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory.oneBound_3 hm S
  have b2Impl := ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory.oneBound_3 hm (S ⊓ K)
  have d1 : radius (L2Filtration.ofLatticeElement S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg b1Impl
  have d2 : radius (L2Filtration.ofLatticeElement (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg b2Impl
  have d3 : radius (L2Filtration.ofLatticeElement S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg b1Impl
  have hmodImpl : val (S ⊔ K) * x.firstMoment + val (S ⊓ K) * x.firstMoment = val S * x.firstMoment + val K * x.firstMoment := by
    rw [← add_mul, ← add_mul, RealValuedLattice.val_sup_add_val_inf]
  have hB : conePairing (L2Filtration.ofLatticeElement (S ⊔ K)).shiftByNegFirstMoment x.shiftByNegFirstMoment + conePairing (L2Filtration.ofLatticeElement (S ⊓ K)).shiftByNegFirstMoment x.shiftByNegFirstMoment -
      conePairing (L2Filtration.ofLatticeElement K).shiftByNegFirstMoment x.shiftByNegFirstMoment - conePairing (L2Filtration.ofLatticeElement (PrimesStepTheory.subInProof_99 A g⁻¹ S)).shiftByNegFirstMoment x.shiftByNegFirstMoment ≤
      c * RealValuedLattice.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, eSImpl, RealValuedLattice.relEqSub_2 S K]
    linarith
  linarith [mul_le_mul_of_nonneg_left hB hJImpl, hU (S ⊔ K) (Or.inl rfl), hU (S ⊓ K) (Or.inr rfl),
    hL K, hL (PrimesStepTheory.subInProof_99 A g⁻¹ S)]

end ExplicitBounds.PrimeLevels
