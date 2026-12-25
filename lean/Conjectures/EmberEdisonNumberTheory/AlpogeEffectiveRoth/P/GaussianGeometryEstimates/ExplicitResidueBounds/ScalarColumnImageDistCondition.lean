import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.CardRootAck
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.PrimeResidueTransfer.BoxCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.PairwiseLeLog

namespace ExplicitBounds.SubalgebraDifferentiableOnCondition

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

def ScalarColumnImageDistCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) (y y' : A.M.F), S.NumberFieldLogHeightCondition_3 y → S.NumberFieldLogHeightCondition_3 y' →
    S.PrimesCardCondition_2 S.rootAck_2 fun P => A.scalarColumnImage P y y' ≤ S.η ∧
      dist (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') ≤ S.dimCondition_2 ∧
      dist y y' ≤ dist (A.reduceFiltration P y) (A.reduceFiltration P y') + S.dimCondition_2 ∧
      conePairing (A.reduceFiltration P y) (A.reduceFiltration P y') ≤ conePairing y y' + S.dimCondition_2 ^ 2 / 2

theorem hyPrimes : ScalarColumnImageDistCondition := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨xEqZero, ly, hDy⟩ := hy
  obtain ⟨closeInProof, hHy_3, hAevalIdentity_51⟩ := hy'
  set B : Finset Nat.Primes := S.idealNeZero.filter fun P => S.η < A.scalarColumnImage P y y'
  have hsum := BoundedDegreeCondition.scalarColumnImageLePow d S.finrankFinrankPos_2 S.hOneLeDimCondition xEqZero closeInProof ly hHy_3 B
  have hD0 := d.valueNonneg_4 (xEqZero.box closeInProof)
  have hη := S.hValuePos_2
  have hcard : (B.card : ℝ) * (S.η / 2) ≤ ∑ P ∈ B, A.scalarColumnImage P y y' * Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := PrimesCardCondition_2.logBound_26 P.2
    nlinarith
  refine ⟨B, ?_, fun P hP logHeightInProof_8 => ?_⟩
  · unfold RootAckPrimesLogSizesData.rootAck_2
    rw [le_div_iff₀ hη]
    nlinarith
  have hc : A.scalarColumnImage P y y' ≤ S.η := not_lt.1 fun h => logHeightInProof_8 (Finset.mem_filter.2 ⟨hP, h⟩)
  obtain ⟨h1, h2⟩ := d.distLeScalarColumnImage one_pos xEqZero closeInProof (supportMonomialIff.2 ly) (supportMonomialIff.2 hHy_3) P
  have c0 := ArithmeticGaussianGeometry.scalarColumnImageNonneg P y y'
  have hSumEqDivLeIff : 0 ≤ 8 * (S.dimCondition : ℝ) * S.η := by positivity
  have htrImpl : S.dimCondition_2 ^ 2 = 8 * (S.dimCondition : ℝ) * S.η := Real.sq_sqrt hSumEqDivLeIff
  have hTraceIntermediateField : 0 ≤ S.dimCondition_2 := Real.sqrt_nonneg _
  have key : 8 * (S.dimCondition : ℝ) * A.scalarColumnImage P y y' ≤ 8 * (S.dimCondition : ℝ) * S.η := by gcongr
  simp only [RadialMetricAction.conePairing, ArithmeticGaussianGeometry.resIdentity_3] at h2
  have d0 := dist_nonneg (x := A.reduceFiltration P y) (y := A.reduceFiltration P y')
  refine ⟨hc, Real.le_sqrt_of_sq_le (h1.trans key), ?_, ?_⟩
  · have hsq : dist y y' ^ 2 ≤ dist (A.reduceFiltration P y) (A.reduceFiltration P y') ^ 2 + S.dimCondition_2 ^ 2 :=
      by nlinarith
    nlinarith [mul_nonneg d0 hTraceIntermediateField]
  · simp only [RadialMetricAction.conePairing, ArithmeticGaussianGeometry.resIdentity_3]
    nlinarith

end ExplicitBounds.SubalgebraDifferentiableOnCondition
