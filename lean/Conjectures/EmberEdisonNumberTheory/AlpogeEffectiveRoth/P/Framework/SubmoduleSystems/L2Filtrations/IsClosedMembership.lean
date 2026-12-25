module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.TopComapBoundConstData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.DistIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.TendstoGeAtTop
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.IsClosedBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]
open RadialMetricAction
theorem distEvalIffEq (x y : L2Filtration L) : x ⊞₂ y = convolution x y := by
  have left : dist x (dilate (1 / 2) (convolution x y)) ≤ 1 / 2 * dist x y := (IntegralMapAemeasurableTheory.distIdentity_70 x y).le
  have right : dist (dilate (1 / 2) (convolution x y)) y ≤ (1 - 1 / 2) * dist x y := by
    rw [dist_comm, convolution_comm, IntegralMapAemeasurableTheory.distIdentity_70, dist_comm]; linarith
  rw [box, IsCompleteCAT0.mid, ← IsCompleteCAT0.pIdentity (by norm_num) left right, ← arithmeticActionLeftMulMatrix, ← mul_smul]
  norm_num
theorem stepEqIcc (x y : L2Filtration L) (c : ℝ) : (x ⊞₂ y).step c =
    ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by rw [distEvalIffEq, stepEqIio_2]
theorem lowIdentity (x y : L2Filtration L) : conePairing x y = ∫ p, p.1 * p.2 ∂jointRankMeasure x y := by
  rw [conePairing, radius, radius, constIdentity_2, IntegralMapAemeasurableTheory.distIdentity_76, IntegralMapAemeasurableTheory.distIdentity_76, IntegralMapAemeasurableTheory.distEqAdd_4, ← mixedMoment]
  ring
theorem measureIdentity_9 (x y : L2Filtration L) : (x ⊞₂ y).rankMeasure = (jointRankMeasure x y).map fun p => p.1 + p.2 := by
  rw [distEvalIffEq, addIdentity_60]
theorem ioiDegBound_3 (deg : L → ℝ) (h0 : deg ⊥ = 0) (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    {x y : L2Filtration L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (x ⊞₂ y) := by
  rw [distEvalIffEq]
  exact degBoundInProof_2 deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) fun _ => trivial
theorem lipschitzWithGtLam (A : ℝ≥0) : LipschitzWith 1 (truncate A : L2Filtration L → L2Filtration L) := IntegralMapAemeasurableTheory.lipschitzWithGtLam A
theorem distEqMax (A : ℝ≥0) (x : L2Filtration L) : dist x (x.truncate A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.rankMeasure :=
  IntegralMapAemeasurableTheory.distEqMax A x
theorem distLeMul {δ θ : ℝ} (hδ : 0 < δ) (x : L2Filtration L) : dist x (x.discretize δ θ hδ) ≤ δ * √(totalRank L) :=
  IntegralMapAemeasurableTheory.distLeMul hδ x
theorem ioiDegBound (deg : L → ℝ) (P : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ P, ∀ b ∈ P, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : L2Filtration L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hx' : ∀ a, x.step a ∈ P)
    (hy' : ∀ a, y.step a ∈ P) :
    integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (x ⊞₂ y) ∧ ∀ a, (x ⊞₂ y).step a ∈ P := by
  rw [distEvalIffEq]
  exact ⟨degBoundInProof_2 deg P h0 sup hx hy hx' hy', stepMemS hx hx' hy'⟩
theorem boxInclusion {x x' y y' : L2Filtration L} (h : x ≤ x') (h' : y ≤ y') : x ⊞₂ y ≤ x' ⊞₂ y' := by
  rw [distEvalIffEq, distEvalIffEq]; exact IntegralMapAemeasurableTheory.infLeInfStepBoundLe h h'
theorem prodIdentity_7 (x y : L2Filtration L) : jointRankMeasure x (x ⊞₂ y) = (jointRankMeasure x y).map fun p => (p.1, p.1 + p.2) := by
  rw [distEvalIffEq, evalIffEqMeasure]
theorem constEqNatAbs (x : L2Filtration L) (c : ℝ) : x ⊞₂ const c = x.shift c := by rw [distEvalIffEq, IntegralMapAemeasurableTheory.constEqNatAbs_2]
theorem natAbsIdentity_2 (x y : L2Filtration L) (c : ℝ) : x.shift c ⊞₂ y = (x ⊞₂ y).shift c := by
  rw [distEvalIffEq, distEvalIffEq, IntegralMapAemeasurableTheory.natAbsIdentity_23]
theorem addIdentity_330 (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (h : PrimesPminLogPminData (φ + ψ)) (x : L2Filtration L) :
    comp φ hφ x ⊞₂ comp ψ hψ x = comp (φ + ψ) h x := by rw [distEvalIffEq, IntegralMapAemeasurableTheory.addIdentity_190]
theorem addIdentity_235 (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (h : PrimesPminLogPminData (φ + ψ)) (V x : L2Filtration L) :
    comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ x) = comp (φ + ψ) h V ⊞₂ x := by
  rw [distEvalIffEq, distEvalIffEq, distEvalIffEq, IntegralMapAemeasurableTheory.addIdentity_306]
theorem monotoneIdEqX (h : PrimesPminLogPminData id) (x : L2Filtration L) : comp id h x = x := IntegralMapAemeasurableTheory.monotoneIdEqX h x
theorem maxMinEq (t : ℝ≥0) (h : PrimesPminLogPminData fun a => t * a) (x : L2Filtration L) : t • x = comp _ h x := IntegralMapAemeasurableTheory.evalIffEqMulGt t h x
theorem stepIdentityLeMaxLeftEq (A : ℝ≥0) (h : PrimesPminLogPminData fun a => max (-A) (min A a)) (x : L2Filtration L) : truncate A x = comp _ h x :=
  IntegralMapAemeasurableTheory.stepIdentityLeMaxLeftEq A h x
theorem distEqIntegral (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (x : L2Filtration L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.rankMeasure := IntegralMapAemeasurableTheory.distEqIntegral φ ψ hφ hψ x
theorem lipschitzWithInProof_4 {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : L2Filtration L → L2Filtration L) := IntegralMapAemeasurableTheory.lipschitzWithInProof_4 h hK
theorem tendstoGeAtTop (x : L2Filtration L) : Tendsto (fun A : ℝ≥0 => truncate A x) atTop (𝓝 x) := IntegralMapAemeasurableTheory.tendstoGeAtTop x
theorem distLeMul_4 {x y : L2Filtration L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.shift δ) (h₂ : y ≤ x.shift δ) :
    dist x y ≤ δ * √(totalRank L) := IntegralMapAemeasurableTheory.distLeMul_4 hδ h₁ h₂
theorem isClosedBound : IsClosed {p : L2Filtration L × L2Filtration L | p.1 ≤ p.2} := IntegralMapAemeasurableTheory.isClosedBound
theorem isClosedMembership {S : Set L} (hS : RealValuedLattice.isAlgClosedIsLocalRing S ⊆ S) : IsClosed {x : L2Filtration L | ∀ a, x.step a ∈ S} :=
  IntegralMapAemeasurableTheory.isClosedMembership hS
end L2Filtration

end ArithmeticProofFramework
