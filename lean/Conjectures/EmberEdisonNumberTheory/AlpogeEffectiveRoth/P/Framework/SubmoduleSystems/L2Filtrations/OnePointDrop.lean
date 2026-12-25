module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.IsGLBPairIsLUBPair
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.GenCondition

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace submonoidEnd_2
theorem genLeMul (s : OnePoint K) (z : M.F) : ∃ c : submonoidEnd_2 Λ M → ℝ,
    (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.submonoidEndSupportMonomial Λ f s z) ∧ ∀ x y, c x - c y ≤ radius z * √(RealValuedLattice.rankDistance x y) := BiSupAddNonemptyIoiTheory.existsSubmonoidEndGenCondition s z
def isIntegralToSubring (s : OnePoint K) (z : M.F) : submonoidEnd_2 Λ M → ℝ := (genLeMul s z).choose
theorem genIdentity_4 (s : OnePoint K) (z : M.F) (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) :
    isIntegralToSubring s z (gen Λ f 𝔟 h) = 𝔟.submonoidEndSupportMonomial Λ f s z := (genLeMul s z).choose_spec.1 f 𝔟 h
theorem subLeMatrix (s : OnePoint K) (z : M.F) (x y : submonoidEnd_2 Λ M) :
    isIntegralToSubring s z x - isIntegralToSubring s z y ≤ radius z * √(RealValuedLattice.rankDistance x y) := (genLeMul s z).choose_spec.2 x y
private theorem genCondition_6 (s : OnePoint K) (z : M.F) : BiSupAddNonemptyIoiTheory.GenCondition_4 s z (isIntegralToSubring (Λ := Λ) s z) := (genLeMul s z).choose_spec
theorem genLeENNReal (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : ringHomEqSupport (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.degree / Λ.Q f) :=
  BiSupAddNonemptyIoiTheory.genLeENNReal f 𝔟 h
theorem valueEqZero_43 (S : M.Sub Unit) : ringHomEqSupport (coeffEqSupport Λ S) = 0 := by
  simpa [BiSupAddNonemptyIoiTheory.genIdentity_6, (SaturatedFamily.constEqZero S).2] using genLeENNReal (Λ := Λ) 0 _ (SaturatedFamily.constEqZero S).1
theorem cBound_2 (x : ℕ → submonoidEnd_2 Λ M) (y : submonoidEnd_2 Λ M) (c : ℝ≥0∞) (h : Tendsto (fun i => RealValuedLattice.rankDistance (x i) y) atTop (𝓝 0))
    (hc : ∀ i, ringHomEqSupport (x i) ≤ c) : ringHomEqSupport y ≤ c := BiSupAddNonemptyIoiTheory.cBound_2 x y c h hc
theorem genEqAeval (x : submonoidEnd_2 Λ M) (h : ringHomEqSupport x ≠ ∞) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ 𝔟, CondSuccCondition Λ x.1 f 𝔟 ε ∧ 𝔟.degree / Λ.Q f ≤ (ringHomEqSupport x).toReal + ε := by
  obtain ⟨f, hf, 𝔟, hb, isOpenMemTarget, deg⟩ := ((eventually_ge_atTop f₀).and (BiSupAddNonemptyIoiTheory.genEqAeval x h hε)).exists
  exact ⟨f, hf, 𝔟, (BiSupAddNonemptyIoiTheory.genIff hb).2 isOpenMemTarget, deg⟩
theorem addBound_63 (x y : submonoidEnd_2 Λ M) : ringHomEqSupport (x ⊔ y) + ringHomEqSupport (x ⊓ y) ≤ ringHomEqSupport x + ringHomEqSupport y := BiSupAddNonemptyIoiTheory.addBound_63 x y
theorem drop (x y : submonoidEnd_2 (Frobenius.ackMembership K) M) (T : Finset (OnePoint K)) :
    ringHomEqSupport (x ⊔ y) + ringHomEqSupport (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ ringHomEqSupport x + ringHomEqSupport y :=
  BiSupAddNonemptyIoiTheory.drop x y T
theorem matrixIdentity_50 (s : OnePoint K) (z : M.F) (S : M.Sub Unit) : isIntegralToSubring s z (coeffEqSupport Λ S) = conePairing (L2Filtration.ofLatticeElement S) z := (genCondition_6 s z).coeffEqSupport S
theorem isConstructibleMemAsIdeal (s : OnePoint K) (x : submonoidEnd_2 Λ M) : isIntegralToSubring s (0 : M.F) x = 0 := (genCondition_6 s 0).aevalIff x
theorem natAbsEqAdd_2 (s : OnePoint K) (z : M.F) (a : ℝ) (x : submonoidEnd_2 Λ M) :
    isIntegralToSubring s (z.shift a) x = isIntegralToSubring s z x + a * val x := (genCondition_6 s z).natAbsInProof (genCondition_6 s _) x
theorem subBound_11 (s : OnePoint K) {x y : submonoidEnd_2 Λ M} (h : y ≤ x) {z z' : M.F} (hz : ∀ a, z.step a ≤ z'.step a) :
    isIntegralToSubring s z x - isIntegralToSubring s z y ≤ isIntegralToSubring s z' x - isIntegralToSubring s z' y := (genCondition_6 s z).monotoneGtAdd (genCondition_6 s z') h hz
theorem matrixIdentity_154 (s : OnePoint K) {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥)
    (x : submonoidEnd_2 (Frobenius.ackMembership K) M) : isIntegralToSubring s z x = conePairing (L2Filtration.ofLatticeElement (x.1 s)) z := (genCondition_6 s z).matrixIdentity_59 h₀ h₁ x

end submonoidEnd_2
end BinaryForms
end ArithmeticProofFramework
