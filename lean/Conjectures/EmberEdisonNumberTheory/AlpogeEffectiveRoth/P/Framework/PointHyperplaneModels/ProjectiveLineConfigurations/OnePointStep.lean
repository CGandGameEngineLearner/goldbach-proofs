module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StepHz
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubLeMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.TopHz

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace submonoidEnd_2
theorem topEqGen (j : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) : ∃ F : submonoidEnd_2 Λ M →o M.Sub Unit, (∀ x, val (F x) = val x) ∧
    F ⊤ = ⊤ ∧ ∀ i 𝔟 h, F (gen Λ (j + i) 𝔟 h) = 𝔟.subInProof_12 (toZeroMatrix (Λ.down (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (OnePointHzTheory.existsSubmonoidEndSub j s c).imp fun _ h => ⟨h.val, h.top, h.gen⟩
def submonoidEndSub (j : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) : submonoidEnd_2 Λ M →o M.Sub Unit := (topEqGen j s c).choose
theorem onePointSubmonoidEndEq (j : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) (x : submonoidEnd_2 Λ M) : val (submonoidEndSub j s c x) = val x :=
  (topEqGen j s c).choose_spec.1 x
theorem submonoidEndEqTop_4 (j : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) : submonoidEndSub j s c (⊤ : submonoidEnd_2 Λ M) = ⊤ :=
  (topEqGen j s c).choose_spec.2.1
theorem genEqSmul (j : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) (i : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) :
    submonoidEndSub j s c (gen Λ (j + i) 𝔟 h) = 𝔟.subInProof_12 (toZeroMatrix (Λ.down (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (topEqGen j s c).choose_spec.2.2 i 𝔟 h
private theorem submonoidEnd_14 (j : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) : OnePointHzTheory.OnePointSubmonoidEndSubGenData j s c (submonoidEndSub (Λ := Λ) j s c) :=
  ⟨onePointSubmonoidEndEq j s c, genEqSmul j s c⟩
end submonoidEnd_2

namespace submonoidEnd
def subInProof_12 (ξ : submonoidEnd Λ M) (j : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) : M.F :=
  L2Filtration.mapRankPreserving (submonoidEnd_2.submonoidEndSub j s c) (submonoidEnd_2.onePointSubmonoidEndEq j s c) (submonoidEnd_2.submonoidEndEqTop_4 j s c) ξ
variable (ξ η : submonoidEnd Λ M) (j : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M)
theorem matrixIdentityMatrixEq_2 : (ξ.subInProof_12 j s c).rankMeasure = ξ.rankMeasure := L2Filtration.stepIdentityEq _ _ _ ξ
theorem matrixIdentityMatrixEq_3 : radius (ξ.subInProof_12 j s c) = radius ξ := (L2Filtration.matrixIdentity_18 _ _ _ ξ ξ).2
theorem matrixBound_60 : conePairing ξ η ≤ conePairing (ξ.subInProof_12 j s c) (η.subInProof_12 j s c) := (L2Filtration.matrixIdentity_18 _ _ _ ξ η).1
theorem distBound_68 : dist (ξ.subInProof_12 j s c) (η.subInProof_12 j s c) ≤ dist ξ η := by
  simpa [subInProof_12] using (L2Filtration.lipschitzWithInProof _ (submonoidEnd_2.onePointSubmonoidEndEq j s c) (submonoidEnd_2.submonoidEndEqTop_4 j s c)).dist_le_mul ξ η
theorem submonoidEndComapBoundEq (a : ℝ≥0) : subInProof_12 (a • ξ) j s c = a • ξ.subInProof_12 j s c := L2Filtration.lipschitzWithMkOneEq _ _ _ a ξ
theorem submonoidEndComapBoundEq_2 (y : M.F) : (coeffEqSupport Λ y).subInProof_12 j s c = c.valueNonnegPolynomialLe.mapFiltration y :=
  L2Filtration.ext (funext fun _ => (submonoidEnd_2.submonoidEnd_14 j s c).coeffEqSupport _)
theorem submonoidEndComapBound : L2Filtration.PairingsCancelOnSteps c.z c.z' (ξ.subInProof_12 j s c) := fun _ => (submonoidEnd_2.submonoidEnd_14 j s c).comapBound _
theorem submonoidEndAevalIffEq (hz : c.z = 0) : ξ.subInProof_12 j s c = ξ.ringHomBound s := L2Filtration.ext (funext fun _ => (submonoidEnd_2.submonoidEnd_14 j s c).aevalIff hz _)
theorem smulIdentity_10 : ξ.subInProof_12 (j + 1) s (c.smul Λ.q) = ξ.subInProof_12 j s c :=
  L2Filtration.ext (funext fun _ => (submonoidEnd_2.submonoidEnd_14 _ s _).isomorphicImpl (submonoidEnd_2.submonoidEnd_14 j s c).succImpl _)
theorem submonoidEndIsomorphicEq (c' : TopIntSmulSubData M) (m : ℤ) (hz : c'.z = c.z.shift m) (hz' : c'.z' = c.z'.shift (-m)) :
    ξ.subInProof_12 j s c' = ξ.subInProof_12 j s c :=
  L2Filtration.ext (funext fun _ => (submonoidEnd_2.submonoidEnd_14 j s c').isomorphicImpl ((submonoidEnd_2.submonoidEnd_14 j s c).congr m hz hz') _)
theorem _root_.ArithmeticProofFramework.BinaryForms.SaturatedFiltration.oneNeZeroIdentity (b : SaturatedFiltration M) :
    (b.submonoidEnd_3 Λ j).subInProof_12 j s c = b.subInProof_12 (toZeroMatrix (Λ.down j s)) (by rw [matrixEqOne_2]; exact one_ne_zero) c :=
  L2Filtration.ext (funext fun a => (submonoidEnd_2.submonoidEnd_14 j s c).submonoidEndIdentity_9 (b.step a) (b.deg a))
theorem algebraMapIdentity_29 [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.algebraMapInProof_7 γ).subInProof_12 j s c = ξ.subInProof_12 j (γ • s) c :=
  L2Filtration.ext (funext fun _ => (submonoidEnd_2.submonoidEnd_14 j _ c).algebraMapInProof_7 γ (submonoidEnd_2.submonoidEnd_14 j s c) rfl _)
theorem appHz {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (c' : TopIntSmulSubData N)
    (hz : c'.z = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z) (hz' : c'.z' = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z') :
    (ξ.hom φ hφ).subInProof_12 j s c' = FiniteMassSubmoduleSystem.mapFiltration φ hφ (ξ.subInProof_12 j s c) :=
  L2Filtration.ext (funext fun _ => (submonoidEnd_2.submonoidEnd_14 j s c).hom φ hφ (submonoidEnd_2.submonoidEnd_14 j s c') hz hz' _)
theorem subLeMatrix_2 (y : M.F) : isIntegralToSubring s y ξ - isIntegralToSubring s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    conePairing (c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ (Λ.Q j)⁻¹ • c.z') (ξ.subInProof_12 j s c) := (submonoidEnd_2.submonoidEnd_14 j s c).subLeMatrix y ξ
theorem stepLeMul (c' : TopIntSmulSubData M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, LowOrbitRangeActionData A B (c.z.step a) ∧ LowOrbitRangeActionData A B (c.z'.step a) ∧ LowOrbitRangeActionData A B (c'.z.step a) ∧
      LowOrbitRangeActionData A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (a : ℝ) :
    RealValuedLattice.rankDistance ((ξ.subInProof_12 j s c).step a) ((ξ.subInProof_12 j s c').step a) ≤ 4 * FiniteMassSubmoduleSystem.rank B :=
  (submonoidEnd_2.submonoidEnd_14 j s c).mulBoundInProof_54 (submonoidEnd_2.submonoidEnd_14 j s c') hAB hs he _
theorem submonoidEndHz {n n' : M.F} (hn : L2Filtration.IsOpposite n n') (hξ : ∀ t, L2Filtration.PairingsCancelOnSteps n n' (ξ.ringHomBound t))
    (hz : L2Filtration.PairingsCancelOnSteps n n' c.z) (hz' : L2Filtration.PairingsCancelOnSteps n n' c.z') : L2Filtration.PairingsCancelOnSteps n n' (ξ.subInProof_12 j s c) :=
  fun a => (submonoidEnd_2.submonoidEnd_14 j s c).topHz hn hz hz' fun t => hξ t a
end submonoidEnd
end BinaryForms
end ArithmeticProofFramework
