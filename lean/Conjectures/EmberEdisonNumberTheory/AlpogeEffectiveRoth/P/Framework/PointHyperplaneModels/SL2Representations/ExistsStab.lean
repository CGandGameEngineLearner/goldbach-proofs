module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StabSpecialLinearGroup
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StepHz
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.SubDegLowFlagData

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms Matrix
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

omit [Infinite K] in
theorem existsStab (G : SubalgebraEndIdemSupportIdentityData_2 M) (P : ℤ → M.Sub Unit) (anti : Antitone P) (c₁ : ∀ i, IsCompl (P i) (G.valuationStrictBound_2 i))
    (c₂ : ∀ i, IsCompl (P i) (G.oneLeFinrank (-i)))
    (k₁ : ∀ (n : ℕ) j, (P j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) 0 n)) ≤ P (j - n))
    (k₂ : ∀ (n : ℕ) j, (P j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K 1 1 n)) ≤ P (j - n)) :
    ∃ S : SubalgebraEndUZeroStabData M, S.toSubalgebraEndIdemSupportIdentityData_2 = G ∧ (∀ i, (G.oneLeFinrank i).subInProof_3 (S.u 1) = P i) ∧
      ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, LowOrbitRangeActionData (P i) (G.valuationStrictBound_2 i) T) → (∀ i, LowOrbitRangeActionData (P i) (G.oneLeFinrank (-i)) T) →
        S.DerivationIntermediateFieldCondition T := by
  obtain ⟨U, u, hu⟩ := IdemStabTheory.appBound G anti c₁ k₁
  obtain ⟨V, v, hvImpl⟩ := IdemStabTheory.appBound G.evalEqZero_8 anti (fun i => IdemStabTheory.leAntisymmISupEq_2 G i ▸ c₂ i) fun n j => by
    have : (fun i => stabInProof_2 K (-1) 0 n (-i - 1)) = stabInProof_2 K 1 1 n := funext fun i => by
      simp only [stabInProof_2]
      congr 2
      ring
    rw [IdemStabTheory.subIdentity_64, this]
    exact k₂ n j
  have top : ∀ i (l : ℕ), G.evalEqZero_8.π (-(i + l) - 1 + l) = G.π i := fun i l => congrArg G.π (by ring)
  refine ⟨⟨G, U, V, u, v, hu.zero, hvImpl.zero, hu.deg, fun i l => ?_, hu.low, hu.up, fun β i l => ?_, fun β i j hij => ?_,
    hu.add, hvImpl.add, fun i => ?_⟩, rfl, hu.flag, fun T hT h₁ h₂ => ⟨hT, fun l => ⟨hu.adjoinLeSubmodule T hT h₁ l, ?_⟩⟩⟩
  · simpa only [top, IdemStabTheory.subIdentity_104] using hvImpl.deg (-(i + l) - 1) l
  · simpa only [top, IdemStabTheory.subIdentity_104] using hvImpl.low β (-(i + l) - 1) l
  · simpa only [IdemStabTheory.subIdentity_104] using hvImpl.up β (-i - 1) (-j - 1) (by omega)
  · rw [hu.flag, ← G.leAntisymmISupEq, hvImpl.flag]
  · exact hvImpl.adjoinLeSubmodule T (fun i => hT _) (fun i => IdemStabTheory.leAntisymmISupEq_2 G i ▸ h₂ i) l
end ArithmeticProofFramework.ResidueGeometry
