import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff

open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}

private theorem indepInProof_10 {j : ℕ} {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) :
    IsUniformLocal (digitAt p 0 ∘ L) ∧ IsUniformLocal (down p j ∘ L) ∧ Indep (digitAt p 0 ∘ L) (down p j ∘ L) :=
  indepIff.1 (IndepIsDenseTheory.equivOfBijective hL (bijectiveGtZMod_2 j))

private theorem indepEq {j : ℕ} {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) :
    entropyFiltration W L = entropyFiltration W (digitAt p 0 ∘ L) ⊞₂ entropyFiltration W (down p j ∘ L) := by
  rw [← (entropyFiltration_pair_and_orthogonal_of_indep (indepInProof_10 hL).2.2).1]
  exact leAntisymmSetoidBoundEq (fun _ _ e => (bijectiveGtZMod_2 j).1 e) fun _ _ e => by simp only [pairVariables, Function.comp, e]

private theorem submoduleZMod_93 {D : PrimeDigitModel W} {η l : ℝ} (L : GoodRuleTower D η l) :
    ∀ j (E : MixedSampleSpace → ZMod (p ^ j)), IsUniformLocal E → logHeightLeFinrank_3 L j j E = entropyFiltration W E
  | 0, E, _ => by
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    rw [show logHeightLeFinrank_3 L 0 0 = L.G 0 from rfl, L.zero]
    exact ((leAntisymmSetoidBoundEq (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans (valueEqZero_20 ())).symm
  | j + 1, E, hE => by
    rw [indepEq hE, ← submoduleZMod_93 L j _ (indepInProof_10 hE).2.1]
    rfl

theorem submoduleZMod_54 : PrimeNeZeroCondition_20 := by
  intro p _ _ W _ j l η D L E hE
  exact submoduleZMod_93 L j E hE

end Arithmetic.E.DenseGeometryEstimates
