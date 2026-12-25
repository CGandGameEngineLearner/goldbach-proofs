module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.NonemptyMixedAlphabetSeedOfBinary
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.NonemptyPowerInvariantGaussianModel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.MatrixLeENNReal
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.SurjectiveEqCone

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

theorem ClosedSubPurePureData.continuousGtGrpOver {M : FiniteMassSubmoduleSystem.{0} ℚ} {T : ClosedSubmoduleSystem} (b : ClosedSubPurePureData M T) (hm : M.mass = 1) :
    ∃ hMap_5 : M.F → T.X, Continuous hMap_5 ∧ ∀ y : M.F, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.scale (-β) (b.grpOver (y.step β))) (hMap_5 y).pt.1 :=
  T.continuousGtGrpOver (𝔏 := M.Sub Unit) hm b.grpOver (fun S => (b.pure S).1) fun S => (b.pure S).2

def ClosedSubPurePureData.surjectiveIffValuation {M : FiniteMassSubmoduleSystem.{0} ℚ} {T : ClosedSubmoduleSystem} (b : ClosedSubPurePureData M T) (hm : M.mass = 1) : GeometryPlace (M.Sub Unit) where
  T := T
  totalRank_eq_one := hm
  realize := b.grpOver
  pure S := (b.pure S).1
  rank_realize S := (b.pure S).2
  B := Set.univ
  closedConvex := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨L2Point.o, trivial⟩⟩
  realizeFiltration := (b.continuousGtGrpOver hm).choose
  realizeFiltration_mem _ := trivial
  continuous_realizeFiltration := (b.continuousGtGrpOver hm).choose_spec.1
  isLUB_realizeFiltration := (b.continuousGtGrpOver hm).choose_spec.2

theorem PowerInvariantGaussianModel.nonempty_arithmeticGaussianGeometry_of_powerInvariantModel (Z : PowerInvariantGaussianModel) : Nonempty ArithmeticGaussianGeometry := by
  have D : ∀ ℓ : Nat.Primes, Z.LocalImpl ℓ := fun ℓ => (Z.powerSeriesEqMvPolynomial ℓ.2).some
  have r : ∀ P : Nat.Primes, NumberFieldFinrankCondition Z.massRep (D P).grpOverPrimes_2 (AlgebraicClosureZMod P) :=
    fun P => ((D P).surjectiveEqCone P).some
  exact ⟨{
    toGaussianGeometry := Z.massRep
    prod := Z.prod
    dense := fun ι _ S => (Z.gen ι).ge (Set.mem_univ S)
    pl := fun ℓ => (D ℓ).grpOverPrimes_2.surjectiveIffValuation Z.rep.mass
    B_pl_eq_univ := fun _ => rfl
    map_smul_eq_scale_padicValInt := fun ℓ => (D ℓ).subgroupEquivProd ℓ.2
    realize := fun ℓ => (D ℓ).grpOverPrimes_2.grpOver
    realize_eq_pl := fun _ _ => rfl
    isPure_and_localRank_eq_rank := fun ℓ => (D ℓ).grpOverPrimes_2.pure
    realize_directSum := fun ℓ => (D ℓ).grpOverPrimes_2.directSumSubmodules
    realize_inf_comap := fun ℓ => (D ℓ).grpOverPrimes_2.comap
    map_realize_le := fun ℓ => (D ℓ).grpOverPrimes_2.map
    localAct := fun ℓ => (D ℓ).act
    localAct_realize := fun ℓ g _ _ S => (D ℓ).actIdentity_2 ℓ.2 g S
    primeDefectBound := Z.matrixLeENNReal D
    res := fun P => (r P).res
    red := fun P => (r P).red
    rank_red := fun P => (r P).finrankBoundPolynomialIdentity
    red_step_F := fun P => (r P).polynomialIdentityMemResidueField
    red_act := fun P => (r P).polynomialIdentityEqFinrankBound
    red_directSum := fun P => (r P).polynomialIdentityIdentity_3
    map_red_le_and_rel_le := fun P => (r P).polynomialIdentityBound }⟩

theorem nonempty_arithmeticGaussianGeometry_of_binaryModel (m : BinaryGaussianModel) : Nonempty ArithmeticGaussianGeometry :=
  let ⟨m'⟩ := m.toSeedModel.nonempty_mixedAlphabetSeed_of_binary
  let ⟨P⟩ := m'.nonempty_representedGaussianModel_of_seed
  let ⟨Z⟩ := P.nonempty_powerInvariantGaussianModel
  Z.nonempty_arithmeticGaussianGeometry_of_powerInvariantModel

end ArithmeticProofFramework
