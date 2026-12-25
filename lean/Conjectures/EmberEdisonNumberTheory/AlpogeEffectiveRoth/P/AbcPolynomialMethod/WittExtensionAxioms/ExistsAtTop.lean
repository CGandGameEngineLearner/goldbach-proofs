module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.PrimeZModWittVectorStabData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittExtensionAxioms.NeZeroPowNeZero

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ}

private theorem isHomogeneousUnitsGt {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → MatrixZModCondition Ω) (hL : ∀ z, (L z).totalDegreeIffEval = (L 0).totalDegreeIffEval)
    {Φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ)
    (castGtDistinct : ∀ ξ ε, CondSuccCondition (subgroupSub ((ofFnTorUnits L D ε)⁻¹ * (ofFnTorUnits L D ξ)⁻¹ * ofFnTorUnits L D (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, CondSuccCondition (subgroupSub (ofFnTorUnits L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    Nonempty (PrimeZModWittVectorStabData (fun z => (L z).map h) D c) := by
  obtain ⟨co, optionEquivLeftCoeff, g, g', mvPolynomialNeAeval, adjoinLeSubmodule⟩ := existsCommuteStab (fun z => (L z).map h) D fun z => congrArg (isHomogeneousInProof h) (hL z)
  refine ⟨⟨ofFnTorUnits _ D, oneIdentity_35 _ D, co, optionEquivLeftCoeff, g, g', mvPolynomialNeAeval, adjoinLeSubmodule, fun ξ ε => ?_, fun z => ?_⟩⟩
  · have := (isHomogeneousIff h).2 (castGtDistinct ξ ε)
    have inv : ∀ η, Units.map (appIdentitySub Φ).toMonoidHom (ofFnTorUnits L D η)⁻¹ = (ofFnTorUnits (fun z => (L z).map h) D η)⁻¹ :=
      fun η => (map_inv _ _).trans (congrArg _ (unitsIdentity L D h η))
    rwa [isHomogeneousEqSubgroupSub, (Units.map _).map_mul, (Units.map _).map_mul, inv, inv, unitsIdentity L D h] at this
  · have := (isHomogeneousIff h).2 (pt z)
    rwa [isHomogeneousEqSubgroupSub, unitsIdentity L D h] at this

theorem existsAtTop_2 (hp : p ≠ 2) (X : SubfieldActSubgroupZModModulesData m Ω κ) {Φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) :
    ∃ c : ℝ, ∀ᶠ D in atTop, Nonempty (PrimeZModWittVectorStabData (n := m + 1) (fun z => (X.finsuppEqAdd z).map h) D c) := by
  obtain ⟨c₁, castGtDistinct⟩ := X.wittVectorSubfield_3 hp
  obtain ⟨c₂, pt⟩ := X.neZeroPowNeZero hp
  refine ⟨max c₁ c₂, ?_⟩
  filter_upwards [castGtDistinct, pt] with D castGtDistinct pt
  refine isHomogeneousUnitsGt X.finsuppEqAdd (fun z => (X.stabEq_2 z).trans (X.stabEq_2 0).symm) h (fun ξ ε => ?_) fun z => ?_
  · exact (castGtDistinct (ξ, ε)).mono (by gcongr; exact le_max_left _ _)
  · exact (pt z).mono (by gcongr; exact le_max_right _ _)

end ArithmeticProofFramework.PrimePowerModules
