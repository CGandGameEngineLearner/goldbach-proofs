module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.MassSubgroupZMod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}

structure LiftingModel.Lift (O : LiftingModel D η l G) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) (q : PrimePowerFiltrationRule W (j + 1)) : Prop where
  isBoundedWeight : IsBoundedWeight p γ
  isCenteredEquivariant : IsCenteredEquivariant q
  le : Le q fun E => ϱ • entropyFiltration W E
  conePairing_up_eq : ∀ L, IsUniformLocal L → conePairing (q L) (G.up (j + 1) L) = ϱ * (j * windowMass η)
  embed_eq : O.embed (q (evenForm (basisVec 0))) = ϱ • O.G' (basisVec 0) ⊞₂ O.Z.F γ (Finsupp.single 0 1)
  isAsymptotic_digitFiltration : ∀ L, IsUniformLocal L → IsAsymptotic (truncEntropySum W (j + 1) L) (q L) (liftDigitFiltration D η l j ϱ γ L)

end ArithmeticProofFramework.ResidueGeometry
