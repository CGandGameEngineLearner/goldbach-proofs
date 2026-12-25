module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.FinsuppSingleEqSubmoduleZMod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

structure LiftingModel (D : PrimeDigitModel W) (η l : ℝ) (G : PrimePowerFiltrationRule W j) where
  T : DirectionalUltralimit (stableGLAction W j) (coordBoxSum G)
  Z : WeightedProjectiveModel p T.N
  F_one_eq_low : ∀ d : FpSpace p, d ≠ 0 → Z.F 1 d = T.low (subspaceFiltration G (Submodule.span (ZMod p) {d}))
  H_one_eq_embed : ∀ φ, IsNonzeroFinitelySupported p φ → Z.H 1 φ = T.embed.mapFiltration (hyperplaneFiltration D η l G φ)

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}
namespace LiftingModel
variable (O : LiftingModel D η l G)
abbrev embed (u : W.M.F) : O.T.N.F := O.T.embed.mapFiltration u
abbrev G' (a : VectorModPow p j) : O.T.N.F := O.embed (G.up (j + 1) (evenForm a))
def lowRange (g : stableGLModPow p j) (i : ℕ) : O.T.N.F := O.T.low fun d => columnBoxSum G g ((Finset.range d).erase i)
end LiftingModel

end ArithmeticProofFramework.ResidueGeometry
