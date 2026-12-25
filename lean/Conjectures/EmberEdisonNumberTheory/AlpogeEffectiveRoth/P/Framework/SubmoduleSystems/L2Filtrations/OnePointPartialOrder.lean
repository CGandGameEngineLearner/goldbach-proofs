module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.LimUnderLeMatrix

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] (Λ : Frobenius K) {M : FiniteMassSubmoduleSystem.{0} K}

def SaturatedFamily.at (𝔟 : SaturatedFamily M) (Λ : Frobenius K) (f : ℕ) : OnePoint K → M.Sub Unit := fun s => 𝔟.fiber (homogeneousCoords (Λ.down f s))
def CondSuccCondition (x : OnePoint K → M.Sub Unit) (f : ℕ) (𝔟 : SaturatedFamily M) (ε : ℝ) : Prop :=
  𝔟.HasFiniteDegree ∧ ∀ s, RealValuedLattice.rankDistance (x s) (𝔟.at Λ f s) ≤ ε
def SubmonoidEndOnePointCondition (x : OnePoint K → M.Sub Unit) : Prop := ∀ ε > 0, ∃ f 𝔟, CondSuccCondition Λ x f 𝔟 ε
def submonoidEnd_2 (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : Type := {x : OnePoint K → M.Sub Unit // SubmonoidEndOnePointCondition Λ x}

namespace submonoidEnd_2
variable {Λ}
instance : PartialOrder (submonoidEnd_2 Λ M) := Subtype.partialOrder _
@[ext] theorem ext {x y : submonoidEnd_2 Λ M} (h : ∀ s, x.1 s = y.1 s) : x = y := Subtype.ext (funext h)
theorem genSubmonoidEnd {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (f : ℕ) : SubmonoidEndOnePointCondition Λ (𝔟.at Λ f) := fun ε hε =>
  ⟨f, 𝔟, h, fun s => by simp [RealValuedLattice.rankDistance, hε.le]⟩
def gen (Λ : Frobenius K) (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : submonoidEnd_2 Λ M := ⟨_, genSubmonoidEnd h f⟩
def finrankLeMinpoly (x : submonoidEnd_2 Λ M) : ℝ := FiniteMassSubmoduleSystem.rank (x.1 OnePoint.infty)
def ringHomEqSupport (x : submonoidEnd_2 Λ M) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (f : ℕ) (𝔟 : SaturatedFamily M) (_ : CondSuccCondition Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.degree / Λ.Q f)
def _root_.ArithmeticProofFramework.BinaryForms.SaturatedFamily.submonoidEndSupportMonomial (𝔟 : SaturatedFamily M) (Λ : Frobenius K) (f : ℕ) (s : OnePoint K) (z : M.F) : ℝ :=
  𝔟.isIntegralToSubring (toZeroMatrix (Λ.down f s)) (Λ.Q f • z) / Λ.Q f
end submonoidEnd_2
end BinaryForms
end ArithmeticProofFramework
