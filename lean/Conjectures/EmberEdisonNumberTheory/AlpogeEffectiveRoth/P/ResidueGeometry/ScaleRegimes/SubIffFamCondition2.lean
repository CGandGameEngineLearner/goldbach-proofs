import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.IncLift
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SitesLam2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.IncLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SubIffFamCondition

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (n C₀ : ℕ)
def _root_.Arithmetic.ScaleRegime.SubIffFamCondition_3 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) (V : MixedSampleSpace → ℤ), MatrixPosCardBitsData s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.logHeightLeFinrank_2 n C₀ (ex n j)) →
  ∃ y, IsRat d y ((Arithmetic.ScaleRegime.sumIffAeval s) + 1) (s.lam ^ c) ∧ Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ((Arithmetic.ScaleRegime.erImpl s) a) ((Arithmetic.ScaleRegime.erImpl s) a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
variable (n C₀)
variable {n C₀}
def _root_.Arithmetic.ScaleRegime.IsRatValuationIdentityCondition {s : Sc} (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) (x : ∀ p : submoduleInProof_12 C₀ s.J, (MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, MeasureUniformOnCondition s.J z L → ∃ y, IsRat d y ((Arithmetic.ScaleRegime.sumIffAeval s) + 1) D ∧ Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ε ε y x L
def _root_.Arithmetic.ScaleRegime.valuationIdentity_5 (s : Sc) : ℝ := (1 + 3 / √(Arithmetic.ScaleRegime.sumIffAeval s)) * lo (Arithmetic.ScaleRegime.subringMembership s) s.lam * windowMass (Arithmetic.ScaleRegime.subringMembership s)
variable (n C₀)
def _root_.Arithmetic.ScaleRegime.SubIffFamCondition_4 (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) (z : ℝ), 10 * s.logSubIff n C₀ ≤ z →
  z ≤ C₁ * s.J → Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G j) z ((Arithmetic.ScaleRegime.erImpl s) a) ((Arithmetic.ScaleRegime.valuationIdentity_5 s) * j * z + s.lam ^ c)
end ArithmeticProofFramework.ResidueGeometry
