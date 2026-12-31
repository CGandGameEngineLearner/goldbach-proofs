-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.Assembly.Lifts.UnitaryDiagonalisation
import GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.SymmetricExteriorPowers
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Lemmas
open NumberField Filter Matrix
open SteinbergRankThree.Full.Input (Mean)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.LanglandsGroupStatements
section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {n : ℕ}
def Eff (φ : Γ → ℂ) : Prop := ∃ d, Automorphic.IsChar d φ
def Irred (φ : Γ → ℂ) : Prop := Eff φ ∧ Mean (φ * star φ) 1
def trc (ρ : Param Γ n) (g : Γ) : ℂ := (ρ g).val.trace
end
end GeneralLinearForms.Cuspidal
