module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.GradedFamily
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.Length
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.DirectedE

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem GradedFamily.FamIsSaturatedCondition.isSaturated_5 {a : GradedFamily M} (h : a.FamIsSaturatedCondition) : a.famInProof_9.IsSaturated := ValCastSuccValSuccTheory.isSaturated_5 h
theorem GradedFamily.IsSaturated.mul {a : GradedFamily M} (h : a.IsSaturated) : a.FamIsSaturatedCondition := ComapEqTruncTheory.mkEqZeroBotLe h
theorem GradedFamily.FamIsSaturatedCondition.submoduleEqTop {a a' : GradedFamily M} (h : a.FamIsSaturatedCondition) (h' : a'.FamIsSaturatedCondition) : GradedFamily.FamIsSaturatedCondition fun e => a e ⊔ a' e :=
  fun α β e => (SubmoduleSystem.Sub.subDirectSumSubmodules ..).trans_le (sup_le_sup (h α β e) (h' α β e))
theorem GradedFamily.IsSaturated.degreeOfLeN {a a' : GradedFamily M} (h : a.IsSaturated) (h' : a'.IsSaturated) : GradedFamily.IsSaturated fun e => a e ⊓ a' e :=
  fun α β e h₀ => by rw [SubmoduleSystem.Sub.comapSubmoduleIdentity_3, h α β e h₀, h' α β e h₀]
theorem GradedFamily.famGt_2 (S : M.Sub Unit) : GradedFamily.IsSaturated fun e => piSubspace fun _ : Fin e => S := ValCastSuccValSuccTheory.famGt_2 S
theorem GradedFamily.FamIsSaturatedCondition.valueNonnegPolynomialLe {N : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M N) {a : GradedFamily M} (h : a.FamIsSaturatedCondition) :
    GradedFamily.FamIsSaturatedCondition fun e => d.app (Fin e) (a e) :=
  fun α β e => (d.map_le _ _).trans ((d.app _).monotone (h α β e))
theorem GradedFamily.IsSaturated.hom {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) {a : GradedFamily M} (h : a.IsSaturated) :
    GradedFamily.IsSaturated (M := N) fun e => φ.app (Fin e) (a e) :=
  fun α β e h₀ => by rw [← φ.app_comap, h α β e h₀]
theorem GradedFamily.IsSaturated.algebraMapInProof_7 (γ : GL (Fin 2) K) {a : GradedFamily M} (h : a.IsSaturated) :
    GradedFamily.IsSaturated fun e => (a e).map (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) e) := ValCastSuccValSuccTheory.famGtMatrix γ h
theorem GradedFamily.IsSaturated.pull (Λ : Frobenius K) {a : GradedFamily M} (h : a.IsSaturated) : (a.pull Λ.q).IsSaturated := ComapEqTruncTheory.pullIsSaturated Λ h

@[ext] structure SaturatedFamily (M : FiniteMassSubmoduleSystem.{0} K) where
  b : GradedFamily M
  sat : b.IsSaturated

namespace SaturatedFamily
instance : PartialOrder (SaturatedFamily M) := PartialOrder.lift SaturatedFamily.b fun _ _ => SaturatedFamily.ext
theorem iffIffConst {𝔟 limInProof_3 : SaturatedFamily M} : 𝔟 ≤ limInProof_3 ↔ ∀ e, 𝔟.b e ≤ limInProof_3.b e := Iff.rfl
def const (S : M.Sub Unit) : SaturatedFamily M := ⟨_, GradedFamily.famGt_2 S⟩
def degreeOfLeN (𝔟 limInProof_3 : SaturatedFamily M) : SaturatedFamily M := ⟨_, 𝔟.sat.degreeOfLeN limInProof_3.sat⟩
def gen (a : GradedFamily M) (h : a.FamIsSaturatedCondition) : SaturatedFamily M := ⟨_, h.isSaturated_5⟩
def algebraicIndependentAlgebraic (𝔟 limInProof_3 : SaturatedFamily M) : SaturatedFamily M := gen _ (𝔟.sat.mul.submoduleEqTop limInProof_3.sat.mul)
def pull (Λ : Frobenius K) (𝔟 : SaturatedFamily M) : SaturatedFamily M := ⟨_, 𝔟.sat.pull Λ⟩
def hom {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (𝔟 : SaturatedFamily M) : SaturatedFamily N := ⟨_, 𝔟.sat.hom φ⟩
def algebraMapInProof_7 (γ : GL (Fin 2) K) (𝔟 : SaturatedFamily M) : SaturatedFamily M := ⟨_, 𝔟.sat.algebraMapInProof_7 γ⟩
def valueNonnegPolynomialLe {N : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M N) (𝔟 : SaturatedFamily M) : SaturatedFamily N := gen _ (𝔟.sat.mul.valueNonnegPolynomialLe d)

variable (𝔟 limInProof_3 : SaturatedFamily M)
def fiber (p : K × K) : M.Sub Unit := ⨆ e, (𝔟.b e).map (monomialRow p e)
def rank : ℝ := ⨆ e, (FiniteMassSubmoduleSystem.rank (𝔟.b (e + 1)) - FiniteMassSubmoduleSystem.rank (𝔟.b e))
def HasFiniteDegree : Prop := BddAbove (Set.range fun e : ℕ => e * 𝔟.rank - FiniteMassSubmoduleSystem.rank (𝔟.b e))
def degree : ℝ := ⨆ e : ℕ, (e * 𝔟.rank - FiniteMassSubmoduleSystem.rank (𝔟.b e))
def supportMemIdeal (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : M.Sub (Fin q) :=
  ⨆ e, ((𝔟.b e).comap (symPowMatrix g e)).map (trunc K q e)

end SaturatedFamily
end BinaryForms
end ArithmeticProofFramework
