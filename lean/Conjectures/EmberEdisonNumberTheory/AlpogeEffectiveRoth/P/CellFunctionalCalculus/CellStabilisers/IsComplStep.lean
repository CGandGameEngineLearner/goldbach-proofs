module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R}

theorem isComplStep {x x' : M.F} (h : L2Filtration.IsOpposite x x') {a : ℝ} (ha : x.rankMeasure {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := by
  obtain ⟨e, he, h₁, h₂⟩ := iccIff h a ha
  rw [← h₁, ← h₂]
  exact SubmoduleSystem.Sub.isComplSub he

end FiniteMassSubmoduleSystem
end ArithmeticProofFramework
