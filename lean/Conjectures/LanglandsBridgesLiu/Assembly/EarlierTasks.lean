import Conjectures.LanglandsBridgesLiu.Assembly.BoundedWindows856
import Conjectures.LanglandsBridgesLiu.Assembly.DetectionRoute
import Conjectures.LanglandsBridges.Assembly.LiuV4.VerifyRoutes
namespace LiuGlobalTransfer
set_option maxHeartbeats 62000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 300000

theorem detectionFromShells (a : Current4) (b : Current5) (c : Current6) : FiniteDetection :=
  finiteByPointwise (pointwiseByTests adelicLevelsProved
    (ellipticByShells adelicLevelsProved a b) c)

theorem detectionFromPeriods (a : CuspGeometry) (b : Current5) (c : Current6) : FiniteDetection :=
  finiteByPointwise (pointwiseByTests adelicLevelsProved
    (ellipticByEquations adelicLevelsProved a b) c)

theorem detectionFromDegrees (a : DegreeTask) (b : Current5) (c : Current6) : FiniteDetection :=
  detectionFromShells (shellsByDegrees a) b c

theorem reciprocityFromSpectralTests (geometry : Current4 ∨ CuspGeometry ∨ DegreeTask)
    (ell : Current5) (nonell : Current6) : SharpReciprocityV4 := by
  apply reciprocityFromDetection
  rcases geometry with a | a | a
  · exact detectionFromShells a ell nonell
  · exact detectionFromPeriods a ell nonell
  · exact detectionFromDegrees a ell nonell

theorem bothFromEarlierTasks (compare : DeskComparison) (source : BoundedCharacters)
    (detect : FiniteDetection) : DirectTransferV4 ∧ SharpReciprocityV4 :=
  bothOfComparisonBounded compare source (rootedFromDetection detect)

#print axioms detectionFromShells
#print axioms detectionFromPeriods
#print axioms detectionFromDegrees
#print axioms reciprocityFromSpectralTests
#print axioms bothFromEarlierTasks
theorem comparisonBinding : DeskComparison = ModelComparison := rfl

theorem jointWithAlternatives
    (level : DeskCurrent1 ∨ ModelComparison ∨ AutoTask ∨ DominantIntegralTask)
    (source : DeskCurrent3 ∨ BoundedCharacters ∨
      ((CuspTraceTask ∨ FiniteCentralTask) ∧ (SupportTask ∨ SupportInclusionTask)))
    (target : DeskRootedTask ∨ FiniteDetection ∨
      ((EllipticTask ∨ FiniteEll) ∧ (InductionTask ∨ EisensteinTask)) ∨
      ((Current4 ∨ CuspGeometry ∨ DegreeTask) ∧ Current5 ∧ Current6)) :
    DirectTransferV4 ∧ SharpReciprocityV4 := by
  apply bothFromPublished
  · rcases level with h|h|h|h
    · exact h
    · exact levelsFromComparison h
    · exact integralByAuto h
    · exact integralOfDominant h
  · rcases source with h|h|⟨c,s⟩
    · exact h
    · exact windowsOfBounded h
    · have cusp := c.elim id cuspOnFiniteCentral
      apply traceSuffices
      exact s.elim (tracePair cusp) (traceBySupportInclusion cusp)
  · rcases target with h|h|⟨ell,lift⟩|⟨geo,b,c⟩
    · exact h
    · exact rootedFromDetection h
    · exact rootedByLevi (ell.elim id ellipticOnFinite)
        (lift.elim id inductionByEisenstein)
    · apply rootedFromDetection
      exact geo.elim (fun a => detectionFromShells a b c)
        (fun rest => rest.elim (fun a => detectionFromPeriods a b c)
          (fun a => detectionFromDegrees a b c))

#print axioms comparisonBinding
#print axioms jointWithAlternatives
end LiuGlobalTransfer
