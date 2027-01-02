import Conjectures.LanglandsBridgesLiu.Assembly.InnerWindows856
import Conjectures.LanglandsBridgesLiu.Assembly.EarlierTasks
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism

namespace LiuGlobalTransfer
set_option maxHeartbeats 78000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 300000

theorem recoveredAuto : AutoTask :=
  Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism

theorem provedLevels : DeskCurrent1 :=
  integralByAuto recoveredAuto

theorem provedConjugacy : IntegralConjugacy :=
  integralByPolynomials provedLevels

theorem directOnTwo (source : DeskCurrent3) (target : DeskRootedTask) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  bothFromPublished provedLevels source target

theorem sharpOnTwo (source : DeskCurrent3) (target : DeskRootedTask) :
    SharpTransferV4 ∧ SharpReciprocityV4 :=
  sharpOnThree provedLevels source target

theorem bothByParametersAndDetection (source : InnerParameter) (target : FiniteDetection) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  directOnTwo (windowsOfInner source) (rootedFromDetection target)

theorem bothByRemainingRoutes
    (source : DeskCurrent3 ∨ InnerParameter ∨ Interpolation ∨ BoundedCharacters ∨
      ((CuspTraceTask ∨ FiniteCentralTask) ∧ (SupportTask ∨ SupportInclusionTask)))
    (target : DeskRootedTask ∨ FiniteDetection ∨
      ((EllipticTask ∨ FiniteEll) ∧ (InductionTask ∨ EisensteinTask)) ∨
      ((Current4 ∨ CuspGeometry ∨ DegreeTask) ∧ Current5 ∧ Current6)) :
    DirectTransferV4 ∧ SharpReciprocityV4 := by
  refine jointWithAlternatives (.inl provedLevels) ?_ target
  rcases source with s | s | s | s | s
  · exact .inl s
  · exact .inl (windowsOfInner s)
  · exact .inl (windowsOfInterpolation s)
  · exact .inr (.inl s)
  · exact .inr (.inr s)

#print axioms recoveredAuto
#print axioms provedLevels
#print axioms provedConjugacy
#print axioms directOnTwo
#print axioms sharpOnTwo
#print axioms bothByParametersAndDetection
#print axioms bothByRemainingRoutes
end LiuGlobalTransfer
