import Conjectures.Collatz.AffineEntryTable.LogRatioBlowupAmple
import Conjectures.EmberEdisonNumberTheory.OpenAIPiExponent.OAI.NumberTheory.PiExponent.Ampleness.GlobalBlowupJetSurjectivity

/- Copyright 2026 Rohit Kumar Jha. Apache License 2.0.
Ported from log23-measure v1, LogarithmExtension/LogRatioJetAmpleness.lean.
Modified for 4.36 and Goldbach by Astra. Changed module paths,
diagnostics, local declarations and proofs as needed. Source and
attribution are recorded in the BasinAffineFit entry module. -/

/-! Adapted from the upstream pi geometry wrappers (Apache-2.0).
The inputs here are explicit two-base `GeometryData`. -/

namespace LogarithmExtension.LogRatio
open OAI OAI.PiExponent OAI.PiExponentApprox

namespace JetSurjectivity
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open BlowupGeometry PiExponent.BlowupJetSurjectivity

variable (d : GeometryData)

theorem blowupBundle_ample :
    (blowupBundle (centerIdeal d) (hyperplane d)).IsAmple := by
  apply PiExponent.AmpleIso.isAmple_of_sheaf_iso (interpolationBundle d)
    (blowupBundle (centerIdeal d) (hyperplane d))
    (moduleTensorComm (A d).sheaf (J d).sheaf)
  exact interpolationBundle_ample d

end
end JetSurjectivity

end LogarithmExtension.LogRatio
