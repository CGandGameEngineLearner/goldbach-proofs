import Conjectures.Collatz.AffineEntryTable.LogRatioJetAmpleness
import Conjectures.EmberEdisonNumberTheory.OpenAIPiExponent.OAI.NumberTheory.PiExponent.Ampleness.BlowupJetSurjectivityComplete

/- Copyright 2026 Rohit Kumar Jha. Apache License 2.0.
Ported from log23-measure v1, LogarithmExtension/LogRatioJetSurjectivity.lean.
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

theorem eventual_jetRestriction_surjective :
    ∃ N, ∀ n, N ≤ n → Function.Surjective
      (jetRestriction (centerIdeal d) (hyperplane d) n) := by
  exact eventual_blowup_jetRestriction_surjective
    (compactificationStructureMap d) (centerIdeal d) (hyperplane d) (blowupBundle_ample d)

theorem eventually_jetRestriction_surjective :
    ∀ᶠ n in Filter.atTop, Function.Surjective
      (jetRestriction (centerIdeal d) (hyperplane d) n) := by
  obtain ⟨N,hN⟩ := eventual_jetRestriction_surjective d
  exact Filter.eventually_atTop.mpr ⟨N,hN⟩

end
end JetSurjectivity

end LogarithmExtension.LogRatio
