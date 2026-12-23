import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests

/-!
The underlying rail definitions are from openai/math, commit
25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/RankCircuits/Window/Rail/Basic.lean (Apache-2.0).
Related proof in the verified port, ClosureHwCelltestsRadial/Part1.lean,
at Goldbach-Proofs commit 2bc6dd772f25b283ad1b913a413e4ebc7b2012a4.
The direct restriction argument below uses only the permitted definitions.
-/
open MeasureTheory
open Conjectures.Bsd.SeedTests.Window

theorem Conjectures.Bsd.ClosureHwRailStripMarginal : (∀ (d θ : ℝ) (R : Conjectures.Bsd.SeedTests.Window.Rail d θ) (s : Set ℝ), MeasurableSet s → MeasureTheory.MeasurePreserving (fun z : Conjectures.Bsd.SeedTests.Window.RailPoint => (z.1, z.2.1)) (R.strip s) ((MeasureTheory.volume.restrict s).prod Conjectures.Bsd.SeedTests.Window.gauss)) := by
  intro d θ R s hs
  have h := R.marginal.restrict_preimage (hs.preimage measurable_fst)
  have hprod :
      (volume.prod gauss).restrict (Prod.fst ⁻¹' s) =
      (volume.restrict s).prod gauss := by
    rw [show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set ℝ) by ext; simp,
      ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hprod] at h
  exact h
