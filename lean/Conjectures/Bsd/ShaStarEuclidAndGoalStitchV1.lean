import Mathlib
import Conjectures.Bsd.ClosureShaStarEuclidGoalV1

noncomputable section

open Conjectures.Bsd.ShaStarEuclidGoalV1
open Conjectures.Bsd.ShaAvInitialBaseV1
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

theorem Conjectures.Bsd.ShaStarEuclidAndGoalStitchV1 :
    (Conjectures.Bsd.ShaStarEuclidGoalV1.StarEuclidAndGoalStitchProp) := by
  refine ⟨?_, ?_⟩
  · intro hB hHw
    intro E _ _ _
    obtain ⟨p, hp⟩ := hHw.exists_price (Module.finrank ℝ E)
    let f := (stdOrthonormalBasis ℝ E).repr
    let p' := p.pull f
    obtain ⟨q, hq⟩ := hB p'
    refine ⟨q, ?_⟩
    intro x y
    rw [hq x y, Price.d_pull, hp]
    exact f.isometry.dist_eq x y
  · intro hHw hEucl hFlats hGrow hGoal
    exact ⟨hEucl hHw, hGoal (hEucl hHw) hFlats hGrow⟩
