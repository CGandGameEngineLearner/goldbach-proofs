import Mathlib
import Conjectures.TriangleLogSaving.Oh05.Coverage
import Conjectures.TriangleLogSaving.Oh05.Separation
import Conjectures.TriangleLogSaving.Oh05.Rank
import Conjectures.TriangleLogSaving.Oh05.Normals0
import Conjectures.TriangleLogSaving.Oh05.Normals1
import Conjectures.TriangleLogSaving.Oh05.Normals2
import Conjectures.TriangleLogSaving.Oh05.Normals3
import Conjectures.TriangleLogSaving.Oh05.Normals4
import Conjectures.TriangleLogSaving.Oh05.Normals5
import Conjectures.TriangleLogSaving.Oh05.Normals6
import Conjectures.TriangleLogSaving.Oh05.Normals7

namespace Summit
open Finset

namespace Gale
theorem tested (k : ℕ) (hk : k < 1678) : eval (Cover.frame k) = true := by
  by_cases h210 : k < 210
  · exact Cover.check_sound checked0 (by omega) h210
  by_cases h420 : k < 420
  · exact Cover.check_sound checked210 (by omega) h420
  by_cases h630 : k < 630
  · exact Cover.check_sound checked420 (by omega) h630
  by_cases h840 : k < 840
  · exact Cover.check_sound checked630 (by omega) h840
  by_cases h1050 : k < 1050
  · exact Cover.check_sound checked840 (by omega) h1050
  by_cases h1260 : k < 1260
  · exact Cover.check_sound checked1050 (by omega) h1260
  by_cases h1470 : k < 1470
  · exact Cover.check_sound checked1260 (by omega) h1470
  exact Cover.check_sound checked1470 (by omega) hk
end Gale

/-- Any family of mutually meeting active rows fits into four slots.
Nested readings combine within a slot. The five integral dual relations
annihilate these four coefficients and the possible erased reading. -/
theorem intersecting {m d : ℕ → ℝ} {e : ℕ} (he : e ∈ I) (h : Scene e m d)
    (meet : ∀ i ∈ active e d, ∀ j ∈ active e d, (row i ∩ row j).Nonempty) :
    ∀ x ∈ D, d x = 0 := by
  obtain ⟨f,sub,valid,ok⟩ := Cover.coverage Gale.eval Gale.tested (active e d)
    (fun _ hi => active_label hi) meet
  exact full_rank (Gale.projected he h sub valid ok)

end Summit
