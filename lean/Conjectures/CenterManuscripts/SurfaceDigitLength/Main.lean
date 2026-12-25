import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitLength.SurfaceCore.Statement
import Conjectures.CenterManuscripts.SurfaceDigitLength.Assembly

/-!
Top-level reduction: `SurfaceCore.Thm21` (registered core statement) plus the section 3
work `Sec3` (manuscript Lemmas orbit25 and growth25, the shear (shear25), and the change of
variables to the shape of `DigitCore`) gives the task.

`Sec3` is the remaining work of this task; see PLAN.md and STATUS.md.
-/

namespace SurfaceDigitLength

/-- Section 3 of the manuscript, on top of the core data. -/
def Sec3 : Prop :=
  ∀ (W : ℕ → Prop) (D : SurfaceCore.Data), D.Good W → DigitCore W

theorem target_of_thm21 (h21 : SurfaceCore.Thm21) (h3 : Sec3) : Target := by
  apply target_of_core
  intro W hW
  obtain ⟨D, hD⟩ := h21 W hW.1
  exact h3 W D hD

end SurfaceDigitLength
