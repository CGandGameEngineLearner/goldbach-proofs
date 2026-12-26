import Conjectures.CenterManuscripts.PlaneMazurBound.Inequalities
import Conjectures.CenterManuscripts.PlaneMazurBound.Level17
import Conjectures.CenterManuscripts.PlaneMazurBound.Level23
import Conjectures.CenterManuscripts.PlaneMazurBound.Level31
import Conjectures.CenterManuscripts.PlaneMazurBound.Level37
import Conjectures.CenterManuscripts.PlaneMazurBound.Level29

namespace PlaneReduction
open OAI.NumberTheory.Beal.Cyclic

theorem no_twentynine (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point) :
    addOrderOf P ≠ 29 :=
  at_twenty_nine X29.principal X29.filter29 E P

theorem below_fortyone (global : Global Shape.Local)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point)
    (hp : (addOrderOf P).Prime) : addOrderOf P < 41 :=
  Nat.lt_of_not_ge fun h => no_midrange global E P hp h (below_sixtyseven global E P hp)

theorem below_seventeen (global : Global Shape.Local)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point)
    (hp : (addOrderOf P).Prime) : addOrderOf P < 17 := by
  apply Nat.lt_of_not_ge
  intro h17
  have ht := below_fortyone global E P hp
  have cases : ∀ n ∈ Finset.Ico 17 41, Nat.Prime n →
      n = 17 ∨ n = 19 ∨ n = 23 ∨ n = 29 ∨ n = 31 ∨ n = 37 := by decide +kernel
  rcases cases _ (Finset.mem_Ico.mpr ⟨h17,ht⟩) hp with e|e|e|e|e|e
  · exact no_seventeen E P e
  · exact no_nineteen E P e
  · exact no_twentythree E P e
  · exact no_twentynine E P e
  · exact no_thirtyone E P e
  · exact no_thirtyseven E P e

end PlaneReduction
