import Conjectures.TriangleLogSaving.Ot02.EndFacts
import Conjectures.TriangleLogSaving.Ot02.Rules

namespace OT02.Deduce
open Finset

/- The leaf may exhibit a parity violation or verify the required
   classification directly from the signed sum of the cut. -/
def reject (i m : ℕ) : Bool :=
  if i < 4 then
    match laws4[i]? with
    | none => false
    | some w => oddPart (m &&& w)
  else allowed m (charge m)

theorem live {X : Finset ℕ} (hx : X ⊆ D) (h : ok X)
    (o : allowed (mark X) (total X) ≠ true) : ∀ i, reject i (mark X) = false := by
  intro i
  unfold reject
  split
  · split
    · rfl
    · rename_i w hw
      exact odd_false hx h w (List.mem_of_getElem? hw)
  rw [charge_spec hx]
  exact Bool.eq_false_iff.mpr o

end OT02.Deduce
