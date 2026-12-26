import Conjectures.TriangleLogSaving.Oo02.Mass

namespace OO02
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

def checkWitness (t : Bool) (i : ℕ) : Bool :=
  let bank := if t then bankTrue else bankFalse
  bank[i]?.any fun v => patterns[v.1]?.any fun p => certifyBad t i p v.2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 240000000 in
lemma checkedWitness (t : Bool) :
    (List.range (size t)).all (checkWitness t) = true := by
  cases t <;> decide +kernel

lemma bad_all (t : Bool) (i : ℕ) (hi : i < size t) : ¬ works t (block t i) := by
  have h := List.all_eq_true.mp (checkedWitness t) i (List.mem_range.mpr hi)
  simp only [checkWitness,Option.any_eq_true] at h
  obtain ⟨v,_,p,hp,hc⟩ := h
  exact bad (List.mem_of_getElem? hp) hc

end
end OO02
