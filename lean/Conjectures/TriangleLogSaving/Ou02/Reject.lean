import Conjectures.TriangleLogSaving.Ou02.EndFacts

namespace OU02.Deduce
open Finset

/- A completed assignment can be rejected by one of two erased-pair
   witnesses, one of the four parity laws, or membership in the final list. -/
def reject (i m : ℕ) : Bool :=
  if i < 2 then charge i m == 0
  else if i < 6 then
    match laws4[i-2]? with
    | none => false
    | some w => oddPart (m &&& w)
  else tops.contains m

theorem live {X : Finset ℕ} (hx : X ⊆ D) (h : ok X)
    (o : ∀ i : ℕ, i < 2 → ∑ x ∈ X, weight i x ≠ 0)
    (nt : mark X ∉ tops) : ∀ i, reject i (mark X) = false := by
  intro i
  unfold reject
  split
  · rename_i e
    rw [charge_spec i hx]
    exact beq_eq_false_iff_ne.mpr (o i e)
  split
  · split
    · rfl
    · rename_i w hw
      exact odd_false hx h w (List.mem_of_getElem? hw)
  exact Bool.eq_false_iff.mpr fun yes => nt (List.contains_iff_mem.mp yes)

end OU02.Deduce
