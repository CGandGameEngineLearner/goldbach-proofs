import Conjectures.TriangleLogSaving.Oh04.Old
namespace RH
open Finset OE OI
open scoped Classical

def lost : Finset ℕ := {21,22,44,96,102,122}
def keep := I \ lost
def old := keep.image row
noncomputable def pool := D.powerset.filter fun U =>
  U.Nonempty ∧ U.card ≤ 85 ∧ U ∉ old ∧ valid (insert U old)

theorem row_inj : Set.InjOn row (↑keep : Set ℕ) := by
  intro i hi j hj
  exact row_inj_lt (mem_range.mp (mem_sdiff.mp hi).1) (mem_range.mp (mem_sdiff.mp hj).1)

theorem keep_card : keep.card = 169 := by
  have hs : lost ⊆ I := by
    intro i hi
    simp only [lost,mem_insert,mem_singleton] at hi
    apply mem_range.mpr
    omega
  rw [keep,card_sdiff_of_subset hs,I,card_range,show lost.card = 6 by decide +kernel]

theorem old_card : old.card = 169 := by rw [old,card_image_of_injOn row_inj,keep_card]

end RH
