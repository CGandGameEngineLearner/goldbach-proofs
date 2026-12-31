
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.AlcoveLength
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Tactic.Group


namespace LanglandsGroups.HigherRankBT.Hecke

open Weyl

variable {n : ℕ} {G : Type*} [Group G] (I : Subgroup G) (m : Extended n →* G)

/-- The actual double coset, written as a predicate to expose its two multipliers. -/
def Cell (w : Extended n) (g : G) : Prop :=
  ∃ a ∈ I, ∃ b ∈ I, g = a * m w * b

theorem cell_iff (w : Extended n) (g : G) :
    Cell I m w g ↔ g ∈ DoubleCoset.doubleCoset (m w) I I :=
  DoubleCoset.mem_doubleCoset.symm

end LanglandsGroups.HigherRankBT.Hecke
