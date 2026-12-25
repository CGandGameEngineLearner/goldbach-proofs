import Mathlib
import Conjectures.Bsd.ClosureUpperAssemblyBalletV5

noncomputable section

open Conjectures.Bsd.UpperAssemblyBalletV5.Pillars

theorem Conjectures.Bsd.UpperCollRichTicketStitch :
    (Conjectures.Bsd.UpperAssemblyBalletV5.Pillars.CollRichTicketStitch) := by
  intro I E _ _ S θ L leg Ticket Takes Demo h1 h2 h3
  constructor
  · apply h2
    apply h1
    intro i hrank
    exact (leg.rank hrank).2 i
  · intro i
    exact h3 i (leg.pairs i)
