import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Reduction
import Conjectures.CenterManuscripts.FieldSelmerCardinality

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical


theorem countLaw : CountLaw := by
  intro K _ _ E hE m hm
  exact FieldSelmerCardinality K E m hm

theorem from_selmer (h : Orders) : Target := via_orders h countLaw

end
end PRank
