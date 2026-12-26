import Conjectures.TriangleLogSaving.Ow05.Inventory

namespace F.Cup.PB06
open Finset

/-- Pick the smaller side of the cut encoded by the inventory entry. -/
def normRow (i : ℕ) : Finset ℕ :=
  if (paint (extra i)).card ≤ 85 then paint (extra i) else D \ paint (extra i)

end F.Cup.PB06
