import Conjectures.TriangleLogSaving.Lc06.Model
import Conjectures.TriangleLogSaving.Lc06.LData

namespace LC06

def Upper (W : Bits → Finset ℕ) (s : Bool) : Prop :=
  ∀ b : Bits,
    C (W b) 119316825 = bit 0 b + bit 1 b ∧
    C (W b) 159126650 = bit 2 b ∧
    C (W b) 1076357665 = bit 3 b ∧
    C (W b) 565517316 = bit 4 b ∧
    C (W b) 1641874981 = bit 3 b * bit 4 b ∧
    (s = true → C (W b) 786854220 = bit 0 b * bit 2 b + bit 1 b)

end LC06
