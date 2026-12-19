module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Data
public import EHP.Certificates.SexticHeightIntegers

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

abbrev integerCell (x y j : ℕ) :=
  let s : Bin := ⟨x,y,(j:ℤ)-32⟩
  grid.sexticValid 786 750 575 600 s (table.height s)

theorem integerCell_sound {x y j : ℕ} (ok : integerCell x y j) : valid x y j :=
  grid.sexticValid_sound 786 750 575 600 _ _ (by decide) (by decide) (by decide) (by decide) ok

end EHP.Certificates.SexticLinearStrips.MiddleFourth
