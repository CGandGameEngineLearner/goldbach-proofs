module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Data
public import EHP.Certificates.SepticHeightIntegers

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

abbrev integerCell (x y j : ℕ) :=
  let s : Bin := ⟨x,y,(j:ℤ)-36⟩
  grid.septicValid 853 400 755 s (table.height s)

theorem integerCell_sound {x y j : ℕ} (ok : integerCell x y j) : valid x y j :=
  grid.septicValid_sound 853 400 755 _ _ (by decide) (by decide) (by decide) (by decide) ok

end EHP.Certificates.SepticFineStrips.LargeTop
