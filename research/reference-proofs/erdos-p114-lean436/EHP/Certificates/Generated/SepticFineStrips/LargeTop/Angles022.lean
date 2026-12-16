module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles018
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow020
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop007
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow021
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow022
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop005

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box010011000 : Box 146 73 1152 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,1152,32⟩ radix rowTop014 rowLow060 rowTop014_ok rowLow060_ok (by decide +kernel)

theorem box010011001 : Box 146 73 1184 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,1184,32⟩ radix rowTop014 rowLow062 rowTop014_ok rowLow062_ok (by decide +kernel)

theorem box010011010 : Box 219 74 1152 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,1152,32⟩ radix rowTop021 rowLow060 rowTop021_ok rowLow060_ok (by decide +kernel)

theorem box010011011 : Box 219 74 1184 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,1184,32⟩ radix rowTop021 rowLow062 rowTop021_ok rowLow062_ok (by decide +kernel)

theorem box010011100 : Box 146 73 1216 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,1216,32⟩ radix rowTop014 rowLow064 rowTop014_ok rowLow064_ok (by decide +kernel)

theorem box0100111010 : Box 146 36 1248 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,36,1248,32⟩ radix rowTop013 rowLow068 rowTop013_ok rowLow068_ok (by decide +kernel)

theorem box0100111011 : Box 182 37 1248 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨182,37,1248,32⟩ radix rowTop017 rowLow068 rowTop017_ok rowLow068_ok (by decide +kernel)

theorem box010011110 : Box 219 74 1216 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,1216,32⟩ radix rowTop021 rowLow064 rowTop021_ok rowLow064_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
