module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles049
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow020
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow021
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow022
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop014

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box11001001 : Box 366 73 1152 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,1152,64⟩ radix rowTop031 rowLow061 rowTop031_ok rowLow061_ok (by decide +kernel)

theorem box110010100 : Box 293 73 1216 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,1216,32⟩ radix rowTop025 rowLow064 rowTop025_ok rowLow064_ok (by decide +kernel)

theorem box110010101 : Box 293 73 1248 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,1248,32⟩ radix rowTop025 rowLow068 rowTop025_ok rowLow068_ok (by decide +kernel)

theorem box110010110 : Box 366 73 1216 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,1216,32⟩ radix rowTop031 rowLow064 rowTop031_ok rowLow064_ok (by decide +kernel)

theorem box110010111 : Box 366 73 1248 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,1248,32⟩ radix rowTop031 rowLow068 rowTop031_ok rowLow068_ok (by decide +kernel)

theorem box11001100 : Box 439 73 1152 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,1152,64⟩ radix rowTop036 rowLow061 rowTop036_ok rowLow061_ok (by decide +kernel)

theorem box11001101 : Box 512 74 1152 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,74,1152,64⟩ radix rowTop043 rowLow061 rowTop043_ok rowLow061_ok (by decide +kernel)

theorem box110011100 : Box 439 73 1216 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,1216,32⟩ radix rowTop036 rowLow064 rowTop036_ok rowLow064_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
