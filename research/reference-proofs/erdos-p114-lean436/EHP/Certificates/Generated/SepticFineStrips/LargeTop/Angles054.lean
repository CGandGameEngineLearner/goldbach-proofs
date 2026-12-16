module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles050
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow022
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow021
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow023
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop009
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow024
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop010

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box110011101 : Box 439 73 1248 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,1248,32⟩ radix rowTop036 rowLow068 rowTop036_ok rowLow068_ok (by decide +kernel)

theorem box11001111 : Box 512 74 1216 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,74,1216,64⟩ radix rowTop043 rowLow065 rowTop043_ok rowLow065_ok (by decide +kernel)

theorem box1101000000 : Box 293 36 1280 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,36,1280,32⟩ radix rowTop024 rowLow070 rowTop024_ok rowLow070_ok (by decide +kernel)

theorem box1101000001 : Box 329 37 1280 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨329,37,1280,32⟩ radix rowTop028 rowLow070 rowTop028_ok rowLow070_ok (by decide +kernel)

theorem box1101000010 : Box 293 36 1312 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,36,1312,32⟩ radix rowTop024 rowLow071 rowTop024_ok rowLow071_ok (by decide +kernel)

theorem box1101000011 : Box 329 37 1312 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨329,37,1312,32⟩ radix rowTop028 rowLow071 rowTop028_ok rowLow071_ok (by decide +kernel)

theorem box11010001 : Box 293 73 1344 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,1344,64⟩ radix rowTop025 rowLow073 rowTop025_ok rowLow073_ok (by decide +kernel)

theorem box110100100 : Box 366 73 1280 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,1280,32⟩ radix rowTop031 rowLow070 rowTop031_ok rowLow070_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
