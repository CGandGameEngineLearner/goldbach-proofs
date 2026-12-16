module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles052
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow024
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow025
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop012

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box11010111 : Box 512 74 1344 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,74,1344,64⟩ radix rowTop043 rowLow073 rowTop043_ok rowLow073_ok (by decide +kernel)

theorem box11011000 : Box 293 73 1408 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,1408,64⟩ radix rowTop025 rowLow075 rowTop025_ok rowLow075_ok (by decide +kernel)

theorem box11011001 : Box 366 73 1408 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,1408,64⟩ radix rowTop031 rowLow075 rowTop031_ok rowLow075_ok (by decide +kernel)

theorem box11011010 : Box 293 73 1472 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,1472,64⟩ radix rowTop025 rowLow076 rowTop025_ok rowLow076_ok (by decide +kernel)

theorem box11011011 : Box 366 73 1472 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,1472,64⟩ radix rowTop031 rowLow076 rowTop031_ok rowLow076_ok (by decide +kernel)

theorem box11011100 : Box 439 73 1408 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,1408,64⟩ radix rowTop036 rowLow075 rowTop036_ok rowLow075_ok (by decide +kernel)

theorem box11011101 : Box 512 74 1408 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,74,1408,64⟩ radix rowTop043 rowLow075 rowTop043_ok rowLow075_ok (by decide +kernel)

theorem box11011110 : Box 439 73 1472 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,1472,64⟩ radix rowTop036 rowLow076 rowTop036_ok rowLow076_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
