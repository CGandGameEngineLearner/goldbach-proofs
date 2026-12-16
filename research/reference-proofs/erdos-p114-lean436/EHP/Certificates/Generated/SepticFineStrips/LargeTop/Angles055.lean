module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles051
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow023
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop011
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow024
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop014

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1101001010 : Box 366 36 1312 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,36,1312,32⟩ radix rowTop030 rowLow071 rowTop030_ok rowLow071_ok (by decide +kernel)

theorem box1101001011 : Box 402 37 1312 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨402,37,1312,32⟩ radix rowTop033 rowLow071 rowTop033_ok rowLow071_ok (by decide +kernel)

theorem box11010011 : Box 366 73 1344 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,1344,64⟩ radix rowTop031 rowLow073 rowTop031_ok rowLow073_ok (by decide +kernel)

theorem box110101000 : Box 439 73 1280 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,1280,32⟩ radix rowTop036 rowLow070 rowTop036_ok rowLow070_ok (by decide +kernel)

theorem box110101001 : Box 439 73 1312 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,1312,32⟩ radix rowTop036 rowLow071 rowTop036_ok rowLow071_ok (by decide +kernel)

theorem box11010101 : Box 439 73 1344 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,1344,64⟩ radix rowTop036 rowLow073 rowTop036_ok rowLow073_ok (by decide +kernel)

theorem box110101100 : Box 512 74 1280 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,74,1280,32⟩ radix rowTop043 rowLow070 rowTop043_ok rowLow070_ok (by decide +kernel)

theorem box110101101 : Box 512 74 1312 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,74,1312,32⟩ radix rowTop043 rowLow071 rowTop043_ok rowLow071_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
