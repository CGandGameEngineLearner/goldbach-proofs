module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles021
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop007
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow023
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow024
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow025
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop002

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0101010101 : Box 256 37 1280 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨256,37,1280,32⟩ radix rowTop023 rowLow070 rowTop023_ok rowLow070_ok (by decide +kernel)

theorem box010101011 : Box 219 74 1312 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,1312,32⟩ radix rowTop021 rowLow071 rowTop021_ok rowLow071_ok (by decide +kernel)

theorem box01010110 : Box 146 73 1344 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,1344,64⟩ radix rowTop014 rowLow073 rowTop014_ok rowLow073_ok (by decide +kernel)

theorem box01010111 : Box 219 74 1344 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,1344,64⟩ radix rowTop021 rowLow073 rowTop021_ok rowLow073_ok (by decide +kernel)

theorem box01011000 : Box 0 73 1408 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,1408,64⟩ radix rowTop001 rowLow075 rowTop001_ok rowLow075_ok (by decide +kernel)

theorem box01011001 : Box 73 73 1408 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,1408,64⟩ radix rowTop008 rowLow075 rowTop008_ok rowLow075_ok (by decide +kernel)

theorem box01011010 : Box 0 73 1472 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,1472,64⟩ radix rowTop001 rowLow076 rowTop001_ok rowLow076_ok (by decide +kernel)

theorem box01011011 : Box 73 73 1472 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,1472,64⟩ radix rowTop008 rowLow076 rowTop008_ok rowLow076_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
