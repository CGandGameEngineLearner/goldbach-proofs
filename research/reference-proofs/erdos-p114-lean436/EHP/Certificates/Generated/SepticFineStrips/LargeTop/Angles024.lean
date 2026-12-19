module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles020
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow024
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow023
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop005
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop006

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box010100100 : Box 0 73 1344 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,1344,32⟩ radix rowTop001 rowLow072 rowTop001_ok rowLow072_ok (by decide +kernel)

theorem box010100101 : Box 0 73 1376 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,1376,32⟩ radix rowTop001 rowLow074 rowTop001_ok rowLow074_ok (by decide +kernel)

theorem box01010011 : Box 73 73 1344 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,1344,64⟩ radix rowTop008 rowLow073 rowTop008_ok rowLow073_ok (by decide +kernel)

theorem box0101010000 : Box 146 36 1280 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,36,1280,32⟩ radix rowTop013 rowLow070 rowTop013_ok rowLow070_ok (by decide +kernel)

theorem box0101010001 : Box 146 36 1312 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,36,1312,32⟩ radix rowTop013 rowLow071 rowTop013_ok rowLow071_ok (by decide +kernel)

theorem box0101010010 : Box 182 37 1280 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨182,37,1280,32⟩ radix rowTop017 rowLow070 rowTop017_ok rowLow070_ok (by decide +kernel)

theorem box0101010011 : Box 182 37 1312 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨182,37,1312,32⟩ radix rowTop017 rowLow071 rowTop017_ok rowLow071_ok (by decide +kernel)

theorem box0101010100 : Box 219 37 1280 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,37,1280,32⟩ radix rowTop020 rowLow070 rowTop020_ok rowLow070_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
