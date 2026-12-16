module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles019
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop006
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow022
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop007
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow023
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop001
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop003

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0100111110 : Box 219 37 1248 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,37,1248,32⟩ radix rowTop020 rowLow068 rowTop020_ok rowLow068_ok (by decide +kernel)

theorem box0100111111 : Box 256 37 1248 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨256,37,1248,32⟩ radix rowTop023 rowLow068 rowTop023_ok rowLow068_ok (by decide +kernel)

theorem box0101000000 : Box 0 36 1280 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,36,1280,32⟩ radix rowTop000 rowLow070 rowTop000_ok rowLow070_ok (by decide +kernel)

theorem box0101000001 : Box 36 37 1280 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨36,37,1280,32⟩ radix rowTop004 rowLow070 rowTop004_ok rowLow070_ok (by decide +kernel)

theorem box010100001 : Box 0 73 1312 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,1312,32⟩ radix rowTop001 rowLow071 rowTop001_ok rowLow071_ok (by decide +kernel)

theorem box0101000100 : Box 73 36 1280 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,36,1280,32⟩ radix rowTop007 rowLow070 rowTop007_ok rowLow070_ok (by decide +kernel)

theorem box0101000101 : Box 109 37 1280 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨109,37,1280,32⟩ radix rowTop011 rowLow070 rowTop011_ok rowLow070_ok (by decide +kernel)

theorem box010100011 : Box 73 73 1312 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,1312,32⟩ radix rowTop008 rowLow071 rowTop008_ok rowLow071_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
