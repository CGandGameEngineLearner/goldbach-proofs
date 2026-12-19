module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles022
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow025
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop007
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow026

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box01011100 : Box 146 73 1408 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,1408,64⟩ radix rowTop014 rowLow075 rowTop014_ok rowLow075_ok (by decide +kernel)

theorem box01011101 : Box 219 74 1408 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,1408,64⟩ radix rowTop021 rowLow075 rowTop021_ok rowLow075_ok (by decide +kernel)

theorem box01011110 : Box 146 73 1472 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,1472,64⟩ radix rowTop014 rowLow076 rowTop014_ok rowLow076_ok (by decide +kernel)

theorem box01011111 : Box 219 74 1472 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,1472,64⟩ radix rowTop021 rowLow076 rowTop021_ok rowLow076_ok (by decide +kernel)

theorem box01100000 : Box 0 73 1536 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,1536,64⟩ radix rowTop001 rowLow077 rowTop001_ok rowLow077_ok (by decide +kernel)

theorem box01100001 : Box 73 73 1536 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,1536,64⟩ radix rowTop008 rowLow077 rowTop008_ok rowLow077_ok (by decide +kernel)

theorem box011000100 : Box 0 73 1600 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,1600,32⟩ radix rowTop001 rowLow078 rowTop001_ok rowLow078_ok (by decide +kernel)

theorem box011000101 : Box 0 73 1632 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,1632,32⟩ radix rowTop001 rowLow080 rowTop001_ok rowLow080_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
