module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles023
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow026
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow025
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop007
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow027

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box01100011 : Box 73 73 1600 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,1600,64⟩ radix rowTop008 rowLow079 rowTop008_ok rowLow079_ok (by decide +kernel)

theorem box01100100 : Box 146 73 1536 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,1536,64⟩ radix rowTop014 rowLow077 rowTop014_ok rowLow077_ok (by decide +kernel)

theorem box01100101 : Box 219 74 1536 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,1536,64⟩ radix rowTop021 rowLow077 rowTop021_ok rowLow077_ok (by decide +kernel)

theorem box01100110 : Box 146 73 1600 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,1600,64⟩ radix rowTop014 rowLow079 rowTop014_ok rowLow079_ok (by decide +kernel)

theorem box01100111 : Box 219 74 1600 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,1600,64⟩ radix rowTop021 rowLow079 rowTop021_ok rowLow079_ok (by decide +kernel)

theorem box01101000 : Box 0 73 1664 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,1664,64⟩ radix rowTop001 rowLow081 rowTop001_ok rowLow081_ok (by decide +kernel)

theorem box01101001 : Box 73 73 1664 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,1664,64⟩ radix rowTop008 rowLow081 rowTop008_ok rowLow081_ok (by decide +kernel)

theorem box01101010 : Box 0 73 1728 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,1728,64⟩ radix rowTop001 rowLow082 rowTop001_ok rowLow082_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
