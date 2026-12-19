module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles024
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow027
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop007
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop005
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow028

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box01101011 : Box 73 73 1728 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,1728,64⟩ radix rowTop008 rowLow082 rowTop008_ok rowLow082_ok (by decide +kernel)

theorem box01101100 : Box 146 73 1664 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,1664,64⟩ radix rowTop014 rowLow081 rowTop014_ok rowLow081_ok (by decide +kernel)

theorem box01101101 : Box 219 74 1664 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,1664,64⟩ radix rowTop021 rowLow081 rowTop021_ok rowLow081_ok (by decide +kernel)

theorem box0110111 : Box 146 147 1728 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,147,1728,64⟩ radix rowTop015 rowLow082 rowTop015_ok rowLow082_ok (by decide +kernel)

theorem box0111000 : Box 0 146 1792 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,146,1792,64⟩ radix rowTop002 rowLow083 rowTop002_ok rowLow083_ok (by decide +kernel)

theorem box0111001 : Box 0 146 1856 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,146,1856,64⟩ radix rowTop002 rowLow084 rowTop002_ok rowLow084_ok (by decide +kernel)

theorem box0111010 : Box 146 147 1792 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,147,1792,64⟩ radix rowTop015 rowLow083 rowTop015_ok rowLow083_ok (by decide +kernel)

theorem box0111011 : Box 146 147 1856 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,147,1856,64⟩ radix rowTop015 rowLow084 rowTop015_ok rowLow084_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
