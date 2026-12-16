module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles054
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow027
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow028

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box11101001 : Box 366 73 1664 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,1664,64⟩ radix rowTop031 rowLow081 rowTop031_ok rowLow081_ok (by decide +kernel)

theorem box1110101 : Box 293 146 1728 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,146,1728,64⟩ radix rowTop026 rowLow082 rowTop026_ok rowLow082_ok (by decide +kernel)

theorem box1110110 : Box 439 147 1664 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,147,1664,64⟩ radix rowTop037 rowLow081 rowTop037_ok rowLow081_ok (by decide +kernel)

theorem box1110111 : Box 439 147 1728 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,147,1728,64⟩ radix rowTop037 rowLow082 rowTop037_ok rowLow082_ok (by decide +kernel)

theorem box1111000 : Box 293 146 1792 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,146,1792,64⟩ radix rowTop026 rowLow083 rowTop026_ok rowLow083_ok (by decide +kernel)

theorem box1111001 : Box 293 146 1856 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,146,1856,64⟩ radix rowTop026 rowLow084 rowTop026_ok rowLow084_ok (by decide +kernel)

theorem box1111010 : Box 439 147 1792 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,147,1792,64⟩ radix rowTop037 rowLow083 rowTop037_ok rowLow083_ok (by decide +kernel)

theorem box1111011 : Box 439 147 1856 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,147,1856,64⟩ radix rowTop037 rowLow084 rowTop037_ok rowLow084_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
