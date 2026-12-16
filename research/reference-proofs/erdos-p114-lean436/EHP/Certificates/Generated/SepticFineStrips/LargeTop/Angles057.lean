module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles053
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow025
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow026
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow027

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box11011111 : Box 512 74 1472 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,74,1472,64⟩ radix rowTop043 rowLow076 rowTop043_ok rowLow076_ok (by decide +kernel)

theorem box11100000 : Box 293 73 1536 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,1536,64⟩ radix rowTop025 rowLow077 rowTop025_ok rowLow077_ok (by decide +kernel)

theorem box11100001 : Box 366 73 1536 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,1536,64⟩ radix rowTop031 rowLow077 rowTop031_ok rowLow077_ok (by decide +kernel)

theorem box11100010 : Box 293 73 1600 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,1600,64⟩ radix rowTop025 rowLow079 rowTop025_ok rowLow079_ok (by decide +kernel)

theorem box11100011 : Box 366 73 1600 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,1600,64⟩ radix rowTop031 rowLow079 rowTop031_ok rowLow079_ok (by decide +kernel)

theorem box1110010 : Box 439 147 1536 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,147,1536,64⟩ radix rowTop037 rowLow077 rowTop037_ok rowLow077_ok (by decide +kernel)

theorem box1110011 : Box 439 147 1600 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,147,1600,64⟩ radix rowTop037 rowLow079 rowTop037_ok rowLow079_ok (by decide +kernel)

theorem box11101000 : Box 293 73 1664 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,1664,64⟩ radix rowTop025 rowLow081 rowTop025_ok rowLow081_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
