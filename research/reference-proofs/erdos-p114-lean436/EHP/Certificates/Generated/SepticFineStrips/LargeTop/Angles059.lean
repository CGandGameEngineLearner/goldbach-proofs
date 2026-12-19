module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles055
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow028
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop014

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1111100 : Box 293 146 1920 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,146,1920,64⟩ radix rowTop026 rowLow085 rowTop026_ok rowLow085_ok (by decide +kernel)

theorem box1111101 : Box 293 146 1984 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,146,1984,64⟩ radix rowTop026 rowLow086 rowTop026_ok rowLow086_ok (by decide +kernel)

theorem box1111110 : Box 439 147 1920 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,147,1920,64⟩ radix rowTop037 rowLow085 rowTop037_ok rowLow085_ok (by decide +kernel)

theorem box11111110 : Box 439 73 1984 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,1984,64⟩ radix rowTop036 rowLow086 rowTop036_ok rowLow086_ok (by decide +kernel)

theorem box11111111 : Box 512 74 1984 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,74,1984,64⟩ radix rowTop043 rowLow086 rowTop043_ok rowLow086_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
