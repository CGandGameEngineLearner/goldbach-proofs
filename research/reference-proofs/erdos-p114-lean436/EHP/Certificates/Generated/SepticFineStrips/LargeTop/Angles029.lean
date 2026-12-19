module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles025
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow028
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop005
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop010

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0111100 : Box 0 146 1920 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,146,1920,64⟩ radix rowTop002 rowLow085 rowTop002_ok rowLow085_ok (by decide +kernel)

theorem box0111101 : Box 0 146 1984 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,146,1984,64⟩ radix rowTop002 rowLow086 rowTop002_ok rowLow086_ok (by decide +kernel)

theorem box0111110 : Box 146 147 1920 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,147,1920,64⟩ radix rowTop015 rowLow085 rowTop015_ok rowLow085_ok (by decide +kernel)

theorem box0111111 : Box 146 147 1984 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,147,1984,64⟩ radix rowTop015 rowLow086 rowTop015_ok rowLow086_ok (by decide +kernel)

theorem box10000000 : Box 293 73 0 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,0,64⟩ radix rowTop025 rowLow000 rowTop025_ok rowLow000_ok (by decide +kernel)

theorem box10000001 : Box 293 73 64 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,64,64⟩ radix rowTop025 rowLow001 rowTop025_ok rowLow001_ok (by decide +kernel)

theorem box10000010 : Box 366 73 0 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,0,64⟩ radix rowTop031 rowLow000 rowTop031_ok rowLow000_ok (by decide +kernel)

theorem box10000011 : Box 366 73 64 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,64,64⟩ radix rowTop031 rowLow001 rowTop031_ok rowLow001_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
