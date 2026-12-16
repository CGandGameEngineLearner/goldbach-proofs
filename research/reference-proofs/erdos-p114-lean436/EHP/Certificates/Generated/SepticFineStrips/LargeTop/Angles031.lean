module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles027
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow001
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop010

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10001100 : Box 439 73 128 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,128,64⟩ radix rowTop036 rowLow002 rowTop036_ok rowLow002_ok (by decide +kernel)

theorem box10001101 : Box 512 74 128 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,74,128,64⟩ radix rowTop043 rowLow002 rowTop043_ok rowLow002_ok (by decide +kernel)

theorem box10001110 : Box 439 73 192 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,192,64⟩ radix rowTop036 rowLow003 rowTop036_ok rowLow003_ok (by decide +kernel)

theorem box10001111 : Box 512 74 192 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,74,192,64⟩ radix rowTop043 rowLow003 rowTop043_ok rowLow003_ok (by decide +kernel)

theorem box10010000 : Box 293 73 256 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,256,64⟩ radix rowTop025 rowLow004 rowTop025_ok rowLow004_ok (by decide +kernel)

theorem box10010001 : Box 366 73 256 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,256,64⟩ radix rowTop031 rowLow004 rowTop031_ok rowLow004_ok (by decide +kernel)

theorem box10010010 : Box 293 73 320 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,320,64⟩ radix rowTop025 rowLow005 rowTop025_ok rowLow005_ok (by decide +kernel)

theorem box10010011 : Box 366 73 320 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,320,64⟩ radix rowTop031 rowLow005 rowTop031_ok rowLow005_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
