module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles026
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow001

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10000100 : Box 439 73 0 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,0,64⟩ radix rowTop036 rowLow000 rowTop036_ok rowLow000_ok (by decide +kernel)

theorem box10000101 : Box 439 73 64 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,64,64⟩ radix rowTop036 rowLow001 rowTop036_ok rowLow001_ok (by decide +kernel)

theorem box10000110 : Box 512 74 0 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,74,0,64⟩ radix rowTop043 rowLow000 rowTop043_ok rowLow000_ok (by decide +kernel)

theorem box10000111 : Box 512 74 64 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,74,64,64⟩ radix rowTop043 rowLow001 rowTop043_ok rowLow001_ok (by decide +kernel)

theorem box10001000 : Box 293 73 128 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,128,64⟩ radix rowTop025 rowLow002 rowTop025_ok rowLow002_ok (by decide +kernel)

theorem box10001001 : Box 366 73 128 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,128,64⟩ radix rowTop031 rowLow002 rowTop031_ok rowLow002_ok (by decide +kernel)

theorem box10001010 : Box 293 73 192 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,192,64⟩ radix rowTop025 rowLow003 rowTop025_ok rowLow003_ok (by decide +kernel)

theorem box10001011 : Box 366 73 192 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,192,64⟩ radix rowTop031 rowLow003 rowTop031_ok rowLow003_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
