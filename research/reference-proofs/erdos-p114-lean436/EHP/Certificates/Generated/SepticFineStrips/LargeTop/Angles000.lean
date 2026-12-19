module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Data
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop005
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop007
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow001

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0000000 : Box 0 146 0 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,146,0,64⟩ radix rowTop002 rowLow000 rowTop002_ok rowLow000_ok (by decide +kernel)

theorem box0000001 : Box 0 146 64 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,146,64,64⟩ radix rowTop002 rowLow001 rowTop002_ok rowLow001_ok (by decide +kernel)

theorem box0000010 : Box 146 147 0 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,147,0,64⟩ radix rowTop015 rowLow000 rowTop015_ok rowLow000_ok (by decide +kernel)

theorem box00000110 : Box 146 73 64 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,64,64⟩ radix rowTop014 rowLow001 rowTop014_ok rowLow001_ok (by decide +kernel)

theorem box00000111 : Box 219 74 64 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,64,64⟩ radix rowTop021 rowLow001 rowTop021_ok rowLow001_ok (by decide +kernel)

theorem box0000100 : Box 0 146 128 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,146,128,64⟩ radix rowTop002 rowLow002 rowTop002_ok rowLow002_ok (by decide +kernel)

theorem box0000101 : Box 0 146 192 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,146,192,64⟩ radix rowTop002 rowLow003 rowTop002_ok rowLow003_ok (by decide +kernel)

theorem box00001100 : Box 146 73 128 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,128,64⟩ radix rowTop014 rowLow002 rowTop014_ok rowLow002_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
