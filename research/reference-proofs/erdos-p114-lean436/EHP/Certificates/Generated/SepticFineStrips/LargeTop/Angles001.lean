module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Data
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop007
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow001
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop002

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00001101 : Box 219 74 128 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,128,64⟩ radix rowTop021 rowLow002 rowTop021_ok rowLow002_ok (by decide +kernel)

theorem box00001110 : Box 146 73 192 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,192,64⟩ radix rowTop014 rowLow003 rowTop014_ok rowLow003_ok (by decide +kernel)

theorem box00001111 : Box 219 74 192 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,192,64⟩ radix rowTop021 rowLow003 rowTop021_ok rowLow003_ok (by decide +kernel)

theorem box00010000 : Box 0 73 256 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,256,64⟩ radix rowTop001 rowLow004 rowTop001_ok rowLow004_ok (by decide +kernel)

theorem box00010001 : Box 73 73 256 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,256,64⟩ radix rowTop008 rowLow004 rowTop008_ok rowLow004_ok (by decide +kernel)

theorem box00010010 : Box 0 73 320 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,320,64⟩ radix rowTop001 rowLow005 rowTop001_ok rowLow005_ok (by decide +kernel)

theorem box00010011 : Box 73 73 320 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,320,64⟩ radix rowTop008 rowLow005 rowTop008_ok rowLow005_ok (by decide +kernel)

theorem box00010100 : Box 146 73 256 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,256,64⟩ radix rowTop014 rowLow004 rowTop014_ok rowLow004_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
