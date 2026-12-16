module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Data
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop007
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow001
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow003

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00010101 : Box 219 74 256 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,256,64⟩ radix rowTop021 rowLow004 rowTop021_ok rowLow004_ok (by decide +kernel)

theorem box00010110 : Box 146 73 320 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,320,64⟩ radix rowTop014 rowLow005 rowTop014_ok rowLow005_ok (by decide +kernel)

theorem box00010111 : Box 219 74 320 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,320,64⟩ radix rowTop021 rowLow005 rowTop021_ok rowLow005_ok (by decide +kernel)

theorem box000110000 : Box 0 73 384 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,384,32⟩ radix rowTop001 rowLow006 rowTop001_ok rowLow006_ok (by decide +kernel)

theorem box000110001 : Box 0 73 416 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,416,32⟩ radix rowTop001 rowLow008 rowTop001_ok rowLow008_ok (by decide +kernel)

theorem box000110010 : Box 73 73 384 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,384,32⟩ radix rowTop008 rowLow006 rowTop008_ok rowLow006_ok (by decide +kernel)

theorem box000110011 : Box 73 73 416 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,416,32⟩ radix rowTop008 rowLow008 rowTop008_ok rowLow008_ok (by decide +kernel)

theorem box000110100 : Box 0 73 448 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,448,32⟩ radix rowTop001 rowLow010 rowTop001_ok rowLow010_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
