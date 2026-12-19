module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles028
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow001
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop009

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10010100 : Box 439 73 256 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,256,64⟩ radix rowTop036 rowLow004 rowTop036_ok rowLow004_ok (by decide +kernel)

theorem box10010101 : Box 512 74 256 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,74,256,64⟩ radix rowTop043 rowLow004 rowTop043_ok rowLow004_ok (by decide +kernel)

theorem box10010110 : Box 439 73 320 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,320,64⟩ radix rowTop036 rowLow005 rowTop036_ok rowLow005_ok (by decide +kernel)

theorem box10010111 : Box 512 74 320 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,74,320,64⟩ radix rowTop043 rowLow005 rowTop043_ok rowLow005_ok (by decide +kernel)

theorem box1001100000 : Box 293 36 384 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,36,384,32⟩ radix rowTop024 rowLow006 rowTop024_ok rowLow006_ok (by decide +kernel)

theorem box1001100001 : Box 293 36 416 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,36,416,32⟩ radix rowTop024 rowLow008 rowTop024_ok rowLow008_ok (by decide +kernel)

theorem box1001100010 : Box 329 37 384 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨329,37,384,32⟩ radix rowTop028 rowLow006 rowTop028_ok rowLow006_ok (by decide +kernel)

theorem box1001100011 : Box 329 37 416 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨329,37,416,32⟩ radix rowTop028 rowLow008 rowTop028_ok rowLow008_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
