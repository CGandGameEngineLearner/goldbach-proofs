module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles034
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop011
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow005
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop013
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow006
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop015

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1010010000 : Box 439 36 512 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,36,512,32⟩ radix rowTop035 rowLow016 rowTop035_ok rowLow016_ok (by decide +kernel)

theorem box1010010001 : Box 475 37 512 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨475,37,512,32⟩ radix rowTop039 rowLow016 rowTop039_ok rowLow016_ok (by decide +kernel)

theorem box101001001 : Box 439 73 544 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,544,32⟩ radix rowTop036 rowLow019 rowTop036_ok rowLow019_ok (by decide +kernel)

theorem box1010010100 : Box 512 37 512 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,37,512,32⟩ radix rowTop042 rowLow016 rowTop042_ok rowLow016_ok (by decide +kernel)

theorem box10100101010 : Box 549 37 512 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨549,37,512,16⟩ radix rowTop045 rowLow015 rowTop045_ok rowLow015_ok (by decide +kernel)

theorem box10100101011 : Box 549 37 528 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨549,37,528,16⟩ radix rowTop045 rowLow018 rowTop045_ok rowLow018_ok (by decide +kernel)

theorem box1010010110 : Box 512 37 544 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,37,544,32⟩ radix rowTop042 rowLow019 rowTop042_ok rowLow019_ok (by decide +kernel)

theorem box1010010111 : Box 549 37 544 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨549,37,544,32⟩ radix rowTop045 rowLow019 rowTop045_ok rowLow019_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
