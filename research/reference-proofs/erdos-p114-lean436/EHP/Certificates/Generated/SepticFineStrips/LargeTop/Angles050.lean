module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles046
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop011
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow016
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop013
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow017
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop015

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1011111000 : Box 439 36 960 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,36,960,32⟩ radix rowTop035 rowLow050 rowTop035_ok rowLow050_ok (by decide +kernel)

theorem box10111110010 : Box 475 18 960 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨475,18,960,32⟩ radix rowTop038 rowLow050 rowTop038_ok rowLow050_ok (by decide +kernel)

theorem box10111110011 : Box 493 19 960 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨493,19,960,32⟩ radix rowTop040 rowLow050 rowTop040_ok rowLow050_ok (by decide +kernel)

theorem box1011111010 : Box 439 36 992 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,36,992,32⟩ radix rowTop035 rowLow053 rowTop035_ok rowLow053_ok (by decide +kernel)

theorem box1011111011 : Box 475 37 992 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨475,37,992,32⟩ radix rowTop039 rowLow053 rowTop039_ok rowLow053_ok (by decide +kernel)

theorem box10111111000 : Box 512 37 960 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,37,960,16⟩ radix rowTop042 rowLow049 rowTop042_ok rowLow049_ok (by decide +kernel)

theorem box10111111001 : Box 512 37 976 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,37,976,16⟩ radix rowTop042 rowLow052 rowTop042_ok rowLow052_ok (by decide +kernel)

theorem box10111111010 : Box 549 37 960 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨549,37,960,16⟩ radix rowTop045 rowLow049 rowTop045_ok rowLow049_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
