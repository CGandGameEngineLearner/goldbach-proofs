module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles031
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop015
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop011
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow003
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop013
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow004

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1001110100 : Box 512 37 384 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,37,384,32⟩ radix rowTop042 rowLow006 rowTop042_ok rowLow006_ok (by decide +kernel)

theorem box1001110101 : Box 512 37 416 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,37,416,32⟩ radix rowTop042 rowLow008 rowTop042_ok rowLow008_ok (by decide +kernel)

theorem box100111011 : Box 549 37 384 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨549,37,384,64⟩ radix rowTop045 rowLow007 rowTop045_ok rowLow007_ok (by decide +kernel)

theorem box10011110000 : Box 439 36 448 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,36,448,16⟩ radix rowTop035 rowLow009 rowTop035_ok rowLow009_ok (by decide +kernel)

theorem box10011110001 : Box 439 36 464 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,36,464,16⟩ radix rowTop035 rowLow011 rowTop035_ok rowLow011_ok (by decide +kernel)

theorem box10011110010 : Box 475 37 448 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨475,37,448,16⟩ radix rowTop039 rowLow009 rowTop039_ok rowLow009_ok (by decide +kernel)

theorem box10011110011 : Box 475 37 464 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨475,37,464,16⟩ radix rowTop039 rowLow011 rowTop039_ok rowLow011_ok (by decide +kernel)

theorem box1001111010 : Box 439 36 480 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,36,480,32⟩ radix rowTop035 rowLow013 rowTop035_ok rowLow013_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
