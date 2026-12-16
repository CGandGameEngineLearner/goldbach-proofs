module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles032
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop013
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow003
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop015

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10011110110 : Box 475 37 480 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨475,37,480,16⟩ radix rowTop039 rowLow012 rowTop039_ok rowLow012_ok (by decide +kernel)

theorem box10011110111 : Box 475 37 496 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨475,37,496,16⟩ radix rowTop039 rowLow014 rowTop039_ok rowLow014_ok (by decide +kernel)

theorem box10011111000 : Box 512 18 448 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,18,448,32⟩ radix rowTop041 rowLow010 rowTop041_ok rowLow010_ok (by decide +kernel)

theorem box10011111001 : Box 530 19 448 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨530,19,448,32⟩ radix rowTop044 rowLow010 rowTop044_ok rowLow010_ok (by decide +kernel)

theorem box1001111101 : Box 549 37 448 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨549,37,448,32⟩ radix rowTop045 rowLow010 rowTop045_ok rowLow010_ok (by decide +kernel)

theorem box10011111100 : Box 512 37 480 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,37,480,16⟩ radix rowTop042 rowLow012 rowTop042_ok rowLow012_ok (by decide +kernel)

theorem box10011111101 : Box 512 37 496 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,37,496,16⟩ radix rowTop042 rowLow014 rowTop042_ok rowLow014_ok (by decide +kernel)

theorem box10011111110 : Box 549 37 480 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨549,37,480,16⟩ radix rowTop045 rowLow012 rowTop045_ok rowLow012_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
