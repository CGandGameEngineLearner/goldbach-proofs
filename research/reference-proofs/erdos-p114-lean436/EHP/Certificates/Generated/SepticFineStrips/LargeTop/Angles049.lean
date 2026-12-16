module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles045
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop013
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow016
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow015
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop015

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box101111001111 : Box 493 19 944 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨493,19,944,16⟩ radix rowTop040 rowLow048 rowTop040_ok rowLow048_ok (by decide +kernel)

theorem box10111101000 : Box 512 37 896 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,37,896,16⟩ radix rowTop042 rowLow042 rowTop042_ok rowLow042_ok (by decide +kernel)

theorem box10111101001 : Box 512 37 912 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,37,912,16⟩ radix rowTop042 rowLow045 rowTop042_ok rowLow045_ok (by decide +kernel)

theorem box1011110101 : Box 549 37 896 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨549,37,896,32⟩ radix rowTop045 rowLow043 rowTop045_ok rowLow043_ok (by decide +kernel)

theorem box10111101100 : Box 512 37 928 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,37,928,16⟩ radix rowTop042 rowLow046 rowTop042_ok rowLow046_ok (by decide +kernel)

theorem box10111101101 : Box 512 37 944 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,37,944,16⟩ radix rowTop042 rowLow048 rowTop042_ok rowLow048_ok (by decide +kernel)

theorem box10111101110 : Box 549 37 928 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨549,37,928,16⟩ radix rowTop045 rowLow046 rowTop045_ok rowLow046_ok (by decide +kernel)

theorem box10111101111 : Box 549 37 944 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨549,37,944,16⟩ radix rowTop045 rowLow048 rowTop045_ok rowLow048_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
