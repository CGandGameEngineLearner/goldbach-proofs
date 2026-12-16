module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles041
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow013
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop015
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow015
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop009

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1011011110 : Box 512 37 864 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,37,864,32⟩ radix rowTop042 rowLow040 rowTop042_ok rowLow040_ok (by decide +kernel)

theorem box1011011111 : Box 549 37 864 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨549,37,864,32⟩ radix rowTop045 rowLow040 rowTop045_ok rowLow040_ok (by decide +kernel)

theorem box10111000000 : Box 293 36 896 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,36,896,16⟩ radix rowTop024 rowLow042 rowTop024_ok rowLow042_ok (by decide +kernel)

theorem box10111000001 : Box 293 36 912 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,36,912,16⟩ radix rowTop024 rowLow045 rowTop024_ok rowLow045_ok (by decide +kernel)

theorem box1011100001 : Box 293 36 928 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,36,928,32⟩ radix rowTop024 rowLow047 rowTop024_ok rowLow047_ok (by decide +kernel)

theorem box10111000100 : Box 329 37 896 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨329,37,896,16⟩ radix rowTop028 rowLow042 rowTop028_ok rowLow042_ok (by decide +kernel)

theorem box10111000101 : Box 329 37 912 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨329,37,912,16⟩ radix rowTop028 rowLow045 rowTop028_ok rowLow045_ok (by decide +kernel)

theorem box10111000110 : Box 329 18 928 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨329,18,928,32⟩ radix rowTop027 rowLow047 rowTop027_ok rowLow047_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
