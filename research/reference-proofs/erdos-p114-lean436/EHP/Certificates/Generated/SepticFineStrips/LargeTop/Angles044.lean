module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles040
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop013
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop011
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow013
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop015

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1011010101 : Box 475 37 832 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨475,37,832,32⟩ radix rowTop039 rowLow037 rowTop039_ok rowLow037_ok (by decide +kernel)

theorem box10110101100 : Box 439 36 864 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,36,864,16⟩ radix rowTop035 rowLow039 rowTop035_ok rowLow039_ok (by decide +kernel)

theorem box10110101101 : Box 439 36 880 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,36,880,16⟩ radix rowTop035 rowLow041 rowTop035_ok rowLow041_ok (by decide +kernel)

theorem box1011010111 : Box 475 37 864 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨475,37,864,32⟩ radix rowTop039 rowLow040 rowTop039_ok rowLow040_ok (by decide +kernel)

theorem box101101100 : Box 512 37 768 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,37,768,64⟩ radix rowTop042 rowLow031 rowTop042_ok rowLow031_ok (by decide +kernel)

theorem box101101101 : Box 549 37 768 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨549,37,768,64⟩ radix rowTop045 rowLow031 rowTop045_ok rowLow031_ok (by decide +kernel)

theorem box1011011100 : Box 512 37 832 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,37,832,32⟩ radix rowTop042 rowLow037 rowTop042_ok rowLow037_ok (by decide +kernel)

theorem box1011011101 : Box 549 37 832 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨549,37,832,32⟩ radix rowTop045 rowLow037 rowTop045_ok rowLow037_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
