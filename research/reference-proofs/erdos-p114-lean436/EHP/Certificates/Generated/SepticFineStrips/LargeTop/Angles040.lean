module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles036
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow009
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop011
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop013
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop015

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box101010100 : Box 293 73 704 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,704,32⟩ radix rowTop025 rowLow026 rowTop025_ok rowLow026_ok (by decide +kernel)

theorem box101010101 : Box 293 73 736 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,736,32⟩ radix rowTop025 rowLow028 rowTop025_ok rowLow028_ok (by decide +kernel)

theorem box101010110 : Box 366 73 704 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,704,32⟩ radix rowTop031 rowLow026 rowTop031_ok rowLow026_ok (by decide +kernel)

theorem box101010111 : Box 366 73 736 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,736,32⟩ radix rowTop031 rowLow028 rowTop031_ok rowLow028_ok (by decide +kernel)

theorem box101011000 : Box 439 36 640 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,36,640,64⟩ radix rowTop035 rowLow024 rowTop035_ok rowLow024_ok (by decide +kernel)

theorem box101011001 : Box 475 37 640 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨475,37,640,64⟩ radix rowTop039 rowLow024 rowTop039_ok rowLow024_ok (by decide +kernel)

theorem box101011010 : Box 512 37 640 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,37,640,64⟩ radix rowTop042 rowLow024 rowTop042_ok rowLow024_ok (by decide +kernel)

theorem box101011011 : Box 549 37 640 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨549,37,640,64⟩ radix rowTop045 rowLow024 rowTop045_ok rowLow024_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
