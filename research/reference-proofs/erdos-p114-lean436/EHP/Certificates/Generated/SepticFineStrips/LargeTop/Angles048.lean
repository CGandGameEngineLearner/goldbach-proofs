module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles044
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop011
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow015
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop013
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow016
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop012

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10111100000 : Box 439 36 896 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,36,896,16⟩ radix rowTop035 rowLow042 rowTop035_ok rowLow042_ok (by decide +kernel)

theorem box10111100001 : Box 439 36 912 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,36,912,16⟩ radix rowTop035 rowLow045 rowTop035_ok rowLow045_ok (by decide +kernel)

theorem box10111100010 : Box 475 37 896 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨475,37,896,16⟩ radix rowTop039 rowLow042 rowTop039_ok rowLow042_ok (by decide +kernel)

theorem box10111100011 : Box 475 37 912 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨475,37,912,16⟩ radix rowTop039 rowLow045 rowTop039_ok rowLow045_ok (by decide +kernel)

theorem box10111100100 : Box 439 36 928 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,36,928,16⟩ radix rowTop035 rowLow046 rowTop035_ok rowLow046_ok (by decide +kernel)

theorem box10111100101 : Box 439 36 944 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,36,944,16⟩ radix rowTop035 rowLow048 rowTop035_ok rowLow048_ok (by decide +kernel)

theorem box10111100110 : Box 475 37 928 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨475,37,928,16⟩ radix rowTop039 rowLow046 rowTop039_ok rowLow046_ok (by decide +kernel)

theorem box101111001110 : Box 475 18 944 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨475,18,944,16⟩ radix rowTop038 rowLow048 rowTop038_ok rowLow048_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
