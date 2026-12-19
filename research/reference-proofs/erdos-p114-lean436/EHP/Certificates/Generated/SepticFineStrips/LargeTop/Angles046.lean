module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles042
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop009
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow015
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop011
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow016

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10111000111 : Box 347 19 928 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨347,19,928,32⟩ radix rowTop029 rowLow047 rowTop029_ok rowLow047_ok (by decide +kernel)

theorem box10111001000 : Box 366 36 896 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,36,896,16⟩ radix rowTop030 rowLow042 rowTop030_ok rowLow042_ok (by decide +kernel)

theorem box10111001001 : Box 366 36 912 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,36,912,16⟩ radix rowTop030 rowLow045 rowTop030_ok rowLow045_ok (by decide +kernel)

theorem box10111001010 : Box 402 37 896 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨402,37,896,16⟩ radix rowTop033 rowLow042 rowTop033_ok rowLow042_ok (by decide +kernel)

theorem box10111001011 : Box 402 37 912 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨402,37,912,16⟩ radix rowTop033 rowLow045 rowTop033_ok rowLow045_ok (by decide +kernel)

theorem box10111001100 : Box 366 36 928 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,36,928,16⟩ radix rowTop030 rowLow046 rowTop030_ok rowLow046_ok (by decide +kernel)

theorem box10111001101 : Box 366 36 944 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,36,944,16⟩ radix rowTop030 rowLow048 rowTop030_ok rowLow048_ok (by decide +kernel)

theorem box101110011100 : Box 402 18 928 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨402,18,928,16⟩ radix rowTop032 rowLow046 rowTop032_ok rowLow046_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
