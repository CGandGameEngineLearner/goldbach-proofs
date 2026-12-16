module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles043
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop011
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow015
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow016
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop009
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow017
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop010

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box101110011101 : Box 420 19 928 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨420,19,928,16⟩ radix rowTop034 rowLow046 rowTop034_ok rowLow046_ok (by decide +kernel)

theorem box10111001111 : Box 402 37 944 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨402,37,944,16⟩ radix rowTop033 rowLow048 rowTop033_ok rowLow048_ok (by decide +kernel)

theorem box1011101000 : Box 293 36 960 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,36,960,32⟩ radix rowTop024 rowLow050 rowTop024_ok rowLow050_ok (by decide +kernel)

theorem box1011101001 : Box 329 37 960 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨329,37,960,32⟩ radix rowTop028 rowLow050 rowTop028_ok rowLow050_ok (by decide +kernel)

theorem box101110101 : Box 293 73 992 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,992,32⟩ radix rowTop025 rowLow053 rowTop025_ok rowLow053_ok (by decide +kernel)

theorem box1011101100 : Box 366 36 960 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,36,960,32⟩ radix rowTop030 rowLow050 rowTop030_ok rowLow050_ok (by decide +kernel)

theorem box1011101101 : Box 402 37 960 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨402,37,960,32⟩ radix rowTop033 rowLow050 rowTop033_ok rowLow050_ok (by decide +kernel)

theorem box101110111 : Box 366 73 992 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,992,32⟩ radix rowTop031 rowLow053 rowTop031_ok rowLow053_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
