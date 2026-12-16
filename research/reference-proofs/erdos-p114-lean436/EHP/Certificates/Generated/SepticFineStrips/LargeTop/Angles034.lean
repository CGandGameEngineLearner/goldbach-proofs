module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles030
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow003
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop011
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop013

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1001101100 : Box 366 36 448 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,36,448,32⟩ radix rowTop030 rowLow010 rowTop030_ok rowLow010_ok (by decide +kernel)

theorem box10011011010 : Box 402 37 448 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨402,37,448,16⟩ radix rowTop033 rowLow009 rowTop033_ok rowLow009_ok (by decide +kernel)

theorem box10011011011 : Box 402 37 464 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨402,37,464,16⟩ radix rowTop033 rowLow011 rowTop033_ok rowLow011_ok (by decide +kernel)

theorem box1001101110 : Box 366 36 480 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,36,480,32⟩ radix rowTop030 rowLow013 rowTop030_ok rowLow013_ok (by decide +kernel)

theorem box1001101111 : Box 402 37 480 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨402,37,480,32⟩ radix rowTop033 rowLow013 rowTop033_ok rowLow013_ok (by decide +kernel)

theorem box100111000 : Box 439 73 384 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,384,32⟩ radix rowTop036 rowLow006 rowTop036_ok rowLow006_ok (by decide +kernel)

theorem box1001110010 : Box 439 36 416 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,36,416,32⟩ radix rowTop035 rowLow008 rowTop035_ok rowLow008_ok (by decide +kernel)

theorem box1001110011 : Box 475 37 416 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨475,37,416,32⟩ radix rowTop039 rowLow008 rowTop039_ok rowLow008_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
