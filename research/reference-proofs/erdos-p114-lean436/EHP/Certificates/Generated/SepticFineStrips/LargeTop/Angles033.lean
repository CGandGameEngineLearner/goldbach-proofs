module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles029
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow003
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop009
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop011

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1001100100 : Box 293 36 448 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,36,448,32⟩ radix rowTop024 rowLow010 rowTop024_ok rowLow010_ok (by decide +kernel)

theorem box1001100101 : Box 329 37 448 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨329,37,448,32⟩ radix rowTop028 rowLow010 rowTop028_ok rowLow010_ok (by decide +kernel)

theorem box1001100110 : Box 293 36 480 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,36,480,32⟩ radix rowTop024 rowLow013 rowTop024_ok rowLow013_ok (by decide +kernel)

theorem box1001100111 : Box 329 37 480 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨329,37,480,32⟩ radix rowTop028 rowLow013 rowTop028_ok rowLow013_ok (by decide +kernel)

theorem box1001101000 : Box 366 36 384 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,36,384,32⟩ radix rowTop030 rowLow006 rowTop030_ok rowLow006_ok (by decide +kernel)

theorem box1001101001 : Box 366 36 416 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,36,416,32⟩ radix rowTop030 rowLow008 rowTop030_ok rowLow008_ok (by decide +kernel)

theorem box1001101010 : Box 402 37 384 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨402,37,384,32⟩ radix rowTop033 rowLow006 rowTop033_ok rowLow006_ok (by decide +kernel)

theorem box1001101011 : Box 402 37 416 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨402,37,416,32⟩ radix rowTop033 rowLow008 rowTop033_ok rowLow008_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
