module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles039
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop011
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow013
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop013

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1011001101 : Box 402 37 832 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨402,37,832,32⟩ radix rowTop033 rowLow037 rowTop033_ok rowLow037_ok (by decide +kernel)

theorem box10110011100 : Box 366 36 864 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,36,864,16⟩ radix rowTop030 rowLow039 rowTop030_ok rowLow039_ok (by decide +kernel)

theorem box10110011101 : Box 366 36 880 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,36,880,16⟩ radix rowTop030 rowLow041 rowTop030_ok rowLow041_ok (by decide +kernel)

theorem box10110011110 : Box 402 37 864 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨402,37,864,16⟩ radix rowTop033 rowLow039 rowTop033_ok rowLow039_ok (by decide +kernel)

theorem box10110011111 : Box 402 37 880 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨402,37,880,16⟩ radix rowTop033 rowLow041 rowTop033_ok rowLow041_ok (by decide +kernel)

theorem box101101000 : Box 439 36 768 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,36,768,64⟩ radix rowTop035 rowLow031 rowTop035_ok rowLow031_ok (by decide +kernel)

theorem box101101001 : Box 475 37 768 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨475,37,768,64⟩ radix rowTop039 rowLow031 rowTop039_ok rowLow031_ok (by decide +kernel)

theorem box1011010100 : Box 439 36 832 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,36,832,32⟩ radix rowTop035 rowLow037 rowTop035_ok rowLow037_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
