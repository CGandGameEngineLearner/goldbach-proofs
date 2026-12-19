module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles038
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop009
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow013
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop011

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10110001011 : Box 329 37 848 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨329,37,848,16⟩ radix rowTop028 rowLow038 rowTop028_ok rowLow038_ok (by decide +kernel)

theorem box10110001100 : Box 293 36 864 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,36,864,16⟩ radix rowTop024 rowLow039 rowTop024_ok rowLow039_ok (by decide +kernel)

theorem box10110001101 : Box 293 36 880 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,36,880,16⟩ radix rowTop024 rowLow041 rowTop024_ok rowLow041_ok (by decide +kernel)

theorem box10110001110 : Box 329 37 864 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨329,37,864,16⟩ radix rowTop028 rowLow039 rowTop028_ok rowLow039_ok (by decide +kernel)

theorem box10110001111 : Box 329 37 880 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨329,37,880,16⟩ radix rowTop028 rowLow041 rowTop028_ok rowLow041_ok (by decide +kernel)

theorem box101100100 : Box 366 36 768 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,36,768,64⟩ radix rowTop030 rowLow031 rowTop030_ok rowLow031_ok (by decide +kernel)

theorem box101100101 : Box 402 37 768 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨402,37,768,64⟩ radix rowTop033 rowLow031 rowTop033_ok rowLow031_ok (by decide +kernel)

theorem box1011001100 : Box 366 36 832 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,36,832,32⟩ radix rowTop030 rowLow037 rowTop030_ok rowLow037_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop
