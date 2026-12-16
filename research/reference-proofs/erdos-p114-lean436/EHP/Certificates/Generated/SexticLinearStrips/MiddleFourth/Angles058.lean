module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles054
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow026
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow027
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop014
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop011
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow028

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10100011100 : Box 160 16 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,16,420,6⟩ radix rowTop039 rowLow078 rowTop039_ok rowLow078_ok (by decide +kernel)

theorem box10100011101 : Box 160 16 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,16,426,6⟩ radix rowTop039 rowLow081 rowTop039_ok rowLow081_ok (by decide +kernel)

theorem box10100011110 : Box 176 16 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,16,420,6⟩ radix rowTop043 rowLow078 rowTop043_ok rowLow078_ok (by decide +kernel)

theorem box10100011111 : Box 176 16 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,16,426,6⟩ radix rowTop043 rowLow081 rowTop043_ok rowLow081_ok (by decide +kernel)

theorem box10100100000 : Box 128 8 432 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,8,432,12⟩ radix rowTop030 rowLow083 rowTop030_ok rowLow083_ok (by decide +kernel)

theorem box10100100001 : Box 136 8 432 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨136,8,432,12⟩ radix rowTop034 rowLow083 rowTop034_ok rowLow083_ok (by decide +kernel)

theorem box1010010001 : Box 128 16 444 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,444,12⟩ radix rowTop031 rowLow085 rowTop031_ok rowLow085_ok (by decide +kernel)

theorem box10100100100 : Box 144 8 432 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,8,432,12⟩ radix rowTop035 rowLow083 rowTop035_ok rowLow083_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
