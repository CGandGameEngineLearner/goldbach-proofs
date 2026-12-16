module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles055
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow027
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow028
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop014

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10100100101 : Box 152 8 432 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨152,8,432,12⟩ radix rowTop037 rowLow083 rowTop037_ok rowLow083_ok (by decide +kernel)

theorem box1010010011 : Box 144 16 444 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,444,12⟩ radix rowTop036 rowLow085 rowTop036_ok rowLow085_ok (by decide +kernel)

theorem box10100101000 : Box 160 16 432 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,16,432,6⟩ radix rowTop039 rowLow082 rowTop039_ok rowLow082_ok (by decide +kernel)

theorem box10100101001 : Box 160 16 438 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,16,438,6⟩ radix rowTop039 rowLow084 rowTop039_ok rowLow084_ok (by decide +kernel)

theorem box1010010101 : Box 160 16 444 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,16,444,12⟩ radix rowTop039 rowLow085 rowTop039_ok rowLow085_ok (by decide +kernel)

theorem box10100101100 : Box 176 16 432 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,16,432,6⟩ radix rowTop043 rowLow082 rowTop043_ok rowLow082_ok (by decide +kernel)

theorem box10100101101 : Box 176 16 438 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,16,438,6⟩ radix rowTop043 rowLow084 rowTop043_ok rowLow084_ok (by decide +kernel)

theorem box1010010111 : Box 176 16 444 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,16,444,12⟩ radix rowTop043 rowLow085 rowTop043_ok rowLow085_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
