module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles047
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow011
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop014

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1001010000 : Box 128 16 240 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,240,12⟩ radix rowTop031 rowLow036 rowTop031_ok rowLow036_ok (by decide +kernel)

theorem box10010100010 : Box 144 16 240 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,240,6⟩ radix rowTop036 rowLow035 rowTop036_ok rowLow035_ok (by decide +kernel)

theorem box10010100011 : Box 144 16 246 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,246,6⟩ radix rowTop036 rowLow037 rowTop036_ok rowLow037_ok (by decide +kernel)

theorem box1001010010 : Box 128 16 252 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,252,12⟩ radix rowTop031 rowLow039 rowTop031_ok rowLow039_ok (by decide +kernel)

theorem box1001010011 : Box 144 16 252 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,252,12⟩ radix rowTop036 rowLow039 rowTop036_ok rowLow039_ok (by decide +kernel)

theorem box10010101000 : Box 160 16 240 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,16,240,6⟩ radix rowTop039 rowLow035 rowTop039_ok rowLow035_ok (by decide +kernel)

theorem box10010101001 : Box 160 16 246 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,16,246,6⟩ radix rowTop039 rowLow037 rowTop039_ok rowLow037_ok (by decide +kernel)

theorem box100101010100 : Box 176 8 240 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,8,240,6⟩ radix rowTop042 rowLow035 rowTop042_ok rowLow035_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
