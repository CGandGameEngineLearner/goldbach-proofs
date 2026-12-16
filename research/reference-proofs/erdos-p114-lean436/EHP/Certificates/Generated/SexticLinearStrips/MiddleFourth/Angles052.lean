module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles048
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop014
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow011
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow014
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop012

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box100101010101 : Box 184 8 240 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨184,8,240,6⟩ radix rowTop044 rowLow035 rowTop044_ok rowLow035_ok (by decide +kernel)

theorem box10010101011 : Box 176 16 246 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,16,246,6⟩ radix rowTop043 rowLow037 rowTop043_ok rowLow037_ok (by decide +kernel)

theorem box10010101100 : Box 160 16 252 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,16,252,6⟩ radix rowTop039 rowLow038 rowTop039_ok rowLow038_ok (by decide +kernel)

theorem box10010101101 : Box 160 16 258 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,16,258,6⟩ radix rowTop039 rowLow040 rowTop039_ok rowLow040_ok (by decide +kernel)

theorem box10010101110 : Box 176 16 252 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,16,252,6⟩ radix rowTop043 rowLow038 rowTop043_ok rowLow038_ok (by decide +kernel)

theorem box10010101111 : Box 176 16 258 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,16,258,6⟩ radix rowTop043 rowLow040 rowTop043_ok rowLow040_ok (by decide +kernel)

theorem box100101100 : Box 128 16 264 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,264,24⟩ radix rowTop031 rowLow043 rowTop031_ok rowLow043_ok (by decide +kernel)

theorem box1001011010 : Box 144 16 264 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,264,12⟩ radix rowTop036 rowLow042 rowTop036_ok rowLow042_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
