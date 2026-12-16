module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles040
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop011
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow006
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop013

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box100100000110 : Box 136 8 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨136,8,204,6⟩ radix rowTop034 rowLow018 rowTop034_ok rowLow018_ok (by decide +kernel)

theorem box100100000111 : Box 136 8 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨136,8,210,6⟩ radix rowTop034 rowLow020 rowTop034_ok rowLow020_ok (by decide +kernel)

theorem box1001000010 : Box 144 16 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,192,12⟩ radix rowTop036 rowLow016 rowTop036_ok rowLow016_ok (by decide +kernel)

theorem box100100001100 : Box 144 8 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,8,204,6⟩ radix rowTop035 rowLow018 rowTop035_ok rowLow018_ok (by decide +kernel)

theorem box100100001101 : Box 144 8 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,8,210,6⟩ radix rowTop035 rowLow020 rowTop035_ok rowLow020_ok (by decide +kernel)

theorem box100100001110 : Box 152 8 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨152,8,204,6⟩ radix rowTop037 rowLow018 rowTop037_ok rowLow018_ok (by decide +kernel)

theorem box100100001111 : Box 152 8 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨152,8,210,6⟩ radix rowTop037 rowLow020 rowTop037_ok rowLow020_ok (by decide +kernel)

theorem box1001000100 : Box 160 16 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,16,192,12⟩ radix rowTop039 rowLow016 rowTop039_ok rowLow016_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
