module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles039
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow004
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop011
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow006

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1000111001 : Box 128 16 180 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,180,12⟩ radix rowTop031 rowLow014 rowTop031_ok rowLow014_ok (by decide +kernel)

theorem box100011101 : Box 144 16 168 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,168,24⟩ radix rowTop036 rowLow013 rowTop036_ok rowLow013_ok (by decide +kernel)

theorem box100011110 : Box 160 32 168 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,168,12⟩ radix rowTop040 rowLow012 rowTop040_ok rowLow012_ok (by decide +kernel)

theorem box100011111 : Box 160 32 180 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,180,12⟩ radix rowTop040 rowLow014 rowTop040_ok rowLow014_ok (by decide +kernel)

theorem box10010000000 : Box 128 8 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,8,192,12⟩ radix rowTop030 rowLow016 rowTop030_ok rowLow016_ok (by decide +kernel)

theorem box10010000001 : Box 136 8 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨136,8,192,12⟩ radix rowTop034 rowLow016 rowTop034_ok rowLow016_ok (by decide +kernel)

theorem box100100000100 : Box 128 8 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,8,204,6⟩ radix rowTop030 rowLow018 rowTop030_ok rowLow018_ok (by decide +kernel)

theorem box100100000101 : Box 128 8 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,8,210,6⟩ radix rowTop030 rowLow020 rowTop030_ok rowLow020_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
