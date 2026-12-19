module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles041
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop014
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow006
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow007

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1001000101 : Box 176 16 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,16,192,12⟩ radix rowTop043 rowLow016 rowTop043_ok rowLow016_ok (by decide +kernel)

theorem box100100011000 : Box 160 8 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,8,204,6⟩ radix rowTop038 rowLow018 rowTop038_ok rowLow018_ok (by decide +kernel)

theorem box100100011001 : Box 160 8 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,8,210,6⟩ radix rowTop038 rowLow020 rowTop038_ok rowLow020_ok (by decide +kernel)

theorem box100100011010 : Box 168 8 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨168,8,204,6⟩ radix rowTop041 rowLow018 rowTop041_ok rowLow018_ok (by decide +kernel)

theorem box100100011011 : Box 168 8 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨168,8,210,6⟩ radix rowTop041 rowLow020 rowTop041_ok rowLow020_ok (by decide +kernel)

theorem box10010001110 : Box 176 8 204 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,8,204,12⟩ radix rowTop042 rowLow019 rowTop042_ok rowLow019_ok (by decide +kernel)

theorem box10010001111 : Box 184 8 204 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨184,8,204,12⟩ radix rowTop044 rowLow019 rowTop044_ok rowLow019_ok (by decide +kernel)

theorem box100100100000 : Box 128 8 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,8,216,6⟩ radix rowTop030 rowLow022 rowTop030_ok rowLow022_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
