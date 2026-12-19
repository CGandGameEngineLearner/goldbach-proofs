module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles046
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow011
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop014
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow009
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow010

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box100100111010 : Box 160 8 234 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,8,234,6⟩ radix rowTop038 rowLow033 rowTop038_ok rowLow033_ok (by decide +kernel)

theorem box100100111011 : Box 168 8 234 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨168,8,234,6⟩ radix rowTop041 rowLow033 rowTop041_ok rowLow033_ok (by decide +kernel)

theorem box1001001111000 : Box 176 8 228 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,8,228,3⟩ radix rowTop042 rowLow028 rowTop042_ok rowLow028_ok (by decide +kernel)

theorem box1001001111001 : Box 176 8 231 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,8,231,3⟩ radix rowTop042 rowLow031 rowTop042_ok rowLow031_ok (by decide +kernel)

theorem box1001001111010 : Box 184 8 228 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨184,8,228,3⟩ radix rowTop044 rowLow028 rowTop044_ok rowLow028_ok (by decide +kernel)

theorem box1001001111011 : Box 184 8 231 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨184,8,231,3⟩ radix rowTop044 rowLow031 rowTop044_ok rowLow031_ok (by decide +kernel)

theorem box100100111110 : Box 176 8 234 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,8,234,6⟩ radix rowTop042 rowLow033 rowTop042_ok rowLow033_ok (by decide +kernel)

theorem box100100111111 : Box 184 8 234 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨184,8,234,6⟩ radix rowTop044 rowLow033 rowTop044_ok rowLow033_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
