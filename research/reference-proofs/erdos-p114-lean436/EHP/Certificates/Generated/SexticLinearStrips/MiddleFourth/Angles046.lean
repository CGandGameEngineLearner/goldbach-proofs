module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles042
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop011
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow007
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop012

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box100100100001 : Box 136 8 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨136,8,216,6⟩ radix rowTop034 rowLow022 rowTop034_ok rowLow022_ok (by decide +kernel)

theorem box100100100010 : Box 128 8 222 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,8,222,6⟩ radix rowTop030 rowLow026 rowTop030_ok rowLow026_ok (by decide +kernel)

theorem box100100100011 : Box 136 8 222 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨136,8,222,6⟩ radix rowTop034 rowLow026 rowTop034_ok rowLow026_ok (by decide +kernel)

theorem box1001001001000 : Box 144 8 216 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,8,216,3⟩ radix rowTop035 rowLow021 rowTop035_ok rowLow021_ok (by decide +kernel)

theorem box1001001001001 : Box 144 8 219 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,8,219,3⟩ radix rowTop035 rowLow024 rowTop035_ok rowLow024_ok (by decide +kernel)

theorem box1001001001010 : Box 152 8 216 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨152,8,216,3⟩ radix rowTop037 rowLow021 rowTop037_ok rowLow021_ok (by decide +kernel)

theorem box1001001001011 : Box 152 8 219 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨152,8,219,3⟩ radix rowTop037 rowLow024 rowTop037_ok rowLow024_ok (by decide +kernel)

theorem box100100100110 : Box 144 8 222 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,8,222,6⟩ radix rowTop035 rowLow026 rowTop035_ok rowLow026_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
