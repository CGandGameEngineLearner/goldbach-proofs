module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles043
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow009
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow011
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop011
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow007

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1001001001110 : Box 152 8 222 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨152,8,222,3⟩ radix rowTop037 rowLow025 rowTop037_ok rowLow025_ok (by decide +kernel)

theorem box1001001001111 : Box 152 8 225 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨152,8,225,3⟩ radix rowTop037 rowLow027 rowTop037_ok rowLow027_ok (by decide +kernel)

theorem box10010010100 : Box 128 16 228 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,228,6⟩ radix rowTop031 rowLow029 rowTop031_ok rowLow029_ok (by decide +kernel)

theorem box10010010101 : Box 128 16 234 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,234,6⟩ radix rowTop031 rowLow033 rowTop031_ok rowLow033_ok (by decide +kernel)

theorem box100100101100 : Box 144 8 228 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,8,228,6⟩ radix rowTop035 rowLow029 rowTop035_ok rowLow029_ok (by decide +kernel)

theorem box100100101101 : Box 152 8 228 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨152,8,228,6⟩ radix rowTop037 rowLow029 rowTop037_ok rowLow029_ok (by decide +kernel)

theorem box10010010111 : Box 144 16 234 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,234,6⟩ radix rowTop036 rowLow033 rowTop036_ok rowLow033_ok (by decide +kernel)

theorem box1001001100000 : Box 160 8 216 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,8,216,3⟩ radix rowTop038 rowLow021 rowTop038_ok rowLow021_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
