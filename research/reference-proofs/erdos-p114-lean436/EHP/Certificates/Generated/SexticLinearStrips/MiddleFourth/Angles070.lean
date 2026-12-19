module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles066
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop019
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow009
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow011
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop016
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop017

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box11010011110 : Box 240 16 228 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨240,16,228,6⟩ radix rowTop058 rowLow029 rowTop058_ok rowLow029_ok (by decide +kernel)

theorem box110100111110 : Box 240 8 234 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨240,8,234,6⟩ radix rowTop057 rowLow033 rowTop057_ok rowLow033_ok (by decide +kernel)

theorem box110100111111 : Box 248 8 234 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨248,8,234,6⟩ radix rowTop059 rowLow033 rowTop059_ok rowLow033_ok (by decide +kernel)

theorem box110101000000 : Box 192 8 240 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,8,240,6⟩ radix rowTop045 rowLow035 rowTop045_ok rowLow035_ok (by decide +kernel)

theorem box110101000001 : Box 200 8 240 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨200,8,240,6⟩ radix rowTop049 rowLow035 rowTop049_ok rowLow035_ok (by decide +kernel)

theorem box11010100001 : Box 192 16 246 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,16,246,6⟩ radix rowTop046 rowLow037 rowTop046_ok rowLow037_ok (by decide +kernel)

theorem box110101000100 : Box 208 8 240 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,8,240,6⟩ radix rowTop050 rowLow035 rowTop050_ok rowLow035_ok (by decide +kernel)

theorem box110101000101 : Box 216 8 240 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨216,8,240,6⟩ radix rowTop052 rowLow035 rowTop052_ok rowLow035_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
