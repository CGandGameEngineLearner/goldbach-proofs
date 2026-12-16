module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles067
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop016
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop017
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow011

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box110101000110 : Box 208 8 246 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,8,246,6⟩ radix rowTop050 rowLow037 rowTop050_ok rowLow037_ok (by decide +kernel)

theorem box110101000111 : Box 216 8 246 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨216,8,246,6⟩ radix rowTop052 rowLow037 rowTop052_ok rowLow037_ok (by decide +kernel)

theorem box11010100100 : Box 192 16 252 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,16,252,6⟩ radix rowTop046 rowLow038 rowTop046_ok rowLow038_ok (by decide +kernel)

theorem box11010100101 : Box 192 16 258 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,16,258,6⟩ radix rowTop046 rowLow040 rowTop046_ok rowLow040_ok (by decide +kernel)

theorem box110101001100 : Box 208 8 252 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,8,252,6⟩ radix rowTop050 rowLow038 rowTop050_ok rowLow038_ok (by decide +kernel)

theorem box110101001101 : Box 216 8 252 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨216,8,252,6⟩ radix rowTop052 rowLow038 rowTop052_ok rowLow038_ok (by decide +kernel)

theorem box11010100111 : Box 208 16 258 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,16,258,6⟩ radix rowTop051 rowLow040 rowTop051_ok rowLow040_ok (by decide +kernel)

theorem box110101010000 : Box 224 8 240 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,8,240,6⟩ radix rowTop053 rowLow035 rowTop053_ok rowLow035_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
