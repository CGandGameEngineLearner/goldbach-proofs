module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles063
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop017
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow007
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop016
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow009
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow011

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box11010010010 : Box 208 16 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,16,216,6⟩ radix rowTop051 rowLow022 rowTop051_ok rowLow022_ok (by decide +kernel)

theorem box110100100110 : Box 208 8 222 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,8,222,6⟩ radix rowTop050 rowLow026 rowTop050_ok rowLow026_ok (by decide +kernel)

theorem box110100100111 : Box 216 8 222 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨216,8,222,6⟩ radix rowTop052 rowLow026 rowTop052_ok rowLow026_ok (by decide +kernel)

theorem box1101001010000 : Box 192 8 228 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,8,228,3⟩ radix rowTop045 rowLow028 rowTop045_ok rowLow028_ok (by decide +kernel)

theorem box1101001010001 : Box 192 8 231 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,8,231,3⟩ radix rowTop045 rowLow031 rowTop045_ok rowLow031_ok (by decide +kernel)

theorem box1101001010010 : Box 200 8 228 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨200,8,228,3⟩ radix rowTop049 rowLow028 rowTop049_ok rowLow028_ok (by decide +kernel)

theorem box1101001010011 : Box 200 8 231 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨200,8,231,3⟩ radix rowTop049 rowLow031 rowTop049_ok rowLow031_ok (by decide +kernel)

theorem box110100101010 : Box 192 8 234 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,8,234,6⟩ radix rowTop045 rowLow033 rowTop045_ok rowLow033_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
