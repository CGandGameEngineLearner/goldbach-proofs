module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles064
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop016
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow011
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow009
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop017

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box110100101011 : Box 200 8 234 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨200,8,234,6⟩ radix rowTop049 rowLow033 rowTop049_ok rowLow033_ok (by decide +kernel)

theorem box1101001011000 : Box 208 8 228 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,8,228,3⟩ radix rowTop050 rowLow028 rowTop050_ok rowLow028_ok (by decide +kernel)

theorem box1101001011001 : Box 208 8 231 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,8,231,3⟩ radix rowTop050 rowLow031 rowTop050_ok rowLow031_ok (by decide +kernel)

theorem box1101001011010 : Box 216 8 228 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨216,8,228,3⟩ radix rowTop052 rowLow028 rowTop052_ok rowLow028_ok (by decide +kernel)

theorem box1101001011011 : Box 216 8 231 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨216,8,231,3⟩ radix rowTop052 rowLow031 rowTop052_ok rowLow031_ok (by decide +kernel)

theorem box110100101110 : Box 208 8 234 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,8,234,6⟩ radix rowTop050 rowLow033 rowTop050_ok rowLow033_ok (by decide +kernel)

theorem box1101001011110 : Box 216 8 234 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨216,8,234,3⟩ radix rowTop052 rowLow032 rowTop052_ok rowLow032_ok (by decide +kernel)

theorem box1101001011111 : Box 216 8 237 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨216,8,237,3⟩ radix rowTop052 rowLow034 rowTop052_ok rowLow034_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
