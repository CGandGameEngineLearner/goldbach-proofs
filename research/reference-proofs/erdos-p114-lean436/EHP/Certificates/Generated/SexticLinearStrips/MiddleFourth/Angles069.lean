module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles065
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow007
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop019
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop017
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow009
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow011

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box11010011000 : Box 224 16 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,16,216,6⟩ radix rowTop054 rowLow022 rowTop054_ok rowLow022_ok (by decide +kernel)

theorem box11010011001 : Box 224 16 222 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,16,222,6⟩ radix rowTop054 rowLow026 rowTop054_ok rowLow026_ok (by decide +kernel)

theorem box1101001101 : Box 240 16 216 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨240,16,216,12⟩ radix rowTop058 rowLow023 rowTop058_ok rowLow023_ok (by decide +kernel)

theorem box110100111000 : Box 224 8 228 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,8,228,6⟩ radix rowTop053 rowLow029 rowTop053_ok rowLow029_ok (by decide +kernel)

theorem box110100111001 : Box 232 8 228 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨232,8,228,6⟩ radix rowTop056 rowLow029 rowTop056_ok rowLow029_ok (by decide +kernel)

theorem box1101001110100 : Box 224 8 234 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,8,234,3⟩ radix rowTop053 rowLow032 rowTop053_ok rowLow032_ok (by decide +kernel)

theorem box1101001110101 : Box 224 8 237 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,8,237,3⟩ radix rowTop053 rowLow034 rowTop053_ok rowLow034_ok (by decide +kernel)

theorem box110100111011 : Box 232 8 234 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨232,8,234,6⟩ radix rowTop056 rowLow033 rowTop056_ok rowLow033_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
