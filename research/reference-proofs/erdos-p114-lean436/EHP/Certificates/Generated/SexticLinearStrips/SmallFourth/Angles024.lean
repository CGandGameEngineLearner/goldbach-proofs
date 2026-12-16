module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles020
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow010
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop009
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow011
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box01001101001 : Box 208 16 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,16,216,6⟩ radix rowTop024 rowLow031 rowTop024_ok rowLow031_ok (by decide +kernel)

theorem box0100110101 : Box 192 32 222 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,222,6⟩ radix rowTop022 rowLow032 rowTop022_ok rowLow032_ok (by decide +kernel)

theorem box01001101100 : Box 224 16 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,16,216,6⟩ radix rowTop025 rowLow031 rowTop025_ok rowLow031_ok (by decide +kernel)

theorem box01001101101 : Box 240 16 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨240,16,216,6⟩ radix rowTop027 rowLow031 rowTop027_ok rowLow031_ok (by decide +kernel)

theorem box0100110111 : Box 224 32 222 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,222,6⟩ radix rowTop026 rowLow032 rowTop026_ok rowLow032_ok (by decide +kernel)

theorem box0100111000 : Box 128 32 228 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,228,6⟩ radix rowTop015 rowLow033 rowTop015_ok rowLow033_ok (by decide +kernel)

theorem box0100111001 : Box 128 32 234 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,234,6⟩ radix rowTop015 rowLow035 rowTop015_ok rowLow035_ok (by decide +kernel)

theorem box0100111010 : Box 160 32 228 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,228,6⟩ radix rowTop019 rowLow033 rowTop019_ok rowLow033_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
