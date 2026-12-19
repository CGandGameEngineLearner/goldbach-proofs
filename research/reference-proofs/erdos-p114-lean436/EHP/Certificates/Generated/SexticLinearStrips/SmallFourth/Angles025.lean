module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles021
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow011
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow012
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow013

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0100111011 : Box 160 32 234 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,234,6⟩ radix rowTop019 rowLow035 rowTop019_ok rowLow035_ok (by decide +kernel)

theorem box0100111100 : Box 192 32 228 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,228,6⟩ radix rowTop022 rowLow033 rowTop022_ok rowLow033_ok (by decide +kernel)

theorem box0100111101 : Box 192 32 234 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,234,6⟩ radix rowTop022 rowLow035 rowTop022_ok rowLow035_ok (by decide +kernel)

theorem box0100111110 : Box 224 32 228 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,228,6⟩ radix rowTop026 rowLow033 rowTop026_ok rowLow033_ok (by decide +kernel)

theorem box0100111111 : Box 224 32 234 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,234,6⟩ radix rowTop026 rowLow035 rowTop026_ok rowLow035_ok (by decide +kernel)

theorem box010100000 : Box 0 32 240 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,240,12⟩ radix rowTop001 rowLow037 rowTop001_ok rowLow037_ok (by decide +kernel)

theorem box010100001 : Box 32 32 240 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,240,12⟩ radix rowTop005 rowLow037 rowTop005_ok rowLow037_ok (by decide +kernel)

theorem box01010001 : Box 0 64 252 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,252,12⟩ radix rowTop002 rowLow039 rowTop002_ok rowLow039_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
