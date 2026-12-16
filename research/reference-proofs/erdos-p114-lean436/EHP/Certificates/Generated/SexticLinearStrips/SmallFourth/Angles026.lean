module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles022
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow012
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow013
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box010100100 : Box 64 32 240 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,240,12⟩ radix rowTop008 rowLow037 rowTop008_ok rowLow037_ok (by decide +kernel)

theorem box010100101 : Box 96 32 240 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,240,12⟩ radix rowTop012 rowLow037 rowTop012_ok rowLow037_ok (by decide +kernel)

theorem box01010011 : Box 64 64 252 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,252,12⟩ radix rowTop009 rowLow039 rowTop009_ok rowLow039_ok (by decide +kernel)

theorem box010101000 : Box 128 32 240 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,240,12⟩ radix rowTop015 rowLow037 rowTop015_ok rowLow037_ok (by decide +kernel)

theorem box0101010010 : Box 160 32 240 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,240,6⟩ radix rowTop019 rowLow036 rowTop019_ok rowLow036_ok (by decide +kernel)

theorem box0101010011 : Box 160 32 246 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,246,6⟩ radix rowTop019 rowLow038 rowTop019_ok rowLow038_ok (by decide +kernel)

theorem box0101010100 : Box 192 32 240 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,240,6⟩ radix rowTop022 rowLow036 rowTop022_ok rowLow036_ok (by decide +kernel)

theorem box0101010101 : Box 192 32 246 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,246,6⟩ radix rowTop022 rowLow038 rowTop022_ok rowLow038_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
