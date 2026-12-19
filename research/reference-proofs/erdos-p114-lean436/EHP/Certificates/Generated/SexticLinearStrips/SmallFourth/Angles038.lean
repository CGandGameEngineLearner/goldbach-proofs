module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles034
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow021
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow022
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box100001000 : Box 128 32 384 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,384,12⟩ radix rowTop015 rowLow064 rowTop015_ok rowLow064_ok (by decide +kernel)

theorem box100001001 : Box 160 32 384 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,384,12⟩ radix rowTop019 rowLow064 rowTop019_ok rowLow064_ok (by decide +kernel)

theorem box1000010100 : Box 128 32 396 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,396,6⟩ radix rowTop015 rowLow065 rowTop015_ok rowLow065_ok (by decide +kernel)

theorem box1000010101 : Box 128 32 402 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,402,6⟩ radix rowTop015 rowLow067 rowTop015_ok rowLow067_ok (by decide +kernel)

theorem box100001011 : Box 160 32 396 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,396,12⟩ radix rowTop019 rowLow066 rowTop019_ok rowLow066_ok (by decide +kernel)

theorem box10000110 : Box 192 64 384 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,384,12⟩ radix rowTop023 rowLow064 rowTop023_ok rowLow064_ok (by decide +kernel)

theorem box100001110 : Box 192 32 396 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,396,12⟩ radix rowTop022 rowLow066 rowTop022_ok rowLow066_ok (by decide +kernel)

theorem box100001111 : Box 224 32 396 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,396,12⟩ radix rowTop026 rowLow066 rowTop026_ok rowLow066_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
