module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles060
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow034
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow033
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box110110110 : Box 64 32 660 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,660,12⟩ radix rowTop008 rowLow102 rowTop008_ok rowLow102_ok (by decide +kernel)

theorem box110110111 : Box 96 32 660 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,660,12⟩ radix rowTop012 rowLow102 rowTop012_ok rowLow102_ok (by decide +kernel)

theorem box11011100 : Box 128 64 648 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,648,12⟩ radix rowTop016 rowLow101 rowTop016_ok rowLow101_ok (by decide +kernel)

theorem box110111010 : Box 128 32 660 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,660,12⟩ radix rowTop015 rowLow102 rowTop015_ok rowLow102_ok (by decide +kernel)

theorem box110111011 : Box 160 32 660 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,660,12⟩ radix rowTop019 rowLow102 rowTop019_ok rowLow102_ok (by decide +kernel)

theorem box11011110 : Box 192 64 648 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,648,12⟩ radix rowTop023 rowLow101 rowTop023_ok rowLow101_ok (by decide +kernel)

theorem box110111110 : Box 192 32 660 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,660,12⟩ radix rowTop022 rowLow102 rowTop022_ok rowLow102_ok (by decide +kernel)

theorem box110111111 : Box 224 32 660 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,660,12⟩ radix rowTop026 rowLow102 rowTop026_ok rowLow102_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
