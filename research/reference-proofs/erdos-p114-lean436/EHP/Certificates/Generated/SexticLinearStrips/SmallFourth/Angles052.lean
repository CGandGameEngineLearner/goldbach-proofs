module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles048
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow028
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow029
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1011001110 : Box 96 32 540 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,540,6⟩ radix rowTop012 rowLow085 rowTop012_ok rowLow085_ok (by decide +kernel)

theorem box1011001111 : Box 96 32 546 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,546,6⟩ radix rowTop012 rowLow087 rowTop012_ok rowLow087_ok (by decide +kernel)

theorem box101101000 : Box 128 32 528 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,528,12⟩ radix rowTop015 rowLow084 rowTop015_ok rowLow084_ok (by decide +kernel)

theorem box101101001 : Box 160 32 528 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,528,12⟩ radix rowTop019 rowLow084 rowTop019_ok rowLow084_ok (by decide +kernel)

theorem box101101010 : Box 128 32 540 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,540,12⟩ radix rowTop015 rowLow086 rowTop015_ok rowLow086_ok (by decide +kernel)

theorem box101101011 : Box 160 32 540 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,540,12⟩ radix rowTop019 rowLow086 rowTop019_ok rowLow086_ok (by decide +kernel)

theorem box101101100 : Box 192 32 528 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,528,12⟩ radix rowTop022 rowLow084 rowTop022_ok rowLow084_ok (by decide +kernel)

theorem box101101101 : Box 224 32 528 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,528,12⟩ radix rowTop026 rowLow084 rowTop026_ok rowLow084_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
