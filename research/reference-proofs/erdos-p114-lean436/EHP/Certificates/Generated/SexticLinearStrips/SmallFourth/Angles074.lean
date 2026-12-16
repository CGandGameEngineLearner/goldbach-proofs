module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles070
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow036
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow037
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1111100000 : Box 128 32 720 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,720,6⟩ radix rowTop015 rowLow110 rowTop015_ok rowLow110_ok (by decide +kernel)

theorem box1111100001 : Box 128 32 726 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,726,6⟩ radix rowTop015 rowLow112 rowTop015_ok rowLow112_ok (by decide +kernel)

theorem box1111100010 : Box 160 32 720 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,720,6⟩ radix rowTop019 rowLow110 rowTop019_ok rowLow110_ok (by decide +kernel)

theorem box1111100011 : Box 160 32 726 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,726,6⟩ radix rowTop019 rowLow112 rowTop019_ok rowLow112_ok (by decide +kernel)

theorem box111110010 : Box 192 32 720 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,720,12⟩ radix rowTop022 rowLow111 rowTop022_ok rowLow111_ok (by decide +kernel)

theorem box1111100110 : Box 224 32 720 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,720,6⟩ radix rowTop026 rowLow110 rowTop026_ok rowLow110_ok (by decide +kernel)

theorem box1111100111 : Box 224 32 726 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,726,6⟩ radix rowTop026 rowLow112 rowTop026_ok rowLow112_ok (by decide +kernel)

theorem box111110100 : Box 128 32 732 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,732,12⟩ radix rowTop015 rowLow113 rowTop015_ok rowLow113_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
