module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles052
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow029
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow030
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1011110110 : Box 224 32 552 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,552,6⟩ radix rowTop026 rowLow088 rowTop026_ok rowLow088_ok (by decide +kernel)

theorem box1011110111 : Box 224 32 558 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,558,6⟩ radix rowTop026 rowLow089 rowTop026_ok rowLow089_ok (by decide +kernel)

theorem box1011111000 : Box 128 32 564 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,564,6⟩ radix rowTop015 rowLow090 rowTop015_ok rowLow090_ok (by decide +kernel)

theorem box1011111001 : Box 128 32 570 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,570,6⟩ radix rowTop015 rowLow091 rowTop015_ok rowLow091_ok (by decide +kernel)

theorem box1011111010 : Box 160 32 564 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,564,6⟩ radix rowTop019 rowLow090 rowTop019_ok rowLow090_ok (by decide +kernel)

theorem box1011111011 : Box 160 32 570 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,570,6⟩ radix rowTop019 rowLow091 rowTop019_ok rowLow091_ok (by decide +kernel)

theorem box1011111100 : Box 192 32 564 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,564,6⟩ radix rowTop022 rowLow090 rowTop022_ok rowLow090_ok (by decide +kernel)

theorem box1011111101 : Box 192 32 570 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,570,6⟩ radix rowTop022 rowLow091 rowTop022_ok rowLow091_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
