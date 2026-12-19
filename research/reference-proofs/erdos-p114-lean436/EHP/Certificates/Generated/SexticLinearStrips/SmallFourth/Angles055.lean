module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles051
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow030
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow029
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1011101110 : Box 96 32 564 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,564,6⟩ radix rowTop012 rowLow090 rowTop012_ok rowLow090_ok (by decide +kernel)

theorem box1011101111 : Box 96 32 570 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,570,6⟩ radix rowTop012 rowLow091 rowTop012_ok rowLow091_ok (by decide +kernel)

theorem box1011110000 : Box 128 32 552 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,552,6⟩ radix rowTop015 rowLow088 rowTop015_ok rowLow088_ok (by decide +kernel)

theorem box1011110001 : Box 128 32 558 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,558,6⟩ radix rowTop015 rowLow089 rowTop015_ok rowLow089_ok (by decide +kernel)

theorem box1011110010 : Box 160 32 552 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,552,6⟩ radix rowTop019 rowLow088 rowTop019_ok rowLow088_ok (by decide +kernel)

theorem box1011110011 : Box 160 32 558 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,558,6⟩ radix rowTop019 rowLow089 rowTop019_ok rowLow089_ok (by decide +kernel)

theorem box1011110100 : Box 192 32 552 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,552,6⟩ radix rowTop022 rowLow088 rowTop022_ok rowLow088_ok (by decide +kernel)

theorem box1011110101 : Box 192 32 558 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,558,6⟩ radix rowTop022 rowLow089 rowTop022_ok rowLow089_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
