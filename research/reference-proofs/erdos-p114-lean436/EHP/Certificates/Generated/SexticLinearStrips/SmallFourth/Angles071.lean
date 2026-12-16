module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles067
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow036
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1110111000 : Box 128 32 708 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,708,6⟩ radix rowTop015 rowLow108 rowTop015_ok rowLow108_ok (by decide +kernel)

theorem box1110111001 : Box 128 32 714 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,714,6⟩ radix rowTop015 rowLow109 rowTop015_ok rowLow109_ok (by decide +kernel)

theorem box1110111010 : Box 160 32 708 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,708,6⟩ radix rowTop019 rowLow108 rowTop019_ok rowLow108_ok (by decide +kernel)

theorem box1110111011 : Box 160 32 714 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,714,6⟩ radix rowTop019 rowLow109 rowTop019_ok rowLow109_ok (by decide +kernel)

theorem box1110111100 : Box 192 32 708 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,708,6⟩ radix rowTop022 rowLow108 rowTop022_ok rowLow108_ok (by decide +kernel)

theorem box1110111101 : Box 224 32 708 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,708,6⟩ radix rowTop026 rowLow108 rowTop026_ok rowLow108_ok (by decide +kernel)

theorem box1110111110 : Box 192 32 714 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,714,6⟩ radix rowTop022 rowLow109 rowTop022_ok rowLow109_ok (by decide +kernel)

theorem box1110111111 : Box 224 32 714 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,714,6⟩ radix rowTop026 rowLow109 rowTop026_ok rowLow109_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
