module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles066
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow035
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1110110000 : Box 128 32 696 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,696,6⟩ radix rowTop015 rowLow106 rowTop015_ok rowLow106_ok (by decide +kernel)

theorem box1110110001 : Box 128 32 702 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,702,6⟩ radix rowTop015 rowLow107 rowTop015_ok rowLow107_ok (by decide +kernel)

theorem box1110110010 : Box 160 32 696 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,696,6⟩ radix rowTop019 rowLow106 rowTop019_ok rowLow106_ok (by decide +kernel)

theorem box1110110011 : Box 160 32 702 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,702,6⟩ radix rowTop019 rowLow107 rowTop019_ok rowLow107_ok (by decide +kernel)

theorem box1110110100 : Box 192 32 696 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,696,6⟩ radix rowTop022 rowLow106 rowTop022_ok rowLow106_ok (by decide +kernel)

theorem box1110110101 : Box 224 32 696 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,696,6⟩ radix rowTop026 rowLow106 rowTop026_ok rowLow106_ok (by decide +kernel)

theorem box1110110110 : Box 192 32 702 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,702,6⟩ radix rowTop022 rowLow107 rowTop022_ok rowLow107_ok (by decide +kernel)

theorem box1110110111 : Box 224 32 702 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,702,6⟩ radix rowTop026 rowLow107 rowTop026_ok rowLow107_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
