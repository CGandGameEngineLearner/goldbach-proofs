module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles063
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow034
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

theorem box1110011000 : Box 128 32 684 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,684,6⟩ radix rowTop015 rowLow104 rowTop015_ok rowLow104_ok (by decide +kernel)

theorem box1110011001 : Box 128 32 690 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,690,6⟩ radix rowTop015 rowLow105 rowTop015_ok rowLow105_ok (by decide +kernel)

theorem box1110011010 : Box 160 32 684 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,684,6⟩ radix rowTop019 rowLow104 rowTop019_ok rowLow104_ok (by decide +kernel)

theorem box1110011011 : Box 160 32 690 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,690,6⟩ radix rowTop019 rowLow105 rowTop019_ok rowLow105_ok (by decide +kernel)

theorem box1110011100 : Box 192 32 684 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,684,6⟩ radix rowTop022 rowLow104 rowTop022_ok rowLow104_ok (by decide +kernel)

theorem box1110011101 : Box 192 32 690 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,690,6⟩ radix rowTop022 rowLow105 rowTop022_ok rowLow105_ok (by decide +kernel)

theorem box1110011110 : Box 224 32 684 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,684,6⟩ radix rowTop026 rowLow104 rowTop026_ok rowLow104_ok (by decide +kernel)

theorem box1110011111 : Box 224 32 690 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,690,6⟩ radix rowTop026 rowLow105 rowTop026_ok rowLow105_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
