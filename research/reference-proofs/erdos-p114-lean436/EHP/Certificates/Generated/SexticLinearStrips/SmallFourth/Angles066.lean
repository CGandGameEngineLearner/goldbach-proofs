module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles062
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow034
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow035
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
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

theorem box1110001100 : Box 64 32 684 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,684,6⟩ radix rowTop008 rowLow104 rowTop008_ok rowLow104_ok (by decide +kernel)

theorem box1110001101 : Box 64 32 690 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,690,6⟩ radix rowTop008 rowLow105 rowTop008_ok rowLow105_ok (by decide +kernel)

theorem box1110001110 : Box 96 32 684 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,684,6⟩ radix rowTop012 rowLow104 rowTop012_ok rowLow104_ok (by decide +kernel)

theorem box1110001111 : Box 96 32 690 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,690,6⟩ radix rowTop012 rowLow105 rowTop012_ok rowLow105_ok (by decide +kernel)

theorem box111001000 : Box 128 32 672 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,672,12⟩ radix rowTop015 rowLow103 rowTop015_ok rowLow103_ok (by decide +kernel)

theorem box111001001 : Box 160 32 672 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,672,12⟩ radix rowTop019 rowLow103 rowTop019_ok rowLow103_ok (by decide +kernel)

theorem box111001010 : Box 192 32 672 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,672,12⟩ radix rowTop022 rowLow103 rowTop022_ok rowLow103_ok (by decide +kernel)

theorem box111001011 : Box 224 32 672 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,672,12⟩ radix rowTop026 rowLow103 rowTop026_ok rowLow103_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
