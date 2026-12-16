module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles056
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow031
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow032
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1100011000 : Box 128 32 588 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,588,6⟩ radix rowTop015 rowLow094 rowTop015_ok rowLow094_ok (by decide +kernel)

theorem box1100011001 : Box 128 32 594 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,594,6⟩ radix rowTop015 rowLow096 rowTop015_ok rowLow096_ok (by decide +kernel)

theorem box1100011010 : Box 160 32 588 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,588,6⟩ radix rowTop019 rowLow094 rowTop019_ok rowLow094_ok (by decide +kernel)

theorem box1100011011 : Box 160 32 594 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,594,6⟩ radix rowTop019 rowLow096 rowTop019_ok rowLow096_ok (by decide +kernel)

theorem box1100011100 : Box 192 32 588 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,588,6⟩ radix rowTop022 rowLow094 rowTop022_ok rowLow094_ok (by decide +kernel)

theorem box1100011101 : Box 192 32 594 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,594,6⟩ radix rowTop022 rowLow096 rowTop022_ok rowLow096_ok (by decide +kernel)

theorem box1100011110 : Box 224 32 588 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,588,6⟩ radix rowTop026 rowLow094 rowTop026_ok rowLow094_ok (by decide +kernel)

theorem box1100011111 : Box 224 32 594 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,594,6⟩ radix rowTop026 rowLow096 rowTop026_ok rowLow096_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
