module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles027
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow015
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow016
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box011010000 : Box 128 32 288 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,288,12⟩ radix rowTop015 rowLow047 rowTop015_ok rowLow047_ok (by decide +kernel)

theorem box011010001 : Box 160 32 288 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,288,12⟩ radix rowTop019 rowLow047 rowTop019_ok rowLow047_ok (by decide +kernel)

theorem box011010010 : Box 128 32 300 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,300,12⟩ radix rowTop015 rowLow049 rowTop015_ok rowLow049_ok (by decide +kernel)

theorem box011010011 : Box 160 32 300 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,300,12⟩ radix rowTop019 rowLow049 rowTop019_ok rowLow049_ok (by decide +kernel)

theorem box0110101000 : Box 192 32 288 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,288,6⟩ radix rowTop022 rowLow046 rowTop022_ok rowLow046_ok (by decide +kernel)

theorem box0110101001 : Box 224 32 288 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,288,6⟩ radix rowTop026 rowLow046 rowTop026_ok rowLow046_ok (by decide +kernel)

theorem box0110101010 : Box 192 32 294 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,294,6⟩ radix rowTop022 rowLow048 rowTop022_ok rowLow048_ok (by decide +kernel)

theorem box0110101011 : Box 224 32 294 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,294,6⟩ radix rowTop026 rowLow048 rowTop026_ok rowLow048_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
