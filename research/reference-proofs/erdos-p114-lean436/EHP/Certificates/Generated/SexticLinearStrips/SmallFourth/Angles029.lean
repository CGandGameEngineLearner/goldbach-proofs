module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles025
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow014
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow015
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow016
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box010111110 : Box 192 64 276 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,276,6⟩ radix rowTop023 rowLow043 rowTop023_ok rowLow043_ok (by decide +kernel)

theorem box0101111110 : Box 192 32 282 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,282,6⟩ radix rowTop022 rowLow045 rowTop022_ok rowLow045_ok (by decide +kernel)

theorem box0101111111 : Box 224 32 282 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,282,6⟩ radix rowTop026 rowLow045 rowTop026_ok rowLow045_ok (by decide +kernel)

theorem box01100000 : Box 0 64 288 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,288,12⟩ radix rowTop002 rowLow047 rowTop002_ok rowLow047_ok (by decide +kernel)

theorem box01100001 : Box 0 64 300 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,300,12⟩ radix rowTop002 rowLow049 rowTop002_ok rowLow049_ok (by decide +kernel)

theorem box011000100 : Box 64 32 288 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,288,12⟩ radix rowTop008 rowLow047 rowTop008_ok rowLow047_ok (by decide +kernel)

theorem box011000101 : Box 96 32 288 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,288,12⟩ radix rowTop012 rowLow047 rowTop012_ok rowLow047_ok (by decide +kernel)

theorem box011000110 : Box 64 32 300 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,300,12⟩ radix rowTop008 rowLow049 rowTop008_ok rowLow049_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
