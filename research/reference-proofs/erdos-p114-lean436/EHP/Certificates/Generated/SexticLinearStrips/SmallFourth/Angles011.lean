module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles007
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0001111101 : Box 192 32 90 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,90,6⟩ radix rowTop022 rowLow014 rowTop022_ok rowLow014_ok (by decide +kernel)

theorem box0001111110 : Box 224 32 84 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,84,6⟩ radix rowTop026 rowLow012 rowTop026_ok rowLow012_ok (by decide +kernel)

theorem box0001111111 : Box 224 32 90 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,90,6⟩ radix rowTop026 rowLow014 rowTop026_ok rowLow014_ok (by decide +kernel)

theorem box001000000 : Box 0 32 96 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,96,12⟩ radix rowTop001 rowLow015 rowTop001_ok rowLow015_ok (by decide +kernel)

theorem box001000001 : Box 32 32 96 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,96,12⟩ radix rowTop005 rowLow015 rowTop005_ok rowLow015_ok (by decide +kernel)

theorem box00100001 : Box 0 64 108 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,108,12⟩ radix rowTop002 rowLow016 rowTop002_ok rowLow016_ok (by decide +kernel)

theorem box001000100 : Box 64 32 96 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,96,12⟩ radix rowTop008 rowLow015 rowTop008_ok rowLow015_ok (by decide +kernel)

theorem box001000101 : Box 96 32 96 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,96,12⟩ radix rowTop012 rowLow015 rowTop012_ok rowLow015_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
