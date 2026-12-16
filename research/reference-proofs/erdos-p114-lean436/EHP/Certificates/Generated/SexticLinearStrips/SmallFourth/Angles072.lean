module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles068
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow036
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow037
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1111000000 : Box 0 32 720 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,720,6⟩ radix rowTop001 rowLow110 rowTop001_ok rowLow110_ok (by decide +kernel)

theorem box1111000001 : Box 0 32 726 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,726,6⟩ radix rowTop001 rowLow112 rowTop001_ok rowLow112_ok (by decide +kernel)

theorem box111100001 : Box 32 32 720 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,720,12⟩ radix rowTop005 rowLow111 rowTop005_ok rowLow111_ok (by decide +kernel)

theorem box1111000100 : Box 64 32 720 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,720,6⟩ radix rowTop008 rowLow110 rowTop008_ok rowLow110_ok (by decide +kernel)

theorem box1111000101 : Box 64 32 726 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,726,6⟩ radix rowTop008 rowLow112 rowTop008_ok rowLow112_ok (by decide +kernel)

theorem box1111000110 : Box 96 32 720 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,720,6⟩ radix rowTop012 rowLow110 rowTop012_ok rowLow110_ok (by decide +kernel)

theorem box1111000111 : Box 96 32 726 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,726,6⟩ radix rowTop012 rowLow112 rowTop012_ok rowLow112_ok (by decide +kernel)

theorem box111100100 : Box 0 32 732 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,732,12⟩ radix rowTop001 rowLow113 rowTop001_ok rowLow113_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
