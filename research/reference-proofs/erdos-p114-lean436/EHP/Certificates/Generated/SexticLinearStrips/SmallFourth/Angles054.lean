module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles050
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow029
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow030
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1011100110 : Box 96 32 552 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,552,6⟩ radix rowTop012 rowLow088 rowTop012_ok rowLow088_ok (by decide +kernel)

theorem box1011100111 : Box 96 32 558 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,558,6⟩ radix rowTop012 rowLow089 rowTop012_ok rowLow089_ok (by decide +kernel)

theorem box1011101000 : Box 0 32 564 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,564,6⟩ radix rowTop001 rowLow090 rowTop001_ok rowLow090_ok (by decide +kernel)

theorem box1011101001 : Box 32 32 564 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,564,6⟩ radix rowTop005 rowLow090 rowTop005_ok rowLow090_ok (by decide +kernel)

theorem box1011101010 : Box 0 32 570 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,570,6⟩ radix rowTop001 rowLow091 rowTop001_ok rowLow091_ok (by decide +kernel)

theorem box1011101011 : Box 32 32 570 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,570,6⟩ radix rowTop005 rowLow091 rowTop005_ok rowLow091_ok (by decide +kernel)

theorem box1011101100 : Box 64 32 564 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,564,6⟩ radix rowTop008 rowLow090 rowTop008_ok rowLow090_ok (by decide +kernel)

theorem box1011101101 : Box 64 32 570 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,570,6⟩ radix rowTop008 rowLow091 rowTop008_ok rowLow091_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
