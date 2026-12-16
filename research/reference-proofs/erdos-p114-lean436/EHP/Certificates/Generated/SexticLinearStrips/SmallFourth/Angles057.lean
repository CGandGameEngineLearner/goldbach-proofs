module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles053
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow030
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow031
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1011111110 : Box 224 32 564 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,564,6⟩ radix rowTop026 rowLow090 rowTop026_ok rowLow090_ok (by decide +kernel)

theorem box1011111111 : Box 224 32 570 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,570,6⟩ radix rowTop026 rowLow091 rowTop026_ok rowLow091_ok (by decide +kernel)

theorem box1100000000 : Box 0 32 576 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,576,6⟩ radix rowTop001 rowLow092 rowTop001_ok rowLow092_ok (by decide +kernel)

theorem box1100000001 : Box 0 32 582 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,582,6⟩ radix rowTop001 rowLow093 rowTop001_ok rowLow093_ok (by decide +kernel)

theorem box1100000010 : Box 32 32 576 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,576,6⟩ radix rowTop005 rowLow092 rowTop005_ok rowLow092_ok (by decide +kernel)

theorem box1100000011 : Box 32 32 582 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,582,6⟩ radix rowTop005 rowLow093 rowTop005_ok rowLow093_ok (by decide +kernel)

theorem box1100000100 : Box 64 32 576 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,576,6⟩ radix rowTop008 rowLow092 rowTop008_ok rowLow092_ok (by decide +kernel)

theorem box1100000101 : Box 64 32 582 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,582,6⟩ radix rowTop008 rowLow093 rowTop008_ok rowLow093_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
