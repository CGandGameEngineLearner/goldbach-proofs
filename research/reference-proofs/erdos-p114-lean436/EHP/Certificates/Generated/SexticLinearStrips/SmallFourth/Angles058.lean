module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles054
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow030
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow031
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow032

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1100000110 : Box 96 32 576 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,576,6⟩ radix rowTop012 rowLow092 rowTop012_ok rowLow092_ok (by decide +kernel)

theorem box1100000111 : Box 96 32 582 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,582,6⟩ radix rowTop012 rowLow093 rowTop012_ok rowLow093_ok (by decide +kernel)

theorem box110000100 : Box 0 32 588 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,588,12⟩ radix rowTop001 rowLow095 rowTop001_ok rowLow095_ok (by decide +kernel)

theorem box110000101 : Box 32 32 588 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,588,12⟩ radix rowTop005 rowLow095 rowTop005_ok rowLow095_ok (by decide +kernel)

theorem box1100001100 : Box 64 32 588 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,588,6⟩ radix rowTop008 rowLow094 rowTop008_ok rowLow094_ok (by decide +kernel)

theorem box1100001101 : Box 64 32 594 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,594,6⟩ radix rowTop008 rowLow096 rowTop008_ok rowLow096_ok (by decide +kernel)

theorem box1100001110 : Box 96 32 588 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,588,6⟩ radix rowTop012 rowLow094 rowTop012_ok rowLow094_ok (by decide +kernel)

theorem box1100001111 : Box 96 32 594 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,594,6⟩ radix rowTop012 rowLow096 rowTop012_ok rowLow096_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
