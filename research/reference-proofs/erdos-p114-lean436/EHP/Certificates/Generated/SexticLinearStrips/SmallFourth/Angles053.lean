module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles049
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow028
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow029
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box101101110 : Box 192 32 540 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,540,12⟩ radix rowTop022 rowLow086 rowTop022_ok rowLow086_ok (by decide +kernel)

theorem box101101111 : Box 224 32 540 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,540,12⟩ radix rowTop026 rowLow086 rowTop026_ok rowLow086_ok (by decide +kernel)

theorem box1011100000 : Box 0 32 552 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,552,6⟩ radix rowTop001 rowLow088 rowTop001_ok rowLow088_ok (by decide +kernel)

theorem box1011100001 : Box 0 32 558 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,558,6⟩ radix rowTop001 rowLow089 rowTop001_ok rowLow089_ok (by decide +kernel)

theorem box1011100010 : Box 32 32 552 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,552,6⟩ radix rowTop005 rowLow088 rowTop005_ok rowLow088_ok (by decide +kernel)

theorem box1011100011 : Box 32 32 558 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,558,6⟩ radix rowTop005 rowLow089 rowTop005_ok rowLow089_ok (by decide +kernel)

theorem box1011100100 : Box 64 32 552 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,552,6⟩ radix rowTop008 rowLow088 rowTop008_ok rowLow088_ok (by decide +kernel)

theorem box1011100101 : Box 64 32 558 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,558,6⟩ radix rowTop008 rowLow089 rowTop008_ok rowLow089_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
