module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles047
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow028
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow029
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1011000100 : Box 0 32 540 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,540,6⟩ radix rowTop001 rowLow085 rowTop001_ok rowLow085_ok (by decide +kernel)

theorem box1011000101 : Box 0 32 546 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,546,6⟩ radix rowTop001 rowLow087 rowTop001_ok rowLow087_ok (by decide +kernel)

theorem box1011000110 : Box 32 32 540 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,540,6⟩ radix rowTop005 rowLow085 rowTop005_ok rowLow085_ok (by decide +kernel)

theorem box1011000111 : Box 32 32 546 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,546,6⟩ radix rowTop005 rowLow087 rowTop005_ok rowLow087_ok (by decide +kernel)

theorem box101100100 : Box 64 32 528 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,528,12⟩ radix rowTop008 rowLow084 rowTop008_ok rowLow084_ok (by decide +kernel)

theorem box101100101 : Box 96 32 528 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,528,12⟩ radix rowTop012 rowLow084 rowTop012_ok rowLow084_ok (by decide +kernel)

theorem box1011001100 : Box 64 32 540 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,540,6⟩ radix rowTop008 rowLow085 rowTop008_ok rowLow085_ok (by decide +kernel)

theorem box1011001101 : Box 64 32 546 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,546,6⟩ radix rowTop008 rowLow087 rowTop008_ok rowLow087_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
