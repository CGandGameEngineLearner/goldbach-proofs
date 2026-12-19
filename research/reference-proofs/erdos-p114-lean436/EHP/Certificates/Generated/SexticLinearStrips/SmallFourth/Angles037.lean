module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles033
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow021
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow022
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1000000110 : Box 32 32 396 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,396,6⟩ radix rowTop005 rowLow065 rowTop005_ok rowLow065_ok (by decide +kernel)

theorem box1000000111 : Box 32 32 402 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,402,6⟩ radix rowTop005 rowLow067 rowTop005_ok rowLow067_ok (by decide +kernel)

theorem box100000100 : Box 64 32 384 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,384,12⟩ radix rowTop008 rowLow064 rowTop008_ok rowLow064_ok (by decide +kernel)

theorem box100000101 : Box 96 32 384 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,384,12⟩ radix rowTop012 rowLow064 rowTop012_ok rowLow064_ok (by decide +kernel)

theorem box1000001100 : Box 64 32 396 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,396,6⟩ radix rowTop008 rowLow065 rowTop008_ok rowLow065_ok (by decide +kernel)

theorem box1000001101 : Box 64 32 402 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,402,6⟩ radix rowTop008 rowLow067 rowTop008_ok rowLow067_ok (by decide +kernel)

theorem box1000001110 : Box 96 32 396 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,396,6⟩ radix rowTop012 rowLow065 rowTop012_ok rowLow065_ok (by decide +kernel)

theorem box1000001111 : Box 96 32 402 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,402,6⟩ radix rowTop012 rowLow067 rowTop012_ok rowLow067_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
