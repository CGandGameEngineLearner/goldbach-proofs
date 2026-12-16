module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles040
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow023
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow024
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow025
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1000111110 : Box 224 32 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,420,6⟩ radix rowTop026 rowLow070 rowTop026_ok rowLow070_ok (by decide +kernel)

theorem box1000111111 : Box 224 32 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,426,6⟩ radix rowTop026 rowLow071 rowTop026_ok rowLow071_ok (by decide +kernel)

theorem box100100000 : Box 0 32 432 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,432,12⟩ radix rowTop001 rowLow073 rowTop001_ok rowLow073_ok (by decide +kernel)

theorem box100100001 : Box 32 32 432 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,432,12⟩ radix rowTop005 rowLow073 rowTop005_ok rowLow073_ok (by decide +kernel)

theorem box100100010 : Box 0 32 444 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,444,12⟩ radix rowTop001 rowLow076 rowTop001_ok rowLow076_ok (by decide +kernel)

theorem box100100011 : Box 32 32 444 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,444,12⟩ radix rowTop005 rowLow076 rowTop005_ok rowLow076_ok (by decide +kernel)

theorem box1001001000 : Box 64 32 432 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,432,6⟩ radix rowTop008 rowLow072 rowTop008_ok rowLow072_ok (by decide +kernel)

theorem box1001001001 : Box 64 32 438 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,438,6⟩ radix rowTop008 rowLow074 rowTop008_ok rowLow074_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
