module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles041
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow024
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow025
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow026

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10010010100 : Box 96 16 432 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,432,6⟩ radix rowTop011 rowLow072 rowTop011_ok rowLow072_ok (by decide +kernel)

theorem box10010010101 : Box 112 16 432 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,432,6⟩ radix rowTop013 rowLow072 rowTop013_ok rowLow072_ok (by decide +kernel)

theorem box1001001011 : Box 96 32 438 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,438,6⟩ radix rowTop012 rowLow074 rowTop012_ok rowLow074_ok (by decide +kernel)

theorem box100100110 : Box 64 32 444 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,444,12⟩ radix rowTop008 rowLow076 rowTop008_ok rowLow076_ok (by decide +kernel)

theorem box100100111 : Box 96 32 444 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,444,12⟩ radix rowTop012 rowLow076 rowTop012_ok rowLow076_ok (by decide +kernel)

theorem box10010100 : Box 0 64 456 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,456,12⟩ radix rowTop002 rowLow078 rowTop002_ok rowLow078_ok (by decide +kernel)

theorem box10010101 : Box 0 64 468 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,468,12⟩ radix rowTop002 rowLow079 rowTop002_ok rowLow079_ok (by decide +kernel)

theorem box10010110 : Box 64 64 456 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,456,12⟩ radix rowTop009 rowLow078 rowTop009_ok rowLow078_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
