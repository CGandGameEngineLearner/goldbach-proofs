module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles006
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow014
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop009

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00101010 : Box 0 32 264 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,264,24⟩ radix rowTop002 rowLow043 rowTop002_ok rowLow043_ok (by decide +kernel)

theorem box001010110 : Box 32 32 264 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,264,12⟩ radix rowTop010 rowLow042 rowTop010_ok rowLow042_ok (by decide +kernel)

theorem box001010111 : Box 32 32 276 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,276,12⟩ radix rowTop010 rowLow045 rowTop010_ok rowLow045_ok (by decide +kernel)

theorem box001011000 : Box 64 32 240 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,240,12⟩ radix rowTop017 rowLow036 rowTop017_ok rowLow036_ok (by decide +kernel)

theorem box001011001 : Box 64 32 252 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,252,12⟩ radix rowTop017 rowLow039 rowTop017_ok rowLow039_ok (by decide +kernel)

theorem box0010110100 : Box 96 16 240 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,240,12⟩ radix rowTop024 rowLow036 rowTop024_ok rowLow036_ok (by decide +kernel)

theorem box0010110101 : Box 112 16 240 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,240,12⟩ radix rowTop028 rowLow036 rowTop028_ok rowLow036_ok (by decide +kernel)

theorem box0010110110 : Box 96 16 252 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,252,12⟩ radix rowTop024 rowLow039 rowTop024_ok rowLow039_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
