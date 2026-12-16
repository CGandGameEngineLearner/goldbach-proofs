module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles007
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop009
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow014
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow016
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0010110111 : Box 112 16 252 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,252,12⟩ radix rowTop028 rowLow039 rowTop028_ok rowLow039_ok (by decide +kernel)

theorem box001011100 : Box 64 32 264 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,264,12⟩ radix rowTop017 rowLow042 rowTop017_ok rowLow042_ok (by decide +kernel)

theorem box001011101 : Box 64 32 276 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,276,12⟩ radix rowTop017 rowLow045 rowTop017_ok rowLow045_ok (by decide +kernel)

theorem box001011110 : Box 96 16 264 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,264,24⟩ radix rowTop024 rowLow043 rowTop024_ok rowLow043_ok (by decide +kernel)

theorem box001011111 : Box 112 16 264 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,264,24⟩ radix rowTop028 rowLow043 rowTop028_ok rowLow043_ok (by decide +kernel)

theorem box001100000 : Box 0 32 288 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,288,12⟩ radix rowTop002 rowLow046 rowTop002_ok rowLow046_ok (by decide +kernel)

theorem box001100001 : Box 0 32 300 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,300,12⟩ radix rowTop002 rowLow048 rowTop002_ok rowLow048_ok (by decide +kernel)

theorem box001100010 : Box 32 32 288 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,288,12⟩ radix rowTop010 rowLow046 rowTop010_ok rowLow046_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
