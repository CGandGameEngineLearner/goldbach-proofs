module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles033
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow030
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow031
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box01011001 : Box 32 32 528 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,528,24⟩ radix rowTop010 rowLow091 rowTop010_ok rowLow091_ok (by decide +kernel)

theorem box010110100 : Box 0 32 552 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,552,12⟩ radix rowTop002 rowLow092 rowTop002_ok rowLow092_ok (by decide +kernel)

theorem box010110101 : Box 0 32 564 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,564,12⟩ radix rowTop002 rowLow094 rowTop002_ok rowLow094_ok (by decide +kernel)

theorem box010110110 : Box 32 32 552 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,552,12⟩ radix rowTop010 rowLow092 rowTop010_ok rowLow092_ok (by decide +kernel)

theorem box010110111 : Box 32 32 564 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,564,12⟩ radix rowTop010 rowLow094 rowTop010_ok rowLow094_ok (by decide +kernel)

theorem box01011100 : Box 64 32 528 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,528,24⟩ radix rowTop017 rowLow091 rowTop017_ok rowLow091_ok (by decide +kernel)

theorem box01011101 : Box 96 32 528 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,528,24⟩ radix rowTop025 rowLow091 rowTop025_ok rowLow091_ok (by decide +kernel)

theorem box01011110 : Box 64 32 552 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,552,24⟩ radix rowTop017 rowLow093 rowTop017_ok rowLow093_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
