module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles008
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow016
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow017
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box001100011 : Box 32 32 300 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,300,12⟩ radix rowTop010 rowLow048 rowTop010_ok rowLow048_ok (by decide +kernel)

theorem box001100100 : Box 0 32 312 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,312,12⟩ radix rowTop002 rowLow049 rowTop002_ok rowLow049_ok (by decide +kernel)

theorem box001100101 : Box 0 32 324 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,324,12⟩ radix rowTop002 rowLow051 rowTop002_ok rowLow051_ok (by decide +kernel)

theorem box001100110 : Box 32 32 312 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,312,12⟩ radix rowTop010 rowLow049 rowTop010_ok rowLow049_ok (by decide +kernel)

theorem box001100111 : Box 32 32 324 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,324,12⟩ radix rowTop010 rowLow051 rowTop010_ok rowLow051_ok (by decide +kernel)

theorem box00110100 : Box 64 32 288 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,288,24⟩ radix rowTop017 rowLow047 rowTop017_ok rowLow047_ok (by decide +kernel)

theorem box00110101 : Box 96 32 288 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,288,24⟩ radix rowTop025 rowLow047 rowTop025_ok rowLow047_ok (by decide +kernel)

theorem box00110110 : Box 64 32 312 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,312,24⟩ radix rowTop017 rowLow050 rowTop017_ok rowLow050_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
