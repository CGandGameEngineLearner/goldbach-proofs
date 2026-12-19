module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles026
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow016
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow017
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box011000111 : Box 96 32 300 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,300,12⟩ radix rowTop012 rowLow049 rowTop012_ok rowLow049_ok (by decide +kernel)

theorem box011001000 : Box 0 32 312 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,312,12⟩ radix rowTop001 rowLow050 rowTop001_ok rowLow050_ok (by decide +kernel)

theorem box011001001 : Box 32 32 312 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,312,12⟩ radix rowTop005 rowLow050 rowTop005_ok rowLow050_ok (by decide +kernel)

theorem box011001010 : Box 0 32 324 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,324,12⟩ radix rowTop001 rowLow051 rowTop001_ok rowLow051_ok (by decide +kernel)

theorem box011001011 : Box 32 32 324 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,324,12⟩ radix rowTop005 rowLow051 rowTop005_ok rowLow051_ok (by decide +kernel)

theorem box01100110 : Box 64 64 312 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,312,12⟩ radix rowTop009 rowLow050 rowTop009_ok rowLow050_ok (by decide +kernel)

theorem box011001110 : Box 64 32 324 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,324,12⟩ radix rowTop008 rowLow051 rowTop008_ok rowLow051_ok (by decide +kernel)

theorem box011001111 : Box 96 32 324 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,324,12⟩ radix rowTop012 rowLow051 rowTop012_ok rowLow051_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
