module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles029
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow017
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow018
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow019

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0111000000 : Box 0 32 336 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,336,6⟩ radix rowTop001 rowLow052 rowTop001_ok rowLow052_ok (by decide +kernel)

theorem box0111000001 : Box 0 32 342 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,342,6⟩ radix rowTop001 rowLow054 rowTop001_ok rowLow054_ok (by decide +kernel)

theorem box011100001 : Box 32 32 336 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,336,12⟩ radix rowTop005 rowLow053 rowTop005_ok rowLow053_ok (by decide +kernel)

theorem box011100010 : Box 64 32 336 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,336,12⟩ radix rowTop008 rowLow053 rowTop008_ok rowLow053_ok (by decide +kernel)

theorem box011100011 : Box 96 32 336 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,336,12⟩ radix rowTop012 rowLow053 rowTop012_ok rowLow053_ok (by decide +kernel)

theorem box0111001000 : Box 0 32 348 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,348,6⟩ radix rowTop001 rowLow055 rowTop001_ok rowLow055_ok (by decide +kernel)

theorem box0111001001 : Box 32 32 348 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,348,6⟩ radix rowTop005 rowLow055 rowTop005_ok rowLow055_ok (by decide +kernel)

theorem box0111001010 : Box 0 32 354 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,354,6⟩ radix rowTop001 rowLow057 rowTop001_ok rowLow057_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
