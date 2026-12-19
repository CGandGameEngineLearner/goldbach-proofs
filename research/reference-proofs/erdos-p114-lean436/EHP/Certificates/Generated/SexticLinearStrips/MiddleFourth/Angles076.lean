module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles072
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow016
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow017
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow020

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box110110110 : Box 224 32 312 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,312,12⟩ radix rowTop055 rowLow049 rowTop055_ok rowLow049_ok (by decide +kernel)

theorem box110110111 : Box 224 32 324 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,324,12⟩ radix rowTop055 rowLow051 rowTop055_ok rowLow051_ok (by decide +kernel)

theorem box110111000 : Box 192 32 336 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,336,12⟩ radix rowTop047 rowLow052 rowTop047_ok rowLow052_ok (by decide +kernel)

theorem box110111001 : Box 192 32 348 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,348,12⟩ radix rowTop047 rowLow054 rowTop047_ok rowLow054_ok (by decide +kernel)

theorem box110111010 : Box 224 32 336 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,336,12⟩ radix rowTop055 rowLow052 rowTop055_ok rowLow052_ok (by decide +kernel)

theorem box110111011 : Box 224 32 348 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,348,12⟩ radix rowTop055 rowLow054 rowTop055_ok rowLow054_ok (by decide +kernel)

theorem box110111100 : Box 192 32 360 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,360,12⟩ radix rowTop047 rowLow056 rowTop047_ok rowLow056_ok (by decide +kernel)

theorem box110111101 : Box 192 32 372 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,372,12⟩ radix rowTop047 rowLow060 rowTop047_ok rowLow060_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
