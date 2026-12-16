module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles050
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow016
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow017
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow020

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10011011 : Box 160 32 312 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,312,24⟩ radix rowTop040 rowLow050 rowTop040_ok rowLow050_ok (by decide +kernel)

theorem box100111000 : Box 128 16 336 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,336,24⟩ radix rowTop031 rowLow053 rowTop031_ok rowLow053_ok (by decide +kernel)

theorem box100111001 : Box 144 16 336 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,336,24⟩ radix rowTop036 rowLow053 rowTop036_ok rowLow053_ok (by decide +kernel)

theorem box100111010 : Box 128 32 360 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,360,12⟩ radix rowTop032 rowLow056 rowTop032_ok rowLow056_ok (by decide +kernel)

theorem box1001110110 : Box 128 16 372 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,372,12⟩ radix rowTop031 rowLow060 rowTop031_ok rowLow060_ok (by decide +kernel)

theorem box1001110111 : Box 144 16 372 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,372,12⟩ radix rowTop036 rowLow060 rowTop036_ok rowLow060_ok (by decide +kernel)

theorem box100111100 : Box 160 32 336 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,336,12⟩ radix rowTop040 rowLow052 rowTop040_ok rowLow052_ok (by decide +kernel)

theorem box100111101 : Box 160 32 348 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,348,12⟩ radix rowTop040 rowLow054 rowTop040_ok rowLow054_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
