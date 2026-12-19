module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles051
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow020
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow021
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow022

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box100111110 : Box 160 32 360 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,360,12⟩ radix rowTop040 rowLow056 rowTop040_ok rowLow056_ok (by decide +kernel)

theorem box100111111 : Box 160 32 372 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,372,12⟩ radix rowTop040 rowLow060 rowTop040_ok rowLow060_ok (by decide +kernel)

theorem box1010000000 : Box 128 16 384 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,384,12⟩ radix rowTop031 rowLow063 rowTop031_ok rowLow063_ok (by decide +kernel)

theorem box1010000001 : Box 144 16 384 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,384,12⟩ radix rowTop036 rowLow063 rowTop036_ok rowLow063_ok (by decide +kernel)

theorem box10100000100 : Box 128 16 396 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,396,6⟩ radix rowTop031 rowLow065 rowTop031_ok rowLow065_ok (by decide +kernel)

theorem box10100000101 : Box 128 16 402 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,402,6⟩ radix rowTop031 rowLow068 rowTop031_ok rowLow068_ok (by decide +kernel)

theorem box1010000011 : Box 144 16 396 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,396,12⟩ radix rowTop036 rowLow066 rowTop036_ok rowLow066_ok (by decide +kernel)

theorem box101000010 : Box 160 32 384 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,384,12⟩ radix rowTop040 rowLow063 rowTop040_ok rowLow063_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
