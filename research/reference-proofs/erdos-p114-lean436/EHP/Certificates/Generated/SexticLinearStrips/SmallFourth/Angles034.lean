module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles030
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow019
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow018
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow020
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop003

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0111001011 : Box 32 32 354 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,354,6⟩ radix rowTop005 rowLow057 rowTop005_ok rowLow057_ok (by decide +kernel)

theorem box011100110 : Box 64 32 348 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,348,12⟩ radix rowTop008 rowLow056 rowTop008_ok rowLow056_ok (by decide +kernel)

theorem box011100111 : Box 96 32 348 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,348,12⟩ radix rowTop012 rowLow056 rowTop012_ok rowLow056_ok (by decide +kernel)

theorem box011101000 : Box 0 64 360 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,360,6⟩ radix rowTop002 rowLow058 rowTop002_ok rowLow058_ok (by decide +kernel)

theorem box011101001 : Box 0 64 366 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,366,6⟩ radix rowTop002 rowLow060 rowTop002_ok rowLow060_ok (by decide +kernel)

theorem box011101010 : Box 64 64 360 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,360,6⟩ radix rowTop009 rowLow058 rowTop009_ok rowLow058_ok (by decide +kernel)

theorem box011101011 : Box 64 64 366 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,366,6⟩ radix rowTop009 rowLow060 rowTop009_ok rowLow060_ok (by decide +kernel)

theorem box011101100 : Box 0 32 372 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,372,12⟩ radix rowTop001 rowLow062 rowTop001_ok rowLow062_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
