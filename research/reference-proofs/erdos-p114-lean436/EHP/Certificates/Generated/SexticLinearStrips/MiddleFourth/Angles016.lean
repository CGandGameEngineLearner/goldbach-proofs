module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles012
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow020
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow017
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow019

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00111011111 : Box 48 16 378 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨48,16,378,6⟩ radix rowTop013 rowLow061 rowTop013_ok rowLow061_ok (by decide +kernel)

theorem box001111000 : Box 64 32 336 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,336,12⟩ radix rowTop017 rowLow052 rowTop017_ok rowLow052_ok (by decide +kernel)

theorem box001111001 : Box 64 32 348 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,348,12⟩ radix rowTop017 rowLow054 rowTop017_ok rowLow054_ok (by decide +kernel)

theorem box0011110100 : Box 64 16 360 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,16,360,12⟩ radix rowTop016 rowLow056 rowTop016_ok rowLow056_ok (by decide +kernel)

theorem box0011110101 : Box 80 16 360 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,16,360,12⟩ radix rowTop021 rowLow056 rowTop021_ok rowLow056_ok (by decide +kernel)

theorem box00111101100 : Box 64 16 372 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,16,372,6⟩ radix rowTop016 rowLow059 rowTop016_ok rowLow059_ok (by decide +kernel)

theorem box00111101101 : Box 64 16 378 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,16,378,6⟩ radix rowTop016 rowLow061 rowTop016_ok rowLow061_ok (by decide +kernel)

theorem box0011110111 : Box 80 16 372 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,16,372,12⟩ radix rowTop021 rowLow060 rowTop021_ok rowLow060_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
