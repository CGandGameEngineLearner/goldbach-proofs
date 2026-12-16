module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles045
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow026
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow027
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10100010 : Box 64 64 480 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,480,12⟩ radix rowTop009 rowLow080 rowTop009_ok rowLow080_ok (by decide +kernel)

theorem box10100011 : Box 64 64 492 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,492,12⟩ radix rowTop009 rowLow081 rowTop009_ok rowLow081_ok (by decide +kernel)

theorem box10100100 : Box 0 64 504 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,504,12⟩ radix rowTop002 rowLow082 rowTop002_ok rowLow082_ok (by decide +kernel)

theorem box10100101 : Box 0 64 516 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,516,12⟩ radix rowTop002 rowLow083 rowTop002_ok rowLow083_ok (by decide +kernel)

theorem box10100110 : Box 64 64 504 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,504,12⟩ radix rowTop009 rowLow082 rowTop009_ok rowLow082_ok (by decide +kernel)

theorem box10100111 : Box 64 64 516 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,516,12⟩ radix rowTop009 rowLow083 rowTop009_ok rowLow083_ok (by decide +kernel)

theorem box10101000 : Box 128 64 480 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,480,12⟩ radix rowTop016 rowLow080 rowTop016_ok rowLow080_ok (by decide +kernel)

theorem box10101001 : Box 128 64 492 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,492,12⟩ radix rowTop016 rowLow081 rowTop016_ok rowLow081_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
