module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles046
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow026
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow027
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow028
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10101010 : Box 192 64 480 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,480,12⟩ radix rowTop023 rowLow080 rowTop023_ok rowLow080_ok (by decide +kernel)

theorem box10101011 : Box 192 64 492 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,492,12⟩ radix rowTop023 rowLow081 rowTop023_ok rowLow081_ok (by decide +kernel)

theorem box10101100 : Box 128 64 504 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,504,12⟩ radix rowTop016 rowLow082 rowTop016_ok rowLow082_ok (by decide +kernel)

theorem box10101101 : Box 128 64 516 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,516,12⟩ radix rowTop016 rowLow083 rowTop016_ok rowLow083_ok (by decide +kernel)

theorem box10101110 : Box 192 64 504 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,504,12⟩ radix rowTop023 rowLow082 rowTop023_ok rowLow082_ok (by decide +kernel)

theorem box10101111 : Box 192 64 516 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,516,12⟩ radix rowTop023 rowLow083 rowTop023_ok rowLow083_ok (by decide +kernel)

theorem box101100000 : Box 0 32 528 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,528,12⟩ radix rowTop001 rowLow084 rowTop001_ok rowLow084_ok (by decide +kernel)

theorem box101100001 : Box 32 32 528 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,528,12⟩ radix rowTop005 rowLow084 rowTop005_ok rowLow084_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
