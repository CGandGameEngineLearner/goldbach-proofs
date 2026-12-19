module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles069
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow037
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow038
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop003

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box111100101 : Box 32 32 732 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,732,12⟩ radix rowTop005 rowLow113 rowTop005_ok rowLow113_ok (by decide +kernel)

theorem box111100110 : Box 64 32 732 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,732,12⟩ radix rowTop008 rowLow113 rowTop008_ok rowLow113_ok (by decide +kernel)

theorem box111100111 : Box 96 32 732 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,732,12⟩ radix rowTop012 rowLow113 rowTop012_ok rowLow113_ok (by decide +kernel)

theorem box11110100 : Box 0 64 744 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,744,12⟩ radix rowTop002 rowLow114 rowTop002_ok rowLow114_ok (by decide +kernel)

theorem box11110101 : Box 0 64 756 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,756,12⟩ radix rowTop002 rowLow115 rowTop002_ok rowLow115_ok (by decide +kernel)

theorem box111101100 : Box 64 32 744 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,744,12⟩ radix rowTop008 rowLow114 rowTop008_ok rowLow114_ok (by decide +kernel)

theorem box111101101 : Box 96 32 744 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,744,12⟩ radix rowTop012 rowLow114 rowTop012_ok rowLow114_ok (by decide +kernel)

theorem box11110111 : Box 64 64 756 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,756,12⟩ radix rowTop009 rowLow115 rowTop009_ok rowLow115_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
