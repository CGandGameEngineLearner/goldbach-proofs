module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles064
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow035
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1110100000 : Box 0 32 696 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,696,6⟩ radix rowTop001 rowLow106 rowTop001_ok rowLow106_ok (by decide +kernel)

theorem box1110100001 : Box 0 32 702 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,702,6⟩ radix rowTop001 rowLow107 rowTop001_ok rowLow107_ok (by decide +kernel)

theorem box1110100010 : Box 32 32 696 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,696,6⟩ radix rowTop005 rowLow106 rowTop005_ok rowLow106_ok (by decide +kernel)

theorem box1110100011 : Box 32 32 702 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,702,6⟩ radix rowTop005 rowLow107 rowTop005_ok rowLow107_ok (by decide +kernel)

theorem box1110100100 : Box 64 32 696 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,696,6⟩ radix rowTop008 rowLow106 rowTop008_ok rowLow106_ok (by decide +kernel)

theorem box1110100101 : Box 64 32 702 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,702,6⟩ radix rowTop008 rowLow107 rowTop008_ok rowLow107_ok (by decide +kernel)

theorem box1110100110 : Box 96 32 696 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,696,6⟩ radix rowTop012 rowLow106 rowTop012_ok rowLow106_ok (by decide +kernel)

theorem box1110100111 : Box 96 32 702 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,702,6⟩ radix rowTop012 rowLow107 rowTop012_ok rowLow107_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
