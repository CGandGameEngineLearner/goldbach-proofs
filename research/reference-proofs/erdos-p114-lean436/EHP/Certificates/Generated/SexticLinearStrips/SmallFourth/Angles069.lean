module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles065
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow036
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1110101000 : Box 0 32 708 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,708,6⟩ radix rowTop001 rowLow108 rowTop001_ok rowLow108_ok (by decide +kernel)

theorem box1110101001 : Box 32 32 708 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,708,6⟩ radix rowTop005 rowLow108 rowTop005_ok rowLow108_ok (by decide +kernel)

theorem box1110101010 : Box 0 32 714 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,714,6⟩ radix rowTop001 rowLow109 rowTop001_ok rowLow109_ok (by decide +kernel)

theorem box1110101011 : Box 32 32 714 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,714,6⟩ radix rowTop005 rowLow109 rowTop005_ok rowLow109_ok (by decide +kernel)

theorem box1110101100 : Box 64 32 708 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,708,6⟩ radix rowTop008 rowLow108 rowTop008_ok rowLow108_ok (by decide +kernel)

theorem box1110101101 : Box 64 32 714 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,714,6⟩ radix rowTop008 rowLow109 rowTop008_ok rowLow109_ok (by decide +kernel)

theorem box1110101110 : Box 96 32 708 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,708,6⟩ radix rowTop012 rowLow108 rowTop012_ok rowLow108_ok (by decide +kernel)

theorem box1110101111 : Box 96 32 714 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,714,6⟩ radix rowTop012 rowLow109 rowTop012_ok rowLow109_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
