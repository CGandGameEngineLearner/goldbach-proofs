module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles018
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow011
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow010
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box010010011 : Box 32 32 228 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,228,12⟩ radix rowTop005 rowLow034 rowTop005_ok rowLow034_ok (by decide +kernel)

theorem box0100101000 : Box 64 32 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,216,6⟩ radix rowTop008 rowLow031 rowTop008_ok rowLow031_ok (by decide +kernel)

theorem box0100101001 : Box 64 32 222 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,222,6⟩ radix rowTop008 rowLow032 rowTop008_ok rowLow032_ok (by decide +kernel)

theorem box0100101010 : Box 96 32 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,216,6⟩ radix rowTop012 rowLow031 rowTop012_ok rowLow031_ok (by decide +kernel)

theorem box0100101011 : Box 96 32 222 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,222,6⟩ radix rowTop012 rowLow032 rowTop012_ok rowLow032_ok (by decide +kernel)

theorem box0100101100 : Box 64 32 228 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,228,6⟩ radix rowTop008 rowLow033 rowTop008_ok rowLow033_ok (by decide +kernel)

theorem box0100101101 : Box 64 32 234 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,234,6⟩ radix rowTop008 rowLow035 rowTop008_ok rowLow035_ok (by decide +kernel)

theorem box0100101110 : Box 96 32 228 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,228,6⟩ radix rowTop012 rowLow033 rowTop012_ok rowLow033_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
