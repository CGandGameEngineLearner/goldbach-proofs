module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles004
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow003
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow004

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0001100011 : Box 32 32 78 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,78,6⟩ radix rowTop005 rowLow011 rowTop005_ok rowLow011_ok (by decide +kernel)

theorem box0001100100 : Box 64 32 72 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,72,6⟩ radix rowTop008 rowLow010 rowTop008_ok rowLow010_ok (by decide +kernel)

theorem box0001100101 : Box 64 32 78 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,78,6⟩ radix rowTop008 rowLow011 rowTop008_ok rowLow011_ok (by decide +kernel)

theorem box0001100110 : Box 96 32 72 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,72,6⟩ radix rowTop012 rowLow010 rowTop012_ok rowLow010_ok (by decide +kernel)

theorem box0001100111 : Box 96 32 78 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,78,6⟩ radix rowTop012 rowLow011 rowTop012_ok rowLow011_ok (by decide +kernel)

theorem box000110100 : Box 0 32 84 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,84,12⟩ radix rowTop001 rowLow013 rowTop001_ok rowLow013_ok (by decide +kernel)

theorem box000110101 : Box 32 32 84 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,84,12⟩ radix rowTop005 rowLow013 rowTop005_ok rowLow013_ok (by decide +kernel)

theorem box0001101100 : Box 64 32 84 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,84,6⟩ radix rowTop008 rowLow012 rowTop008_ok rowLow012_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
