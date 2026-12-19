module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles000
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow003

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0001000011 : Box 32 32 54 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,54,6⟩ radix rowTop005 rowLow007 rowTop005_ok rowLow007_ok (by decide +kernel)

theorem box0001000100 : Box 64 32 48 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,48,6⟩ radix rowTop008 rowLow006 rowTop008_ok rowLow006_ok (by decide +kernel)

theorem box0001000101 : Box 64 32 54 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,54,6⟩ radix rowTop008 rowLow007 rowTop008_ok rowLow007_ok (by decide +kernel)

theorem box0001000110 : Box 96 32 48 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,48,6⟩ radix rowTop012 rowLow006 rowTop012_ok rowLow006_ok (by decide +kernel)

theorem box0001000111 : Box 96 32 54 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,54,6⟩ radix rowTop012 rowLow007 rowTop012_ok rowLow007_ok (by decide +kernel)

theorem box0001001000 : Box 0 32 60 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,60,6⟩ radix rowTop001 rowLow008 rowTop001_ok rowLow008_ok (by decide +kernel)

theorem box0001001001 : Box 0 32 66 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,66,6⟩ radix rowTop001 rowLow009 rowTop001_ok rowLow009_ok (by decide +kernel)

theorem box0001001010 : Box 32 32 60 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,60,6⟩ radix rowTop005 rowLow008 rowTop005_ok rowLow008_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
