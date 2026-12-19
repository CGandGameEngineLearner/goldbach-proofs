module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles001
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow003
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0001001011 : Box 32 32 66 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,66,6⟩ radix rowTop005 rowLow009 rowTop005_ok rowLow009_ok (by decide +kernel)

theorem box0001001100 : Box 64 32 60 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,60,6⟩ radix rowTop008 rowLow008 rowTop008_ok rowLow008_ok (by decide +kernel)

theorem box0001001101 : Box 64 32 66 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,66,6⟩ radix rowTop008 rowLow009 rowTop008_ok rowLow009_ok (by decide +kernel)

theorem box0001001110 : Box 96 32 60 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,60,6⟩ radix rowTop012 rowLow008 rowTop012_ok rowLow008_ok (by decide +kernel)

theorem box0001001111 : Box 96 32 66 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,66,6⟩ radix rowTop012 rowLow009 rowTop012_ok rowLow009_ok (by decide +kernel)

theorem box0001010000 : Box 128 32 48 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,48,6⟩ radix rowTop015 rowLow006 rowTop015_ok rowLow006_ok (by decide +kernel)

theorem box0001010001 : Box 128 32 54 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,54,6⟩ radix rowTop015 rowLow007 rowTop015_ok rowLow007_ok (by decide +kernel)

theorem box0001010010 : Box 160 32 48 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,48,6⟩ radix rowTop019 rowLow006 rowTop019_ok rowLow006_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
