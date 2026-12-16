module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles008
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00100011 : Box 64 64 108 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,108,12⟩ radix rowTop009 rowLow016 rowTop009_ok rowLow016_ok (by decide +kernel)

theorem box00100100 : Box 0 64 120 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,120,12⟩ radix rowTop002 rowLow017 rowTop002_ok rowLow017_ok (by decide +kernel)

theorem box00100101 : Box 0 64 132 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,132,12⟩ radix rowTop002 rowLow018 rowTop002_ok rowLow018_ok (by decide +kernel)

theorem box00100110 : Box 64 64 120 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,120,12⟩ radix rowTop009 rowLow017 rowTop009_ok rowLow017_ok (by decide +kernel)

theorem box00100111 : Box 64 64 132 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,132,12⟩ radix rowTop009 rowLow018 rowTop009_ok rowLow018_ok (by decide +kernel)

theorem box001010000 : Box 128 32 96 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,96,12⟩ radix rowTop015 rowLow015 rowTop015_ok rowLow015_ok (by decide +kernel)

theorem box001010001 : Box 160 32 96 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,96,12⟩ radix rowTop019 rowLow015 rowTop019_ok rowLow015_ok (by decide +kernel)

theorem box001010010 : Box 128 32 108 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,108,12⟩ radix rowTop015 rowLow016 rowTop015_ok rowLow016_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
