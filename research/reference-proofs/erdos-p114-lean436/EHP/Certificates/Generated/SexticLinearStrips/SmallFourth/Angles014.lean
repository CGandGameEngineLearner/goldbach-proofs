module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles010
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00101111 : Box 192 64 132 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,132,12⟩ radix rowTop023 rowLow018 rowTop023_ok rowLow018_ok (by decide +kernel)

theorem box00110000 : Box 0 64 144 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,144,12⟩ radix rowTop002 rowLow019 rowTop002_ok rowLow019_ok (by decide +kernel)

theorem box00110001 : Box 0 64 156 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,156,12⟩ radix rowTop002 rowLow020 rowTop002_ok rowLow020_ok (by decide +kernel)

theorem box00110010 : Box 64 64 144 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,144,12⟩ radix rowTop009 rowLow019 rowTop009_ok rowLow019_ok (by decide +kernel)

theorem box00110011 : Box 64 64 156 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,156,12⟩ radix rowTop009 rowLow020 rowTop009_ok rowLow020_ok (by decide +kernel)

theorem box001101000 : Box 0 32 168 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,168,12⟩ radix rowTop001 rowLow021 rowTop001_ok rowLow021_ok (by decide +kernel)

theorem box001101001 : Box 32 32 168 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,168,12⟩ radix rowTop005 rowLow021 rowTop005_ok rowLow021_ok (by decide +kernel)

theorem box00110101 : Box 64 64 168 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,168,12⟩ radix rowTop009 rowLow021 rowTop009_ok rowLow021_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
