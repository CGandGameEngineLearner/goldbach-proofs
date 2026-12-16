module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles042
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow026
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow024
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow025

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10010111 : Box 64 64 468 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,468,12⟩ radix rowTop009 rowLow079 rowTop009_ok rowLow079_ok (by decide +kernel)

theorem box10011000000 : Box 128 16 432 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,432,6⟩ radix rowTop014 rowLow072 rowTop014_ok rowLow072_ok (by decide +kernel)

theorem box10011000001 : Box 144 16 432 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,432,6⟩ radix rowTop017 rowLow072 rowTop017_ok rowLow072_ok (by decide +kernel)

theorem box1001100001 : Box 128 32 438 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,438,6⟩ radix rowTop015 rowLow074 rowTop015_ok rowLow074_ok (by decide +kernel)

theorem box1001100010 : Box 160 32 432 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,432,6⟩ radix rowTop019 rowLow072 rowTop019_ok rowLow072_ok (by decide +kernel)

theorem box1001100011 : Box 160 32 438 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,438,6⟩ radix rowTop019 rowLow074 rowTop019_ok rowLow074_ok (by decide +kernel)

theorem box100110010 : Box 128 32 444 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,444,12⟩ radix rowTop015 rowLow076 rowTop015_ok rowLow076_ok (by decide +kernel)

theorem box1001100110 : Box 160 32 444 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,444,6⟩ radix rowTop019 rowLow075 rowTop019_ok rowLow075_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
