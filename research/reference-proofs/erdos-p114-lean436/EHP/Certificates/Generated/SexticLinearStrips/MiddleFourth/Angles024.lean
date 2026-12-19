module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles020
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow025
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow026
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow027
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow020
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow021
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop006

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box010000110111 : Box 56 8 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨56,8,414,6⟩ radix rowTop014 rowLow075 rowTop014_ok rowLow075_ok (by decide +kernel)

theorem box01000011100 : Box 32 16 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,16,420,6⟩ radix rowTop009 rowLow078 rowTop009_ok rowLow078_ok (by decide +kernel)

theorem box01000011101 : Box 32 16 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,16,426,6⟩ radix rowTop009 rowLow081 rowTop009_ok rowLow081_ok (by decide +kernel)

theorem box01000011110 : Box 48 16 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨48,16,420,6⟩ radix rowTop013 rowLow078 rowTop013_ok rowLow078_ok (by decide +kernel)

theorem box01000011111 : Box 48 16 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨48,16,426,6⟩ radix rowTop013 rowLow081 rowTop013_ok rowLow081_ok (by decide +kernel)

theorem box01000100000 : Box 64 16 384 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,16,384,6⟩ radix rowTop016 rowLow062 rowTop016_ok rowLow062_ok (by decide +kernel)

theorem box010001000010 : Box 64 8 390 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,8,390,6⟩ radix rowTop015 rowLow064 rowTop015_ok rowLow064_ok (by decide +kernel)

theorem box010001000011 : Box 72 8 390 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨72,8,390,6⟩ radix rowTop019 rowLow064 rowTop019_ok rowLow064_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
