module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles011
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow019
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow020
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop004

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box001110101101 : Box 24 8 372 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨24,8,372,6⟩ radix rowTop007 rowLow059 rowTop007_ok rowLow059_ok (by decide +kernel)

theorem box001110101110 : Box 16 8 378 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨16,8,378,6⟩ radix rowTop005 rowLow061 rowTop005_ok rowLow061_ok (by decide +kernel)

theorem box001110101111 : Box 24 8 378 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨24,8,378,6⟩ radix rowTop007 rowLow061 rowTop007_ok rowLow061_ok (by decide +kernel)

theorem box0011101100 : Box 32 16 360 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,16,360,12⟩ radix rowTop009 rowLow056 rowTop009_ok rowLow056_ok (by decide +kernel)

theorem box0011101101 : Box 48 16 360 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨48,16,360,12⟩ radix rowTop013 rowLow056 rowTop013_ok rowLow056_ok (by decide +kernel)

theorem box00111011100 : Box 32 16 372 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,16,372,6⟩ radix rowTop009 rowLow059 rowTop009_ok rowLow059_ok (by decide +kernel)

theorem box00111011101 : Box 32 16 378 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,16,378,6⟩ radix rowTop009 rowLow061 rowTop009_ok rowLow061_ok (by decide +kernel)

theorem box00111011110 : Box 48 16 372 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨48,16,372,6⟩ radix rowTop013 rowLow059 rowTop013_ok rowLow059_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
