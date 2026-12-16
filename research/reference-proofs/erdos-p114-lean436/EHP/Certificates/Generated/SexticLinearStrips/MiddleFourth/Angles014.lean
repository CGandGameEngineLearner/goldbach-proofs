module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles010
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow019
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow020

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box001110100011 : Box 8 8 366 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨8,8,366,6⟩ radix rowTop004 rowLow058 rowTop004_ok rowLow058_ok (by decide +kernel)

theorem box00111010010 : Box 16 16 360 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨16,16,360,6⟩ radix rowTop006 rowLow055 rowTop006_ok rowLow055_ok (by decide +kernel)

theorem box00111010011 : Box 16 16 366 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨16,16,366,6⟩ radix rowTop006 rowLow058 rowTop006_ok rowLow058_ok (by decide +kernel)

theorem box001110101000 : Box 0 8 372 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,8,372,6⟩ radix rowTop000 rowLow059 rowTop000_ok rowLow059_ok (by decide +kernel)

theorem box001110101001 : Box 8 8 372 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨8,8,372,6⟩ radix rowTop004 rowLow059 rowTop004_ok rowLow059_ok (by decide +kernel)

theorem box001110101010 : Box 0 8 378 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,8,378,6⟩ radix rowTop000 rowLow061 rowTop000_ok rowLow061_ok (by decide +kernel)

theorem box001110101011 : Box 8 8 378 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨8,8,378,6⟩ radix rowTop004 rowLow061 rowTop004_ok rowLow061_ok (by decide +kernel)

theorem box001110101100 : Box 16 8 372 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨16,8,372,6⟩ radix rowTop005 rowLow059 rowTop005_ok rowLow059_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
