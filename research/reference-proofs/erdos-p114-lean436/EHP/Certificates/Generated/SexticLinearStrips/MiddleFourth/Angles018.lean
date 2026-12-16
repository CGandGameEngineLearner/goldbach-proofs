module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles014
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow021
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow020
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop002

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box010000000010 : Box 0 8 390 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,8,390,6⟩ radix rowTop000 rowLow064 rowTop000_ok rowLow064_ok (by decide +kernel)

theorem box010000000011 : Box 8 8 390 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨8,8,390,6⟩ radix rowTop004 rowLow064 rowTop004_ok rowLow064_ok (by decide +kernel)

theorem box010000000100 : Box 16 8 384 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨16,8,384,6⟩ radix rowTop005 rowLow062 rowTop005_ok rowLow062_ok (by decide +kernel)

theorem box010000000101 : Box 24 8 384 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨24,8,384,6⟩ radix rowTop007 rowLow062 rowTop007_ok rowLow062_ok (by decide +kernel)

theorem box010000000110 : Box 16 8 390 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨16,8,390,6⟩ radix rowTop005 rowLow064 rowTop005_ok rowLow064_ok (by decide +kernel)

theorem box010000000111 : Box 24 8 390 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨24,8,390,6⟩ radix rowTop007 rowLow064 rowTop007_ok rowLow064_ok (by decide +kernel)

theorem box010000001000 : Box 0 8 396 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,8,396,6⟩ radix rowTop000 rowLow065 rowTop000_ok rowLow065_ok (by decide +kernel)

theorem box010000001001 : Box 8 8 396 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨8,8,396,6⟩ radix rowTop004 rowLow065 rowTop004_ok rowLow065_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
