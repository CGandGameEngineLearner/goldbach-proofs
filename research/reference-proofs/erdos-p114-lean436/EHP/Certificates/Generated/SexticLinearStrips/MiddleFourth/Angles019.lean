module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles015
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow022
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow021
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow020
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box010000001010 : Box 0 8 402 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,8,402,6⟩ radix rowTop000 rowLow068 rowTop000_ok rowLow068_ok (by decide +kernel)

theorem box010000001011 : Box 8 8 402 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨8,8,402,6⟩ radix rowTop004 rowLow068 rowTop004_ok rowLow068_ok (by decide +kernel)

theorem box010000001100 : Box 16 8 396 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨16,8,396,6⟩ radix rowTop005 rowLow065 rowTop005_ok rowLow065_ok (by decide +kernel)

theorem box010000001101 : Box 24 8 396 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨24,8,396,6⟩ radix rowTop007 rowLow065 rowTop007_ok rowLow065_ok (by decide +kernel)

theorem box010000001110 : Box 16 8 402 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨16,8,402,6⟩ radix rowTop005 rowLow068 rowTop005_ok rowLow068_ok (by decide +kernel)

theorem box010000001111 : Box 24 8 402 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨24,8,402,6⟩ radix rowTop007 rowLow068 rowTop007_ok rowLow068_ok (by decide +kernel)

theorem box010000010000 : Box 32 8 384 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,8,384,6⟩ radix rowTop008 rowLow062 rowTop008_ok rowLow062_ok (by decide +kernel)

theorem box010000010001 : Box 40 8 384 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨40,8,384,6⟩ radix rowTop011 rowLow062 rowTop011_ok rowLow062_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
