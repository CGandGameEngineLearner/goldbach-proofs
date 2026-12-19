module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles016
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow021
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow020
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow022

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box010000010010 : Box 32 8 390 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,8,390,6⟩ radix rowTop008 rowLow064 rowTop008_ok rowLow064_ok (by decide +kernel)

theorem box010000010011 : Box 40 8 390 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨40,8,390,6⟩ radix rowTop011 rowLow064 rowTop011_ok rowLow064_ok (by decide +kernel)

theorem box01000001010 : Box 48 16 384 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨48,16,384,6⟩ radix rowTop013 rowLow062 rowTop013_ok rowLow062_ok (by decide +kernel)

theorem box010000010110 : Box 48 8 390 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨48,8,390,6⟩ radix rowTop012 rowLow064 rowTop012_ok rowLow064_ok (by decide +kernel)

theorem box010000010111 : Box 56 8 390 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨56,8,390,6⟩ radix rowTop014 rowLow064 rowTop014_ok rowLow064_ok (by decide +kernel)

theorem box010000011000 : Box 32 8 396 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,8,396,6⟩ radix rowTop008 rowLow065 rowTop008_ok rowLow065_ok (by decide +kernel)

theorem box010000011001 : Box 40 8 396 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨40,8,396,6⟩ radix rowTop011 rowLow065 rowTop011_ok rowLow065_ok (by decide +kernel)

theorem box0100000110100 : Box 32 8 402 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,8,402,3⟩ radix rowTop008 rowLow067 rowTop008_ok rowLow067_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
