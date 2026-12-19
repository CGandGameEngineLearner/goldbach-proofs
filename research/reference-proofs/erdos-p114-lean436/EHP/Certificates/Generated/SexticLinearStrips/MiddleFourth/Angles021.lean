module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles017
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow023
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow022
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow021

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0100000110101 : Box 32 8 405 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,8,405,3⟩ radix rowTop008 rowLow069 rowTop008_ok rowLow069_ok (by decide +kernel)

theorem box0100000110110 : Box 40 8 402 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨40,8,402,3⟩ radix rowTop011 rowLow067 rowTop011_ok rowLow067_ok (by decide +kernel)

theorem box0100000110111 : Box 40 8 405 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨40,8,405,3⟩ radix rowTop011 rowLow069 rowTop011_ok rowLow069_ok (by decide +kernel)

theorem box010000011100 : Box 48 8 396 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨48,8,396,6⟩ radix rowTop012 rowLow065 rowTop012_ok rowLow065_ok (by decide +kernel)

theorem box010000011101 : Box 56 8 396 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨56,8,396,6⟩ radix rowTop014 rowLow065 rowTop014_ok rowLow065_ok (by decide +kernel)

theorem box0100000111100 : Box 48 8 402 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨48,8,402,3⟩ radix rowTop012 rowLow067 rowTop012_ok rowLow067_ok (by decide +kernel)

theorem box0100000111101 : Box 48 8 405 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨48,8,405,3⟩ radix rowTop012 rowLow069 rowTop012_ok rowLow069_ok (by decide +kernel)

theorem box010000011111 : Box 56 8 402 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨56,8,402,6⟩ radix rowTop014 rowLow068 rowTop014_ok rowLow068_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
