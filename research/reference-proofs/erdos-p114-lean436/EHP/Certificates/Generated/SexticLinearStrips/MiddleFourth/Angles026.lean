module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles022
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow021
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow022
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow020
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop009

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box010001001101 : Box 88 8 396 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨88,8,396,6⟩ radix rowTop022 rowLow065 rowTop022_ok rowLow065_ok (by decide +kernel)

theorem box010001001110 : Box 80 8 402 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,8,402,6⟩ radix rowTop020 rowLow068 rowTop020_ok rowLow068_ok (by decide +kernel)

theorem box010001001111 : Box 88 8 402 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨88,8,402,6⟩ radix rowTop022 rowLow068 rowTop022_ok rowLow068_ok (by decide +kernel)

theorem box01000101000 : Box 96 16 384 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,384,6⟩ radix rowTop024 rowLow062 rowTop024_ok rowLow062_ok (by decide +kernel)

theorem box01000101001 : Box 96 16 390 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,390,6⟩ radix rowTop024 rowLow064 rowTop024_ok rowLow064_ok (by decide +kernel)

theorem box0100010101 : Box 112 16 384 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,384,12⟩ radix rowTop028 rowLow063 rowTop028_ok rowLow063_ok (by decide +kernel)

theorem box01000101100 : Box 96 16 396 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,396,6⟩ radix rowTop024 rowLow065 rowTop024_ok rowLow065_ok (by decide +kernel)

theorem box010001011010 : Box 96 8 402 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,8,402,6⟩ radix rowTop023 rowLow068 rowTop023_ok rowLow068_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
