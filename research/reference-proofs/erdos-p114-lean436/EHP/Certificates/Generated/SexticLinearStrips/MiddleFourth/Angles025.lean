module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles021
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow020
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow021
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow022
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow023

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box01000100010 : Box 80 16 384 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,16,384,6⟩ radix rowTop021 rowLow062 rowTop021_ok rowLow062_ok (by decide +kernel)

theorem box01000100011 : Box 80 16 390 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,16,390,6⟩ radix rowTop021 rowLow064 rowTop021_ok rowLow064_ok (by decide +kernel)

theorem box010001001000 : Box 64 8 396 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,8,396,6⟩ radix rowTop015 rowLow065 rowTop015_ok rowLow065_ok (by decide +kernel)

theorem box010001001001 : Box 72 8 396 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨72,8,396,6⟩ radix rowTop019 rowLow065 rowTop019_ok rowLow065_ok (by decide +kernel)

theorem box0100010010100 : Box 64 8 402 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,8,402,3⟩ radix rowTop015 rowLow067 rowTop015_ok rowLow067_ok (by decide +kernel)

theorem box0100010010101 : Box 64 8 405 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,8,405,3⟩ radix rowTop015 rowLow069 rowTop015_ok rowLow069_ok (by decide +kernel)

theorem box010001001011 : Box 72 8 402 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨72,8,402,6⟩ radix rowTop019 rowLow068 rowTop019_ok rowLow068_ok (by decide +kernel)

theorem box010001001100 : Box 80 8 396 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,8,396,6⟩ radix rowTop020 rowLow065 rowTop020_ok rowLow065_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
