module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles004
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow007
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop009

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0010011000 : Box 64 16 216 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,16,216,12⟩ radix rowTop016 rowLow023 rowTop016_ok rowLow023_ok (by decide +kernel)

theorem box0010011001 : Box 80 16 216 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,16,216,12⟩ radix rowTop021 rowLow023 rowTop021_ok rowLow023_ok (by decide +kernel)

theorem box0010011010 : Box 64 16 228 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,16,228,12⟩ radix rowTop016 rowLow030 rowTop016_ok rowLow030_ok (by decide +kernel)

theorem box0010011011 : Box 80 16 228 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,16,228,12⟩ radix rowTop021 rowLow030 rowTop021_ok rowLow030_ok (by decide +kernel)

theorem box00100111000 : Box 96 16 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,216,6⟩ radix rowTop024 rowLow022 rowTop024_ok rowLow022_ok (by decide +kernel)

theorem box00100111001 : Box 96 16 222 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,222,6⟩ radix rowTop024 rowLow026 rowTop024_ok rowLow026_ok (by decide +kernel)

theorem box001001110100 : Box 112 8 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,8,216,6⟩ radix rowTop027 rowLow022 rowTop027_ok rowLow022_ok (by decide +kernel)

theorem box001001110101 : Box 120 8 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨120,8,216,6⟩ radix rowTop029 rowLow022 rowTop029_ok rowLow022_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
