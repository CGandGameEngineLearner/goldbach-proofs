module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles001
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow007
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop006

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box001000100 : Box 0 32 216 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,216,12⟩ radix rowTop002 rowLow023 rowTop002_ok rowLow023_ok (by decide +kernel)

theorem box001000101 : Box 0 32 228 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,228,12⟩ radix rowTop002 rowLow030 rowTop002_ok rowLow030_ok (by decide +kernel)

theorem box0010001100 : Box 32 16 216 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,16,216,12⟩ radix rowTop009 rowLow023 rowTop009_ok rowLow023_ok (by decide +kernel)

theorem box0010001101 : Box 48 16 216 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨48,16,216,12⟩ radix rowTop013 rowLow023 rowTop013_ok rowLow023_ok (by decide +kernel)

theorem box001000111 : Box 32 32 228 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,228,12⟩ radix rowTop010 rowLow030 rowTop010_ok rowLow030_ok (by decide +kernel)

theorem box00100100000 : Box 64 16 192 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,16,192,6⟩ radix rowTop016 rowLow015 rowTop016_ok rowLow015_ok (by decide +kernel)

theorem box00100100001 : Box 64 16 198 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,16,198,6⟩ radix rowTop016 rowLow017 rowTop016_ok rowLow017_ok (by decide +kernel)

theorem box00100100010 : Box 80 8 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,8,192,12⟩ radix rowTop020 rowLow016 rowTop020_ok rowLow016_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
