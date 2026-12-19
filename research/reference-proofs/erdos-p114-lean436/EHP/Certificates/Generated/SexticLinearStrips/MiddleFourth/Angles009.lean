module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles005
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop009
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow009
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow011
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00100111011 : Box 112 16 222 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,222,6⟩ radix rowTop028 rowLow026 rowTop028_ok rowLow026_ok (by decide +kernel)

theorem box0010011110 : Box 96 16 228 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,228,12⟩ radix rowTop024 rowLow030 rowTop024_ok rowLow030_ok (by decide +kernel)

theorem box00100111110 : Box 112 16 228 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,228,6⟩ radix rowTop028 rowLow029 rowTop028_ok rowLow029_ok (by decide +kernel)

theorem box00100111111 : Box 112 16 234 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,234,6⟩ radix rowTop028 rowLow033 rowTop028_ok rowLow033_ok (by decide +kernel)

theorem box001010000 : Box 0 32 240 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,240,12⟩ radix rowTop002 rowLow036 rowTop002_ok rowLow036_ok (by decide +kernel)

theorem box001010001 : Box 0 32 252 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,252,12⟩ radix rowTop002 rowLow039 rowTop002_ok rowLow039_ok (by decide +kernel)

theorem box001010010 : Box 32 32 240 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,240,12⟩ radix rowTop010 rowLow036 rowTop010_ok rowLow036_ok (by decide +kernel)

theorem box001010011 : Box 32 32 252 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,252,12⟩ radix rowTop010 rowLow039 rowTop010_ok rowLow039_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
