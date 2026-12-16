module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles030
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow027
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow028
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0100110000 : Box 64 16 432 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,16,432,12⟩ radix rowTop016 rowLow083 rowTop016_ok rowLow083_ok (by decide +kernel)

theorem box0100110001 : Box 64 16 444 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,16,444,12⟩ radix rowTop016 rowLow085 rowTop016_ok rowLow085_ok (by decide +kernel)

theorem box01001100100 : Box 80 8 432 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,8,432,12⟩ radix rowTop020 rowLow083 rowTop020_ok rowLow083_ok (by decide +kernel)

theorem box01001100101 : Box 88 8 432 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨88,8,432,12⟩ radix rowTop022 rowLow083 rowTop022_ok rowLow083_ok (by decide +kernel)

theorem box0100110011 : Box 80 16 444 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,16,444,12⟩ radix rowTop021 rowLow085 rowTop021_ok rowLow085_ok (by decide +kernel)

theorem box01001101000 : Box 96 8 432 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,8,432,12⟩ radix rowTop023 rowLow083 rowTop023_ok rowLow083_ok (by decide +kernel)

theorem box01001101001 : Box 104 8 432 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨104,8,432,12⟩ radix rowTop026 rowLow083 rowTop026_ok rowLow083_ok (by decide +kernel)

theorem box0100110101 : Box 96 16 444 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,444,12⟩ radix rowTop024 rowLow085 rowTop024_ok rowLow085_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
