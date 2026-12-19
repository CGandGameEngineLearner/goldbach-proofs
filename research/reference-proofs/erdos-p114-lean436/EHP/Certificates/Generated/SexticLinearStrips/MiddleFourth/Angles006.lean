module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles002
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow006
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00100100011 : Box 88 8 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨88,8,192,12⟩ radix rowTop022 rowLow016 rowTop022_ok rowLow016_ok (by decide +kernel)

theorem box00100100100 : Box 64 16 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,16,204,6⟩ radix rowTop016 rowLow018 rowTop016_ok rowLow018_ok (by decide +kernel)

theorem box00100100101 : Box 64 16 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,16,210,6⟩ radix rowTop016 rowLow020 rowTop016_ok rowLow020_ok (by decide +kernel)

theorem box00100100110 : Box 80 16 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,16,204,6⟩ radix rowTop021 rowLow018 rowTop021_ok rowLow018_ok (by decide +kernel)

theorem box00100100111 : Box 80 16 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,16,210,6⟩ radix rowTop021 rowLow020 rowTop021_ok rowLow020_ok (by decide +kernel)

theorem box00100101000 : Box 96 8 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,8,192,12⟩ radix rowTop023 rowLow016 rowTop023_ok rowLow016_ok (by decide +kernel)

theorem box00100101001 : Box 104 8 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨104,8,192,12⟩ radix rowTop026 rowLow016 rowTop026_ok rowLow016_ok (by decide +kernel)

theorem box001001010100 : Box 96 8 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,8,204,6⟩ radix rowTop023 rowLow018 rowTop023_ok rowLow018_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
