module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles003
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow006
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop009
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow005

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box001001010101 : Box 104 8 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨104,8,204,6⟩ radix rowTop026 rowLow018 rowTop026_ok rowLow018_ok (by decide +kernel)

theorem box00100101011 : Box 96 16 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,210,6⟩ radix rowTop024 rowLow020 rowTop024_ok rowLow020_ok (by decide +kernel)

theorem box00100101100 : Box 112 8 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,8,192,12⟩ radix rowTop027 rowLow016 rowTop027_ok rowLow016_ok (by decide +kernel)

theorem box00100101101 : Box 120 8 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨120,8,192,12⟩ radix rowTop029 rowLow016 rowTop029_ok rowLow016_ok (by decide +kernel)

theorem box001001011100 : Box 112 8 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,8,204,6⟩ radix rowTop027 rowLow018 rowTop027_ok rowLow018_ok (by decide +kernel)

theorem box001001011101 : Box 120 8 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨120,8,204,6⟩ radix rowTop029 rowLow018 rowTop029_ok rowLow018_ok (by decide +kernel)

theorem box001001011110 : Box 112 8 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,8,210,6⟩ radix rowTop027 rowLow020 rowTop027_ok rowLow020_ok (by decide +kernel)

theorem box001001011111 : Box 120 8 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨120,8,210,6⟩ radix rowTop029 rowLow020 rowTop029_ok rowLow020_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
