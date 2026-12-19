module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles028
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow027
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop009
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow026
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop002

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box010001111010 : Box 96 8 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,8,426,6⟩ radix rowTop023 rowLow081 rowTop023_ok rowLow081_ok (by decide +kernel)

theorem box010001111011 : Box 104 8 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨104,8,426,6⟩ radix rowTop026 rowLow081 rowTop026_ok rowLow081_ok (by decide +kernel)

theorem box010001111100 : Box 112 8 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,8,420,6⟩ radix rowTop027 rowLow078 rowTop027_ok rowLow078_ok (by decide +kernel)

theorem box010001111101 : Box 120 8 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨120,8,420,6⟩ radix rowTop029 rowLow078 rowTop029_ok rowLow078_ok (by decide +kernel)

theorem box010001111110 : Box 112 8 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,8,426,6⟩ radix rowTop027 rowLow081 rowTop027_ok rowLow081_ok (by decide +kernel)

theorem box010001111111 : Box 120 8 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨120,8,426,6⟩ radix rowTop029 rowLow081 rowTop029_ok rowLow081_ok (by decide +kernel)

theorem box0100100000 : Box 0 16 432 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,16,432,12⟩ radix rowTop001 rowLow083 rowTop001_ok rowLow083_ok (by decide +kernel)

theorem box0100100001 : Box 16 16 432 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨16,16,432,12⟩ radix rowTop006 rowLow083 rowTop006_ok rowLow083_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
