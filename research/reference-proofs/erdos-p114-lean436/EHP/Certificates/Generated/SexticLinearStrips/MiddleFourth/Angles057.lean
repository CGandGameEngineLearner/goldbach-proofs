module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles053
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop011
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow026
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow027
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow024
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop014

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box101000101001 : Box 136 8 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨136,8,420,6⟩ radix rowTop034 rowLow078 rowTop034_ok rowLow078_ok (by decide +kernel)

theorem box101000101010 : Box 128 8 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,8,426,6⟩ radix rowTop030 rowLow081 rowTop030_ok rowLow081_ok (by decide +kernel)

theorem box101000101011 : Box 136 8 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨136,8,426,6⟩ radix rowTop034 rowLow081 rowTop034_ok rowLow081_ok (by decide +kernel)

theorem box10100010110 : Box 144 16 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,420,6⟩ radix rowTop036 rowLow078 rowTop036_ok rowLow078_ok (by decide +kernel)

theorem box101000101110 : Box 144 8 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,8,426,6⟩ radix rowTop035 rowLow081 rowTop035_ok rowLow081_ok (by decide +kernel)

theorem box101000101111 : Box 152 8 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨152,8,426,6⟩ radix rowTop037 rowLow081 rowTop037_ok rowLow081_ok (by decide +kernel)

theorem box1010001100 : Box 160 16 408 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,16,408,12⟩ radix rowTop039 rowLow072 rowTop039_ok rowLow072_ok (by decide +kernel)

theorem box1010001101 : Box 176 16 408 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,16,408,12⟩ radix rowTop043 rowLow072 rowTop043_ok rowLow072_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
