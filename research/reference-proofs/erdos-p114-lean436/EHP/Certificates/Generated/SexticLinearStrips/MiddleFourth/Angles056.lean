module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles052
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow022
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop014
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow023
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow025
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop011
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow026

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1010000110 : Box 160 16 396 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,16,396,12⟩ radix rowTop039 rowLow066 rowTop039_ok rowLow066_ok (by decide +kernel)

theorem box1010000111 : Box 176 16 396 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,16,396,12⟩ radix rowTop043 rowLow066 rowTop043_ok rowLow066_ok (by decide +kernel)

theorem box10100010000 : Box 128 16 408 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,408,6⟩ radix rowTop031 rowLow071 rowTop031_ok rowLow071_ok (by decide +kernel)

theorem box101000100010 : Box 128 8 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,8,414,6⟩ radix rowTop030 rowLow075 rowTop030_ok rowLow075_ok (by decide +kernel)

theorem box101000100011 : Box 136 8 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨136,8,414,6⟩ radix rowTop034 rowLow075 rowTop034_ok rowLow075_ok (by decide +kernel)

theorem box10100010010 : Box 144 16 408 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,408,6⟩ radix rowTop036 rowLow071 rowTop036_ok rowLow071_ok (by decide +kernel)

theorem box10100010011 : Box 144 16 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,414,6⟩ radix rowTop036 rowLow075 rowTop036_ok rowLow075_ok (by decide +kernel)

theorem box101000101000 : Box 128 8 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,8,420,6⟩ radix rowTop030 rowLow078 rowTop030_ok rowLow078_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
