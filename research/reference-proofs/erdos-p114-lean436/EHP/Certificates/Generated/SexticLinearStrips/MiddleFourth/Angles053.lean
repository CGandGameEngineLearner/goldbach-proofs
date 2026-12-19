module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles049
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow014
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop014
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow016

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1001011011 : Box 144 16 276 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,276,12⟩ radix rowTop036 rowLow045 rowTop036_ok rowLow045_ok (by decide +kernel)

theorem box1001011100 : Box 160 16 264 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,16,264,12⟩ radix rowTop039 rowLow042 rowTop039_ok rowLow042_ok (by decide +kernel)

theorem box1001011101 : Box 160 16 276 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,16,276,12⟩ radix rowTop039 rowLow045 rowTop039_ok rowLow045_ok (by decide +kernel)

theorem box1001011110 : Box 176 16 264 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,16,264,12⟩ radix rowTop043 rowLow042 rowTop043_ok rowLow042_ok (by decide +kernel)

theorem box1001011111 : Box 176 16 276 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,16,276,12⟩ radix rowTop043 rowLow045 rowTop043_ok rowLow045_ok (by decide +kernel)

theorem box10011000 : Box 128 32 288 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,288,24⟩ radix rowTop032 rowLow047 rowTop032_ok rowLow047_ok (by decide +kernel)

theorem box10011001 : Box 160 32 288 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,288,24⟩ radix rowTop040 rowLow047 rowTop040_ok rowLow047_ok (by decide +kernel)

theorem box10011010 : Box 128 32 312 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,312,24⟩ radix rowTop032 rowLow050 rowTop032_ok rowLow050_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
