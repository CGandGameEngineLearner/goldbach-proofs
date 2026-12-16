module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles071
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop019
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow016

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1101011110 : Box 224 16 276 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,16,276,12⟩ radix rowTop054 rowLow045 rowTop054_ok rowLow045_ok (by decide +kernel)

theorem box1101011111 : Box 240 16 276 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨240,16,276,12⟩ radix rowTop058 rowLow045 rowTop058_ok rowLow045_ok (by decide +kernel)

theorem box110110000 : Box 192 32 288 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,288,12⟩ radix rowTop047 rowLow046 rowTop047_ok rowLow046_ok (by decide +kernel)

theorem box110110001 : Box 192 32 300 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,300,12⟩ radix rowTop047 rowLow048 rowTop047_ok rowLow048_ok (by decide +kernel)

theorem box1101100100 : Box 224 16 288 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,16,288,12⟩ radix rowTop054 rowLow046 rowTop054_ok rowLow046_ok (by decide +kernel)

theorem box1101100101 : Box 240 16 288 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨240,16,288,12⟩ radix rowTop058 rowLow046 rowTop058_ok rowLow046_ok (by decide +kernel)

theorem box110110011 : Box 224 32 300 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,300,12⟩ radix rowTop055 rowLow048 rowTop055_ok rowLow048_ok (by decide +kernel)

theorem box11011010 : Box 192 32 312 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,312,24⟩ radix rowTop047 rowLow050 rowTop047_ok rowLow050_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
