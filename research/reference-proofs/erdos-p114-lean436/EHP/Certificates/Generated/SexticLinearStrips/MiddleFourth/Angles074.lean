module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles070
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop017
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow014
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop019

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1101011001 : Box 192 16 276 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,16,276,12⟩ radix rowTop046 rowLow045 rowTop046_ok rowLow045_ok (by decide +kernel)

theorem box1101011010 : Box 208 16 264 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,16,264,12⟩ radix rowTop051 rowLow042 rowTop051_ok rowLow042_ok (by decide +kernel)

theorem box1101011011 : Box 208 16 276 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,16,276,12⟩ radix rowTop051 rowLow045 rowTop051_ok rowLow045_ok (by decide +kernel)

theorem box11010111000 : Box 224 16 264 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,16,264,6⟩ radix rowTop054 rowLow041 rowTop054_ok rowLow041_ok (by decide +kernel)

theorem box11010111001 : Box 224 16 270 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,16,270,6⟩ radix rowTop054 rowLow044 rowTop054_ok rowLow044_ok (by decide +kernel)

theorem box110101110100 : Box 240 8 264 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨240,8,264,6⟩ radix rowTop057 rowLow041 rowTop057_ok rowLow041_ok (by decide +kernel)

theorem box110101110101 : Box 248 8 264 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨248,8,264,6⟩ radix rowTop059 rowLow041 rowTop059_ok rowLow041_ok (by decide +kernel)

theorem box11010111011 : Box 240 16 270 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨240,16,270,6⟩ radix rowTop058 rowLow044 rowTop058_ok rowLow044_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
