module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles075
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow027
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop019
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow028
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow029
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop015

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1110011000 : Box 224 16 432 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,16,432,12⟩ radix rowTop054 rowLow083 rowTop054_ok rowLow083_ok (by decide +kernel)

theorem box1110011001 : Box 240 16 432 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨240,16,432,12⟩ radix rowTop058 rowLow083 rowTop058_ok rowLow083_ok (by decide +kernel)

theorem box1110011010 : Box 224 16 444 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,16,444,12⟩ radix rowTop054 rowLow085 rowTop054_ok rowLow085_ok (by decide +kernel)

theorem box1110011011 : Box 240 16 444 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨240,16,444,12⟩ radix rowTop058 rowLow085 rowTop058_ok rowLow085_ok (by decide +kernel)

theorem box111001110 : Box 224 16 456 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,16,456,24⟩ radix rowTop054 rowLow087 rowTop054_ok rowLow087_ok (by decide +kernel)

theorem box111001111 : Box 240 16 456 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨240,16,456,24⟩ radix rowTop058 rowLow087 rowTop058_ok rowLow087_ok (by decide +kernel)

theorem box11101000 : Box 192 32 480 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,480,24⟩ radix rowTop047 rowLow089 rowTop047_ok rowLow089_ok (by decide +kernel)

theorem box11101001 : Box 224 32 480 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,480,24⟩ radix rowTop055 rowLow089 rowTop055_ok rowLow089_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
