module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles031
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop009
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow027
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow028
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow029
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box01001101100 : Box 112 8 432 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,8,432,12⟩ radix rowTop027 rowLow083 rowTop027_ok rowLow083_ok (by decide +kernel)

theorem box01001101101 : Box 120 8 432 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨120,8,432,12⟩ radix rowTop029 rowLow083 rowTop029_ok rowLow083_ok (by decide +kernel)

theorem box0100110111 : Box 112 16 444 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,444,12⟩ radix rowTop028 rowLow085 rowTop028_ok rowLow085_ok (by decide +kernel)

theorem box010011100 : Box 64 16 456 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,16,456,24⟩ radix rowTop016 rowLow087 rowTop016_ok rowLow087_ok (by decide +kernel)

theorem box010011101 : Box 80 16 456 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,16,456,24⟩ radix rowTop021 rowLow087 rowTop021_ok rowLow087_ok (by decide +kernel)

theorem box010011110 : Box 96 16 456 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,456,24⟩ radix rowTop024 rowLow087 rowTop024_ok rowLow087_ok (by decide +kernel)

theorem box010011111 : Box 112 16 456 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,456,24⟩ radix rowTop028 rowLow087 rowTop028_ok rowLow087_ok (by decide +kernel)

theorem box01010000 : Box 0 32 480 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,480,24⟩ radix rowTop002 rowLow089 rowTop002_ok rowLow089_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
