module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles032
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow029
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow030
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box01010001 : Box 32 32 480 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,480,24⟩ radix rowTop010 rowLow089 rowTop010_ok rowLow089_ok (by decide +kernel)

theorem box01010010 : Box 0 32 504 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,504,24⟩ radix rowTop002 rowLow090 rowTop002_ok rowLow090_ok (by decide +kernel)

theorem box01010011 : Box 32 32 504 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,504,24⟩ radix rowTop010 rowLow090 rowTop010_ok rowLow090_ok (by decide +kernel)

theorem box01010100 : Box 64 32 480 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,480,24⟩ radix rowTop017 rowLow089 rowTop017_ok rowLow089_ok (by decide +kernel)

theorem box01010101 : Box 96 32 480 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,480,24⟩ radix rowTop025 rowLow089 rowTop025_ok rowLow089_ok (by decide +kernel)

theorem box01010110 : Box 64 32 504 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,504,24⟩ radix rowTop017 rowLow090 rowTop017_ok rowLow090_ok (by decide +kernel)

theorem box01010111 : Box 96 32 504 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,504,24⟩ radix rowTop025 rowLow090 rowTop025_ok rowLow090_ok (by decide +kernel)

theorem box01011000 : Box 0 32 528 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,528,24⟩ radix rowTop002 rowLow091 rowTop002_ok rowLow091_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
