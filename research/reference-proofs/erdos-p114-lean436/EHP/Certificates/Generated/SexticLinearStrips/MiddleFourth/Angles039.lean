module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles035
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow032
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow031
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop001

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box01100101 : Box 64 32 600 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,600,24⟩ radix rowTop017 rowLow096 rowTop017_ok rowLow096_ok (by decide +kernel)

theorem box01100110 : Box 96 32 576 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,576,24⟩ radix rowTop025 rowLow095 rowTop025_ok rowLow095_ok (by decide +kernel)

theorem box01100111 : Box 96 32 600 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,600,24⟩ radix rowTop025 rowLow096 rowTop025_ok rowLow096_ok (by decide +kernel)

theorem box01101000 : Box 0 32 624 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,624,24⟩ radix rowTop002 rowLow097 rowTop002_ok rowLow097_ok (by decide +kernel)

theorem box01101001 : Box 32 32 624 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,624,24⟩ radix rowTop010 rowLow097 rowTop010_ok rowLow097_ok (by decide +kernel)

theorem box0110101 : Box 0 64 648 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,648,24⟩ radix rowTop003 rowLow098 rowTop003_ok rowLow098_ok (by decide +kernel)

theorem box01101100 : Box 64 32 624 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,624,24⟩ radix rowTop017 rowLow097 rowTop017_ok rowLow097_ok (by decide +kernel)

theorem box01101101 : Box 96 32 624 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,624,24⟩ radix rowTop025 rowLow097 rowTop025_ok rowLow097_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
