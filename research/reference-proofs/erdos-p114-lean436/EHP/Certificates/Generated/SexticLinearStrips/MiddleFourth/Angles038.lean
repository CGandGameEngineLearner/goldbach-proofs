module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles034
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow031
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow032
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box01011111 : Box 96 32 552 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,552,24⟩ radix rowTop025 rowLow093 rowTop025_ok rowLow093_ok (by decide +kernel)

theorem box011000000 : Box 0 16 576 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,16,576,24⟩ radix rowTop001 rowLow095 rowTop001_ok rowLow095_ok (by decide +kernel)

theorem box011000001 : Box 16 16 576 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨16,16,576,24⟩ radix rowTop006 rowLow095 rowTop006_ok rowLow095_ok (by decide +kernel)

theorem box01100001 : Box 0 32 600 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,600,24⟩ radix rowTop002 rowLow096 rowTop002_ok rowLow096_ok (by decide +kernel)

theorem box011000100 : Box 32 16 576 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,16,576,24⟩ radix rowTop009 rowLow095 rowTop009_ok rowLow095_ok (by decide +kernel)

theorem box011000101 : Box 48 16 576 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨48,16,576,24⟩ radix rowTop013 rowLow095 rowTop013_ok rowLow095_ok (by decide +kernel)

theorem box01100011 : Box 32 32 600 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,600,24⟩ radix rowTop010 rowLow096 rowTop010_ok rowLow096_ok (by decide +kernel)

theorem box01100100 : Box 64 32 576 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,576,24⟩ radix rowTop017 rowLow095 rowTop017_ok rowLow095_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
