module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Data
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow001
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow002
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00001100 : Box 64 32 48 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,48,24⟩ radix rowTop017 rowLow004 rowTop017_ok rowLow004_ok (by decide +kernel)

theorem box00001101 : Box 96 32 48 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,48,24⟩ radix rowTop025 rowLow004 rowTop025_ok rowLow004_ok (by decide +kernel)

theorem box00001110 : Box 64 32 72 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,72,24⟩ radix rowTop017 rowLow007 rowTop017_ok rowLow007_ok (by decide +kernel)

theorem box00001111 : Box 96 32 72 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,72,24⟩ radix rowTop025 rowLow007 rowTop025_ok rowLow007_ok (by decide +kernel)

theorem box0001000 : Box 0 64 96 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,96,24⟩ radix rowTop003 rowLow009 rowTop003_ok rowLow009_ok (by decide +kernel)

theorem box00010010 : Box 0 32 120 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,120,24⟩ radix rowTop002 rowLow010 rowTop002_ok rowLow010_ok (by decide +kernel)

theorem box00010011 : Box 32 32 120 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,120,24⟩ radix rowTop010 rowLow010 rowTop010_ok rowLow010_ok (by decide +kernel)

theorem box00010100 : Box 64 32 96 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,96,24⟩ radix rowTop017 rowLow009 rowTop017_ok rowLow009_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
