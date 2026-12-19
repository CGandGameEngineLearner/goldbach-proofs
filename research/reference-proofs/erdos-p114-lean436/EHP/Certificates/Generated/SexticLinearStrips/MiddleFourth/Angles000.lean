module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Data
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow001
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow002

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0000000 : Box 0 32 0 48 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,0,48⟩ radix rowTop002 rowLow001 rowTop002_ok rowLow001_ok (by decide +kernel)

theorem box0000001 : Box 32 32 0 48 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,0,48⟩ radix rowTop010 rowLow001 rowTop010_ok rowLow001_ok (by decide +kernel)

theorem box00000100 : Box 64 32 0 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,0,24⟩ radix rowTop017 rowLow000 rowTop017_ok rowLow000_ok (by decide +kernel)

theorem box00000101 : Box 64 32 24 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,24,24⟩ radix rowTop017 rowLow002 rowTop017_ok rowLow002_ok (by decide +kernel)

theorem box00000110 : Box 96 32 0 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,0,24⟩ radix rowTop025 rowLow000 rowTop025_ok rowLow000_ok (by decide +kernel)

theorem box00000111 : Box 96 32 24 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,24,24⟩ radix rowTop025 rowLow002 rowTop025_ok rowLow002_ok (by decide +kernel)

theorem box0000100 : Box 0 64 48 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,48,24⟩ radix rowTop003 rowLow004 rowTop003_ok rowLow004_ok (by decide +kernel)

theorem box0000101 : Box 0 64 72 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,72,24⟩ radix rowTop003 rowLow007 rowTop003_ok rowLow007_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
