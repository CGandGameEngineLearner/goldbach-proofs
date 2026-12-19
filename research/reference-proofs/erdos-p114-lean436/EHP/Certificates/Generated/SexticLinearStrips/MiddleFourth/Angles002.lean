module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Data
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow004
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00010101 : Box 96 32 96 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,96,24⟩ radix rowTop025 rowLow009 rowTop025_ok rowLow009_ok (by decide +kernel)

theorem box00010110 : Box 64 32 120 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,120,24⟩ radix rowTop017 rowLow010 rowTop017_ok rowLow010_ok (by decide +kernel)

theorem box00010111 : Box 96 32 120 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,120,24⟩ radix rowTop025 rowLow010 rowTop025_ok rowLow010_ok (by decide +kernel)

theorem box00011000 : Box 0 32 144 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,144,24⟩ radix rowTop002 rowLow011 rowTop002_ok rowLow011_ok (by decide +kernel)

theorem box000110010 : Box 0 16 168 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,16,168,24⟩ radix rowTop001 rowLow013 rowTop001_ok rowLow013_ok (by decide +kernel)

theorem box000110011 : Box 16 16 168 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨16,16,168,24⟩ radix rowTop006 rowLow013 rowTop006_ok rowLow013_ok (by decide +kernel)

theorem box00011010 : Box 32 32 144 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,144,24⟩ radix rowTop010 rowLow011 rowTop010_ok rowLow011_ok (by decide +kernel)

theorem box000110110 : Box 32 16 168 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,16,168,24⟩ radix rowTop009 rowLow013 rowTop009_ok rowLow013_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
