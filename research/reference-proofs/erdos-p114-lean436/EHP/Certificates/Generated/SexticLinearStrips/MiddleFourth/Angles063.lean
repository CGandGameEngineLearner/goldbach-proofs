module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles059
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow001
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow002

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box11000010 : Box 192 32 24 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,24,24⟩ radix rowTop047 rowLow002 rowTop047_ok rowLow002_ok (by decide +kernel)

theorem box11000011 : Box 224 32 24 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,24,24⟩ radix rowTop055 rowLow002 rowTop055_ok rowLow002_ok (by decide +kernel)

theorem box110001000 : Box 192 32 48 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,48,12⟩ radix rowTop047 rowLow003 rowTop047_ok rowLow003_ok (by decide +kernel)

theorem box110001001 : Box 192 32 60 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,60,12⟩ radix rowTop047 rowLow005 rowTop047_ok rowLow005_ok (by decide +kernel)

theorem box110001010 : Box 224 32 48 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,48,12⟩ radix rowTop055 rowLow003 rowTop055_ok rowLow003_ok (by decide +kernel)

theorem box110001011 : Box 224 32 60 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,60,12⟩ radix rowTop055 rowLow005 rowTop055_ok rowLow005_ok (by decide +kernel)

theorem box11000110 : Box 192 32 72 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,72,24⟩ radix rowTop047 rowLow007 rowTop047_ok rowLow007_ok (by decide +kernel)

theorem box110001110 : Box 224 32 72 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,72,12⟩ radix rowTop055 rowLow006 rowTop055_ok rowLow006_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
