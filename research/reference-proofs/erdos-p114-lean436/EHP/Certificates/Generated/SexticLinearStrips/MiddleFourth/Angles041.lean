module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles037
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow034
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow001
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow002

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0111111 : Box 96 32 720 48 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,720,48⟩ radix rowTop025 rowLow103 rowTop025_ok rowLow103_ok (by decide +kernel)

theorem box10000000 : Box 128 32 0 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,0,24⟩ radix rowTop032 rowLow000 rowTop032_ok rowLow000_ok (by decide +kernel)

theorem box10000001 : Box 128 32 24 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,24,24⟩ radix rowTop032 rowLow002 rowTop032_ok rowLow002_ok (by decide +kernel)

theorem box10000010 : Box 160 32 0 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,0,24⟩ radix rowTop040 rowLow000 rowTop040_ok rowLow000_ok (by decide +kernel)

theorem box10000011 : Box 160 32 24 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,24,24⟩ radix rowTop040 rowLow002 rowTop040_ok rowLow002_ok (by decide +kernel)

theorem box10000100 : Box 128 32 48 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,48,24⟩ radix rowTop032 rowLow004 rowTop032_ok rowLow004_ok (by decide +kernel)

theorem box10000101 : Box 160 32 48 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,48,24⟩ radix rowTop040 rowLow004 rowTop040_ok rowLow004_ok (by decide +kernel)

theorem box10000110 : Box 128 32 72 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,72,24⟩ radix rowTop032 rowLow007 rowTop032_ok rowLow007_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth
