module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Data
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box000010000 : Box 0 32 24 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,24,12⟩ radix rowTop001 rowLow002 rowTop001_ok rowLow002_ok (by decide +kernel)

theorem box000010001 : Box 32 32 24 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,24,12⟩ radix rowTop005 rowLow002 rowTop005_ok rowLow002_ok (by decide +kernel)

theorem box0000100100 : Box 0 32 36 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,36,6⟩ radix rowTop001 rowLow003 rowTop001_ok rowLow003_ok (by decide +kernel)

theorem box0000100101 : Box 0 32 42 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,42,6⟩ radix rowTop001 rowLow005 rowTop001_ok rowLow005_ok (by decide +kernel)

theorem box0000100110 : Box 32 32 36 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,36,6⟩ radix rowTop005 rowLow003 rowTop005_ok rowLow003_ok (by decide +kernel)

theorem box0000100111 : Box 32 32 42 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,42,6⟩ radix rowTop005 rowLow005 rowTop005_ok rowLow005_ok (by decide +kernel)

theorem box000010100 : Box 64 32 24 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,24,12⟩ radix rowTop008 rowLow002 rowTop008_ok rowLow002_ok (by decide +kernel)

theorem box000010101 : Box 96 32 24 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,24,12⟩ radix rowTop012 rowLow002 rowTop012_ok rowLow002_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
