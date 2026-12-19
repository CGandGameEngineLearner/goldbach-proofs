module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Data
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0000101100 : Box 64 32 36 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,36,6⟩ radix rowTop008 rowLow003 rowTop008_ok rowLow003_ok (by decide +kernel)

theorem box0000101101 : Box 64 32 42 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,42,6⟩ radix rowTop008 rowLow005 rowTop008_ok rowLow005_ok (by decide +kernel)

theorem box0000101110 : Box 96 32 36 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,36,6⟩ radix rowTop012 rowLow003 rowTop012_ok rowLow003_ok (by decide +kernel)

theorem box0000101111 : Box 96 32 42 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,42,6⟩ radix rowTop012 rowLow005 rowTop012_ok rowLow005_ok (by decide +kernel)

theorem box000011000 : Box 128 32 24 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,24,12⟩ radix rowTop015 rowLow002 rowTop015_ok rowLow002_ok (by decide +kernel)

theorem box000011001 : Box 160 32 24 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,24,12⟩ radix rowTop019 rowLow002 rowTop019_ok rowLow002_ok (by decide +kernel)

theorem box00001101 : Box 192 64 24 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,24,12⟩ radix rowTop023 rowLow002 rowTop023_ok rowLow002_ok (by decide +kernel)

theorem box0000111000 : Box 128 32 36 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,36,6⟩ radix rowTop015 rowLow003 rowTop015_ok rowLow003_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
