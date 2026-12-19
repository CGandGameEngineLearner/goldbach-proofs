module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Data
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0000111001 : Box 128 32 42 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,42,6⟩ radix rowTop015 rowLow005 rowTop015_ok rowLow005_ok (by decide +kernel)

theorem box0000111010 : Box 160 32 36 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,36,6⟩ radix rowTop019 rowLow003 rowTop019_ok rowLow003_ok (by decide +kernel)

theorem box0000111011 : Box 160 32 42 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,42,6⟩ radix rowTop019 rowLow005 rowTop019_ok rowLow005_ok (by decide +kernel)

theorem box000011110 : Box 192 32 36 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,36,12⟩ radix rowTop022 rowLow004 rowTop022_ok rowLow004_ok (by decide +kernel)

theorem box000011111 : Box 224 32 36 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,36,12⟩ radix rowTop026 rowLow004 rowTop026_ok rowLow004_ok (by decide +kernel)

theorem box0001000000 : Box 0 32 48 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,48,6⟩ radix rowTop001 rowLow006 rowTop001_ok rowLow006_ok (by decide +kernel)

theorem box0001000001 : Box 32 32 48 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,48,6⟩ radix rowTop005 rowLow006 rowTop005_ok rowLow006_ok (by decide +kernel)

theorem box0001000010 : Box 0 32 54 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,54,6⟩ radix rowTop001 rowLow007 rowTop001_ok rowLow007_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
