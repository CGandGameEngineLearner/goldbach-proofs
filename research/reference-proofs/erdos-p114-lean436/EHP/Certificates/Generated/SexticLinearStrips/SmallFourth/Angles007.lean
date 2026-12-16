module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles003
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow003
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0001011011 : Box 160 32 66 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,66,6⟩ radix rowTop019 rowLow009 rowTop019_ok rowLow009_ok (by decide +kernel)

theorem box0001011100 : Box 192 32 60 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,60,6⟩ radix rowTop022 rowLow008 rowTop022_ok rowLow008_ok (by decide +kernel)

theorem box0001011101 : Box 192 32 66 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,66,6⟩ radix rowTop022 rowLow009 rowTop022_ok rowLow009_ok (by decide +kernel)

theorem box0001011110 : Box 224 32 60 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,60,6⟩ radix rowTop026 rowLow008 rowTop026_ok rowLow008_ok (by decide +kernel)

theorem box0001011111 : Box 224 32 66 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,66,6⟩ radix rowTop026 rowLow009 rowTop026_ok rowLow009_ok (by decide +kernel)

theorem box0001100000 : Box 0 32 72 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,72,6⟩ radix rowTop001 rowLow010 rowTop001_ok rowLow010_ok (by decide +kernel)

theorem box0001100001 : Box 0 32 78 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,78,6⟩ radix rowTop001 rowLow011 rowTop001_ok rowLow011_ok (by decide +kernel)

theorem box0001100010 : Box 32 32 72 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,72,6⟩ radix rowTop005 rowLow010 rowTop005_ok rowLow010_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
