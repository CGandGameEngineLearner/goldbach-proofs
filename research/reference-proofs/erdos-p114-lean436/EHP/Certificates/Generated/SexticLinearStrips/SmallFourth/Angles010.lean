module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles006
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow003
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0001110101 : Box 192 32 78 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,78,6⟩ radix rowTop022 rowLow011 rowTop022_ok rowLow011_ok (by decide +kernel)

theorem box0001110110 : Box 224 32 72 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,72,6⟩ radix rowTop026 rowLow010 rowTop026_ok rowLow010_ok (by decide +kernel)

theorem box0001110111 : Box 224 32 78 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,78,6⟩ radix rowTop026 rowLow011 rowTop026_ok rowLow011_ok (by decide +kernel)

theorem box0001111000 : Box 128 32 84 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,84,6⟩ radix rowTop015 rowLow012 rowTop015_ok rowLow012_ok (by decide +kernel)

theorem box0001111001 : Box 128 32 90 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,90,6⟩ radix rowTop015 rowLow014 rowTop015_ok rowLow014_ok (by decide +kernel)

theorem box0001111010 : Box 160 32 84 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,84,6⟩ radix rowTop019 rowLow012 rowTop019_ok rowLow012_ok (by decide +kernel)

theorem box0001111011 : Box 160 32 90 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,90,6⟩ radix rowTop019 rowLow014 rowTop019_ok rowLow014_ok (by decide +kernel)

theorem box0001111100 : Box 192 32 84 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,84,6⟩ radix rowTop022 rowLow012 rowTop022_ok rowLow012_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
