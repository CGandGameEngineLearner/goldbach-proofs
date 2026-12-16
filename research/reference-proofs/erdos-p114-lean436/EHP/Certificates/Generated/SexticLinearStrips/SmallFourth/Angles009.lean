module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles005
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow003
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0001101101 : Box 64 32 90 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,90,6⟩ radix rowTop008 rowLow014 rowTop008_ok rowLow014_ok (by decide +kernel)

theorem box0001101110 : Box 96 32 84 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,84,6⟩ radix rowTop012 rowLow012 rowTop012_ok rowLow012_ok (by decide +kernel)

theorem box0001101111 : Box 96 32 90 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,90,6⟩ radix rowTop012 rowLow014 rowTop012_ok rowLow014_ok (by decide +kernel)

theorem box0001110000 : Box 128 32 72 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,72,6⟩ radix rowTop015 rowLow010 rowTop015_ok rowLow010_ok (by decide +kernel)

theorem box0001110001 : Box 128 32 78 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,78,6⟩ radix rowTop015 rowLow011 rowTop015_ok rowLow011_ok (by decide +kernel)

theorem box0001110010 : Box 160 32 72 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,72,6⟩ radix rowTop019 rowLow010 rowTop019_ok rowLow010_ok (by decide +kernel)

theorem box0001110011 : Box 160 32 78 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,78,6⟩ radix rowTop019 rowLow011 rowTop019_ok rowLow011_ok (by decide +kernel)

theorem box0001110100 : Box 192 32 72 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,72,6⟩ radix rowTop022 rowLow010 rowTop022_ok rowLow010_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
