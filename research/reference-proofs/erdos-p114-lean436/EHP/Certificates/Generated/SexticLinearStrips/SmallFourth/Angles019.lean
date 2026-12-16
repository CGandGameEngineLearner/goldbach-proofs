module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles015
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow010
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow009
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box01000011110 : Box 96 16 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,210,6⟩ radix rowTop011 rowLow030 rowTop011_ok rowLow030_ok (by decide +kernel)

theorem box01000011111 : Box 112 16 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,210,6⟩ radix rowTop013 rowLow030 rowTop013_ok rowLow030_ok (by decide +kernel)

theorem box0100010000 : Box 128 32 192 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,192,6⟩ radix rowTop015 rowLow025 rowTop015_ok rowLow025_ok (by decide +kernel)

theorem box0100010001 : Box 128 32 198 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,198,6⟩ radix rowTop015 rowLow027 rowTop015_ok rowLow027_ok (by decide +kernel)

theorem box010001001 : Box 160 32 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,192,12⟩ radix rowTop019 rowLow026 rowTop019_ok rowLow026_ok (by decide +kernel)

theorem box01000101000 : Box 128 16 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,204,6⟩ radix rowTop014 rowLow028 rowTop014_ok rowLow028_ok (by decide +kernel)

theorem box01000101001 : Box 144 16 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,204,6⟩ radix rowTop017 rowLow028 rowTop017_ok rowLow028_ok (by decide +kernel)

theorem box01000101010 : Box 128 16 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,210,6⟩ radix rowTop014 rowLow030 rowTop014_ok rowLow030_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
