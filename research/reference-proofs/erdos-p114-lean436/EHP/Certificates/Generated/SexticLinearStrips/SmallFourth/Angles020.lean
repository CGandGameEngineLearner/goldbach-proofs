module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles016
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow010
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow009
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box01000101011 : Box 144 16 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,210,6⟩ radix rowTop017 rowLow030 rowTop017_ok rowLow030_ok (by decide +kernel)

theorem box0100010110 : Box 160 32 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,204,6⟩ radix rowTop019 rowLow028 rowTop019_ok rowLow028_ok (by decide +kernel)

theorem box01000101110 : Box 160 16 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,16,210,6⟩ radix rowTop018 rowLow030 rowTop018_ok rowLow030_ok (by decide +kernel)

theorem box01000101111 : Box 176 16 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,16,210,6⟩ radix rowTop020 rowLow030 rowTop020_ok rowLow030_ok (by decide +kernel)

theorem box010001100 : Box 192 32 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,192,12⟩ radix rowTop022 rowLow026 rowTop022_ok rowLow026_ok (by decide +kernel)

theorem box010001101 : Box 224 32 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,192,12⟩ radix rowTop026 rowLow026 rowTop026_ok rowLow026_ok (by decide +kernel)

theorem box0100011100 : Box 192 32 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,204,6⟩ radix rowTop022 rowLow028 rowTop022_ok rowLow028_ok (by decide +kernel)

theorem box01000111010 : Box 192 16 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,16,210,6⟩ radix rowTop021 rowLow030 rowTop021_ok rowLow030_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
