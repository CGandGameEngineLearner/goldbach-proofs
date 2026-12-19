module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles023
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow012
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow013
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow014

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0101010110 : Box 224 32 240 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,240,6⟩ radix rowTop026 rowLow036 rowTop026_ok rowLow036_ok (by decide +kernel)

theorem box0101010111 : Box 224 32 246 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,246,6⟩ radix rowTop026 rowLow038 rowTop026_ok rowLow038_ok (by decide +kernel)

theorem box010101100 : Box 128 32 252 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,252,12⟩ radix rowTop015 rowLow039 rowTop015_ok rowLow039_ok (by decide +kernel)

theorem box010101101 : Box 160 32 252 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,252,12⟩ radix rowTop019 rowLow039 rowTop019_ok rowLow039_ok (by decide +kernel)

theorem box010101110 : Box 192 32 252 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,252,12⟩ radix rowTop022 rowLow039 rowTop022_ok rowLow039_ok (by decide +kernel)

theorem box010101111 : Box 224 32 252 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,252,12⟩ radix rowTop026 rowLow039 rowTop026_ok rowLow039_ok (by decide +kernel)

theorem box01011000 : Box 0 64 264 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,264,12⟩ radix rowTop002 rowLow041 rowTop002_ok rowLow041_ok (by decide +kernel)

theorem box01011001 : Box 0 64 276 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,276,12⟩ radix rowTop002 rowLow044 rowTop002_ok rowLow044_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
