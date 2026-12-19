module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles024
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow013
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow014
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box01011010 : Box 64 64 264 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,264,12⟩ radix rowTop009 rowLow041 rowTop009_ok rowLow041_ok (by decide +kernel)

theorem box01011011 : Box 64 64 276 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,276,12⟩ radix rowTop009 rowLow044 rowTop009_ok rowLow044_ok (by decide +kernel)

theorem box010111000 : Box 128 64 264 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,264,6⟩ radix rowTop016 rowLow040 rowTop016_ok rowLow040_ok (by decide +kernel)

theorem box010111001 : Box 128 64 270 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,270,6⟩ radix rowTop016 rowLow042 rowTop016_ok rowLow042_ok (by decide +kernel)

theorem box010111010 : Box 192 64 264 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,264,6⟩ radix rowTop023 rowLow040 rowTop023_ok rowLow040_ok (by decide +kernel)

theorem box010111011 : Box 192 64 270 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,270,6⟩ radix rowTop023 rowLow042 rowTop023_ok rowLow042_ok (by decide +kernel)

theorem box010111100 : Box 128 32 276 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,276,12⟩ radix rowTop015 rowLow044 rowTop015_ok rowLow044_ok (by decide +kernel)

theorem box010111101 : Box 160 32 276 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,276,12⟩ radix rowTop019 rowLow044 rowTop019_ok rowLow044_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
