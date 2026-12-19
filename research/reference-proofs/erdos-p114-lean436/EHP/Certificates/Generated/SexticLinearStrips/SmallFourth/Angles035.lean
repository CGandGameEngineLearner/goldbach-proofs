module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles031
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow020
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow021
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow017
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow018
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box011101101 : Box 32 32 372 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,372,12⟩ radix rowTop005 rowLow062 rowTop005_ok rowLow062_ok (by decide +kernel)

theorem box011101110 : Box 64 64 372 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,372,6⟩ radix rowTop009 rowLow061 rowTop009_ok rowLow061_ok (by decide +kernel)

theorem box011101111 : Box 64 64 378 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,378,6⟩ radix rowTop009 rowLow063 rowTop009_ok rowLow063_ok (by decide +kernel)

theorem box011110000 : Box 128 32 336 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,336,12⟩ radix rowTop015 rowLow053 rowTop015_ok rowLow053_ok (by decide +kernel)

theorem box011110001 : Box 160 32 336 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,336,12⟩ radix rowTop019 rowLow053 rowTop019_ok rowLow053_ok (by decide +kernel)

theorem box01111001 : Box 128 64 348 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,348,12⟩ radix rowTop016 rowLow056 rowTop016_ok rowLow056_ok (by decide +kernel)

theorem box01111010 : Box 192 64 336 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,336,12⟩ radix rowTop023 rowLow053 rowTop023_ok rowLow053_ok (by decide +kernel)

theorem box01111011 : Box 192 64 348 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,348,12⟩ radix rowTop023 rowLow056 rowTop023_ok rowLow056_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
