module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles032
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow019
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow020
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow021
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow022

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box01111100 : Box 128 64 360 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,360,12⟩ radix rowTop016 rowLow059 rowTop016_ok rowLow059_ok (by decide +kernel)

theorem box01111101 : Box 128 64 372 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,372,12⟩ radix rowTop016 rowLow062 rowTop016_ok rowLow062_ok (by decide +kernel)

theorem box01111110 : Box 192 64 360 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,360,12⟩ radix rowTop023 rowLow059 rowTop023_ok rowLow059_ok (by decide +kernel)

theorem box01111111 : Box 192 64 372 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,372,12⟩ radix rowTop023 rowLow062 rowTop023_ok rowLow062_ok (by decide +kernel)

theorem box100000000 : Box 0 32 384 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,384,12⟩ radix rowTop001 rowLow064 rowTop001_ok rowLow064_ok (by decide +kernel)

theorem box100000001 : Box 32 32 384 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,384,12⟩ radix rowTop005 rowLow064 rowTop005_ok rowLow064_ok (by decide +kernel)

theorem box1000000100 : Box 0 32 396 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,396,6⟩ radix rowTop001 rowLow065 rowTop001_ok rowLow065_ok (by decide +kernel)

theorem box1000000101 : Box 0 32 402 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,402,6⟩ radix rowTop001 rowLow067 rowTop001_ok rowLow067_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
