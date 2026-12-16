module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles028
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow016
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow017

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box011010110 : Box 192 32 300 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,300,12⟩ radix rowTop022 rowLow049 rowTop022_ok rowLow049_ok (by decide +kernel)

theorem box011010111 : Box 224 32 300 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,300,12⟩ radix rowTop026 rowLow049 rowTop026_ok rowLow049_ok (by decide +kernel)

theorem box01101100 : Box 128 64 312 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,312,12⟩ radix rowTop016 rowLow050 rowTop016_ok rowLow050_ok (by decide +kernel)

theorem box01101101 : Box 128 64 324 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,324,12⟩ radix rowTop016 rowLow051 rowTop016_ok rowLow051_ok (by decide +kernel)

theorem box011011100 : Box 192 32 312 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,312,12⟩ radix rowTop022 rowLow050 rowTop022_ok rowLow050_ok (by decide +kernel)

theorem box011011101 : Box 224 32 312 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,312,12⟩ radix rowTop026 rowLow050 rowTop026_ok rowLow050_ok (by decide +kernel)

theorem box011011110 : Box 192 32 324 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,324,12⟩ radix rowTop022 rowLow051 rowTop022_ok rowLow051_ok (by decide +kernel)

theorem box011011111 : Box 224 32 324 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,324,12⟩ radix rowTop026 rowLow051 rowTop026_ok rowLow051_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
