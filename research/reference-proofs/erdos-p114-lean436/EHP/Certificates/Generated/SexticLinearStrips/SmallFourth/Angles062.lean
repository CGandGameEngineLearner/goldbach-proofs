module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles058
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow032
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow033
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop003

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box110011100 : Box 192 32 600 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,600,12⟩ radix rowTop022 rowLow097 rowTop022_ok rowLow097_ok (by decide +kernel)

theorem box110011101 : Box 224 32 600 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,600,12⟩ radix rowTop026 rowLow097 rowTop026_ok rowLow097_ok (by decide +kernel)

theorem box110011110 : Box 192 32 612 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,612,12⟩ radix rowTop022 rowLow098 rowTop022_ok rowLow098_ok (by decide +kernel)

theorem box110011111 : Box 224 32 612 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,612,12⟩ radix rowTop026 rowLow098 rowTop026_ok rowLow098_ok (by decide +kernel)

theorem box11010000 : Box 0 64 624 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,624,12⟩ radix rowTop002 rowLow099 rowTop002_ok rowLow099_ok (by decide +kernel)

theorem box11010001 : Box 64 64 624 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,624,12⟩ radix rowTop009 rowLow099 rowTop009_ok rowLow099_ok (by decide +kernel)

theorem box11010010 : Box 0 64 636 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,636,12⟩ radix rowTop002 rowLow100 rowTop002_ok rowLow100_ok (by decide +kernel)

theorem box11010011 : Box 64 64 636 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,636,12⟩ radix rowTop009 rowLow100 rowTop009_ok rowLow100_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
