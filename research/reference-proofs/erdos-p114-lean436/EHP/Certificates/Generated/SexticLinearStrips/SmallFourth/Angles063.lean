module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles059
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow033
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow034
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop003

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box11010100 : Box 128 64 624 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,624,12⟩ radix rowTop016 rowLow099 rowTop016_ok rowLow099_ok (by decide +kernel)

theorem box11010101 : Box 192 64 624 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,624,12⟩ radix rowTop023 rowLow099 rowTop023_ok rowLow099_ok (by decide +kernel)

theorem box11010110 : Box 128 64 636 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,636,12⟩ radix rowTop016 rowLow100 rowTop016_ok rowLow100_ok (by decide +kernel)

theorem box11010111 : Box 192 64 636 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,636,12⟩ radix rowTop023 rowLow100 rowTop023_ok rowLow100_ok (by decide +kernel)

theorem box11011000 : Box 0 64 648 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,648,12⟩ radix rowTop002 rowLow101 rowTop002_ok rowLow101_ok (by decide +kernel)

theorem box110110010 : Box 0 32 660 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,660,12⟩ radix rowTop001 rowLow102 rowTop001_ok rowLow102_ok (by decide +kernel)

theorem box110110011 : Box 32 32 660 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,660,12⟩ radix rowTop005 rowLow102 rowTop005_ok rowLow102_ok (by decide +kernel)

theorem box11011010 : Box 64 64 648 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,648,12⟩ radix rowTop009 rowLow101 rowTop009_ok rowLow101_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
