module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles061
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow034
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow035

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box111000000 : Box 0 32 672 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,672,12⟩ radix rowTop001 rowLow103 rowTop001_ok rowLow103_ok (by decide +kernel)

theorem box111000001 : Box 32 32 672 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,672,12⟩ radix rowTop005 rowLow103 rowTop005_ok rowLow103_ok (by decide +kernel)

theorem box111000010 : Box 64 32 672 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,672,12⟩ radix rowTop008 rowLow103 rowTop008_ok rowLow103_ok (by decide +kernel)

theorem box111000011 : Box 96 32 672 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,672,12⟩ radix rowTop012 rowLow103 rowTop012_ok rowLow103_ok (by decide +kernel)

theorem box1110001000 : Box 0 32 684 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,684,6⟩ radix rowTop001 rowLow104 rowTop001_ok rowLow104_ok (by decide +kernel)

theorem box1110001001 : Box 0 32 690 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,690,6⟩ radix rowTop001 rowLow105 rowTop001_ok rowLow105_ok (by decide +kernel)

theorem box1110001010 : Box 32 32 684 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,684,6⟩ radix rowTop005 rowLow104 rowTop005_ok rowLow104_ok (by decide +kernel)

theorem box1110001011 : Box 32 32 690 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,690,6⟩ radix rowTop005 rowLow105 rowTop005_ok rowLow105_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
