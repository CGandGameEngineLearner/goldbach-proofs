module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles009
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow006

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box001010011 : Box 160 32 108 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,108,12⟩ radix rowTop019 rowLow016 rowTop019_ok rowLow016_ok (by decide +kernel)

theorem box001010100 : Box 192 32 96 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,96,12⟩ radix rowTop022 rowLow015 rowTop022_ok rowLow015_ok (by decide +kernel)

theorem box001010101 : Box 224 32 96 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,96,12⟩ radix rowTop026 rowLow015 rowTop026_ok rowLow015_ok (by decide +kernel)

theorem box001010110 : Box 192 32 108 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,108,12⟩ radix rowTop022 rowLow016 rowTop022_ok rowLow016_ok (by decide +kernel)

theorem box001010111 : Box 224 32 108 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,108,12⟩ radix rowTop026 rowLow016 rowTop026_ok rowLow016_ok (by decide +kernel)

theorem box00101100 : Box 128 64 120 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,120,12⟩ radix rowTop016 rowLow017 rowTop016_ok rowLow017_ok (by decide +kernel)

theorem box00101101 : Box 128 64 132 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,132,12⟩ radix rowTop016 rowLow018 rowTop016_ok rowLow018_ok (by decide +kernel)

theorem box00101110 : Box 192 64 120 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,120,12⟩ radix rowTop023 rowLow017 rowTop023_ok rowLow017_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
