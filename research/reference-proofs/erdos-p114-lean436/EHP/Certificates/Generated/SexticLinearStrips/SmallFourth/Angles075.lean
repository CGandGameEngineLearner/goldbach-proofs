module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles071
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow037
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow038

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box111110101 : Box 160 32 732 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,732,12⟩ radix rowTop019 rowLow113 rowTop019_ok rowLow113_ok (by decide +kernel)

theorem box111110110 : Box 192 32 732 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,732,12⟩ radix rowTop022 rowLow113 rowTop022_ok rowLow113_ok (by decide +kernel)

theorem box111110111 : Box 224 32 732 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,732,12⟩ radix rowTop026 rowLow113 rowTop026_ok rowLow113_ok (by decide +kernel)

theorem box111111000 : Box 128 32 744 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,744,12⟩ radix rowTop015 rowLow114 rowTop015_ok rowLow114_ok (by decide +kernel)

theorem box111111001 : Box 160 32 744 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,744,12⟩ radix rowTop019 rowLow114 rowTop019_ok rowLow114_ok (by decide +kernel)

theorem box11111101 : Box 128 64 756 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,756,12⟩ radix rowTop016 rowLow115 rowTop016_ok rowLow115_ok (by decide +kernel)

theorem box11111110 : Box 192 64 744 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,744,12⟩ radix rowTop023 rowLow114 rowTop023_ok rowLow114_ok (by decide +kernel)

theorem box11111111 : Box 192 64 756 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,756,12⟩ radix rowTop023 rowLow115 rowTop023_ok rowLow115_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
