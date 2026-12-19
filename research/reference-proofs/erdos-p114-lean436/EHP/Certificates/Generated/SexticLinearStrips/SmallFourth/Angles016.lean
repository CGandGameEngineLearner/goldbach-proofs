module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles012
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00111010 : Box 192 64 144 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,144,12⟩ radix rowTop023 rowLow019 rowTop023_ok rowLow019_ok (by decide +kernel)

theorem box00111011 : Box 192 64 156 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,156,12⟩ radix rowTop023 rowLow020 rowTop023_ok rowLow020_ok (by decide +kernel)

theorem box00111100 : Box 128 64 168 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,168,12⟩ radix rowTop016 rowLow021 rowTop016_ok rowLow021_ok (by decide +kernel)

theorem box001111010 : Box 128 32 180 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,180,12⟩ radix rowTop015 rowLow023 rowTop015_ok rowLow023_ok (by decide +kernel)

theorem box001111011 : Box 160 32 180 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,180,12⟩ radix rowTop019 rowLow023 rowTop019_ok rowLow023_ok (by decide +kernel)

theorem box00111110 : Box 192 64 168 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,168,12⟩ radix rowTop023 rowLow021 rowTop023_ok rowLow021_ok (by decide +kernel)

theorem box001111110 : Box 192 32 180 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,180,12⟩ radix rowTop022 rowLow023 rowTop022_ok rowLow023_ok (by decide +kernel)

theorem box001111111 : Box 224 32 180 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,180,12⟩ radix rowTop026 rowLow023 rowTop026_ok rowLow023_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
