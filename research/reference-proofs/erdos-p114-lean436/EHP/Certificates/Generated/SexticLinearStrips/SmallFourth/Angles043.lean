module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles039
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow023
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1000110111 : Box 224 32 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,414,6⟩ radix rowTop026 rowLow069 rowTop026_ok rowLow069_ok (by decide +kernel)

theorem box1000111000 : Box 128 32 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,420,6⟩ radix rowTop015 rowLow070 rowTop015_ok rowLow070_ok (by decide +kernel)

theorem box10001110010 : Box 128 16 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,426,6⟩ radix rowTop014 rowLow071 rowTop014_ok rowLow071_ok (by decide +kernel)

theorem box10001110011 : Box 144 16 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,426,6⟩ radix rowTop017 rowLow071 rowTop017_ok rowLow071_ok (by decide +kernel)

theorem box1000111010 : Box 160 32 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,420,6⟩ radix rowTop019 rowLow070 rowTop019_ok rowLow070_ok (by decide +kernel)

theorem box1000111011 : Box 160 32 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,426,6⟩ radix rowTop019 rowLow071 rowTop019_ok rowLow071_ok (by decide +kernel)

theorem box1000111100 : Box 192 32 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,420,6⟩ radix rowTop022 rowLow070 rowTop022_ok rowLow070_ok (by decide +kernel)

theorem box1000111101 : Box 192 32 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,426,6⟩ radix rowTop022 rowLow071 rowTop022_ok rowLow071_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
