module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles038
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow023
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow022
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10001011111 : Box 112 16 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,426,6⟩ radix rowTop013 rowLow071 rowTop013_ok rowLow071_ok (by decide +kernel)

theorem box1000110000 : Box 128 32 408 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,408,6⟩ radix rowTop015 rowLow068 rowTop015_ok rowLow068_ok (by decide +kernel)

theorem box1000110001 : Box 128 32 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,414,6⟩ radix rowTop015 rowLow069 rowTop015_ok rowLow069_ok (by decide +kernel)

theorem box1000110010 : Box 160 32 408 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,408,6⟩ radix rowTop019 rowLow068 rowTop019_ok rowLow068_ok (by decide +kernel)

theorem box1000110011 : Box 160 32 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,414,6⟩ radix rowTop019 rowLow069 rowTop019_ok rowLow069_ok (by decide +kernel)

theorem box1000110100 : Box 192 32 408 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,408,6⟩ radix rowTop022 rowLow068 rowTop022_ok rowLow068_ok (by decide +kernel)

theorem box1000110101 : Box 192 32 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,414,6⟩ radix rowTop022 rowLow069 rowTop022_ok rowLow069_ok (by decide +kernel)

theorem box1000110110 : Box 224 32 408 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,408,6⟩ radix rowTop026 rowLow068 rowTop026_ok rowLow068_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
