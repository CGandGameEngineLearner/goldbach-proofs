module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles055
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow030
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow031
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1100010000 : Box 128 32 576 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,576,6⟩ radix rowTop015 rowLow092 rowTop015_ok rowLow092_ok (by decide +kernel)

theorem box1100010001 : Box 128 32 582 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,582,6⟩ radix rowTop015 rowLow093 rowTop015_ok rowLow093_ok (by decide +kernel)

theorem box1100010010 : Box 160 32 576 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,576,6⟩ radix rowTop019 rowLow092 rowTop019_ok rowLow092_ok (by decide +kernel)

theorem box1100010011 : Box 160 32 582 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,582,6⟩ radix rowTop019 rowLow093 rowTop019_ok rowLow093_ok (by decide +kernel)

theorem box1100010100 : Box 192 32 576 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,576,6⟩ radix rowTop022 rowLow092 rowTop022_ok rowLow092_ok (by decide +kernel)

theorem box1100010101 : Box 224 32 576 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,576,6⟩ radix rowTop026 rowLow092 rowTop026_ok rowLow092_ok (by decide +kernel)

theorem box1100010110 : Box 192 32 582 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,582,6⟩ radix rowTop022 rowLow093 rowTop022_ok rowLow093_ok (by decide +kernel)

theorem box1100010111 : Box 224 32 582 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,582,6⟩ radix rowTop026 rowLow093 rowTop026_ok rowLow093_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
