module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles043
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow025
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow024
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1001100111 : Box 160 32 450 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,450,6⟩ radix rowTop019 rowLow077 rowTop019_ok rowLow077_ok (by decide +kernel)

theorem box1001101000 : Box 192 32 432 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,432,6⟩ radix rowTop022 rowLow072 rowTop022_ok rowLow072_ok (by decide +kernel)

theorem box1001101001 : Box 224 32 432 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,432,6⟩ radix rowTop026 rowLow072 rowTop026_ok rowLow072_ok (by decide +kernel)

theorem box1001101010 : Box 192 32 438 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,438,6⟩ radix rowTop022 rowLow074 rowTop022_ok rowLow074_ok (by decide +kernel)

theorem box1001101011 : Box 224 32 438 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,438,6⟩ radix rowTop026 rowLow074 rowTop026_ok rowLow074_ok (by decide +kernel)

theorem box1001101100 : Box 192 32 444 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,444,6⟩ radix rowTop022 rowLow075 rowTop022_ok rowLow075_ok (by decide +kernel)

theorem box1001101101 : Box 192 32 450 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,450,6⟩ radix rowTop022 rowLow077 rowTop022_ok rowLow077_ok (by decide +kernel)

theorem box1001101110 : Box 224 32 444 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,444,6⟩ radix rowTop026 rowLow075 rowTop026_ok rowLow075_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
