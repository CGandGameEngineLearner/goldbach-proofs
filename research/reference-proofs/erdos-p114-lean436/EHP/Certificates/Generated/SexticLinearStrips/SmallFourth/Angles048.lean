module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles044
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow025
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow026
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow027

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1001101111 : Box 224 32 450 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,450,6⟩ radix rowTop026 rowLow077 rowTop026_ok rowLow077_ok (by decide +kernel)

theorem box10011100 : Box 128 64 456 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,456,12⟩ radix rowTop016 rowLow078 rowTop016_ok rowLow078_ok (by decide +kernel)

theorem box10011101 : Box 128 64 468 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,468,12⟩ radix rowTop016 rowLow079 rowTop016_ok rowLow079_ok (by decide +kernel)

theorem box100111100 : Box 192 32 456 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,456,12⟩ radix rowTop022 rowLow078 rowTop022_ok rowLow078_ok (by decide +kernel)

theorem box100111101 : Box 224 32 456 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,456,12⟩ radix rowTop026 rowLow078 rowTop026_ok rowLow078_ok (by decide +kernel)

theorem box10011111 : Box 192 64 468 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,468,12⟩ radix rowTop023 rowLow079 rowTop023_ok rowLow079_ok (by decide +kernel)

theorem box10100000 : Box 0 64 480 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,480,12⟩ radix rowTop002 rowLow080 rowTop002_ok rowLow080_ok (by decide +kernel)

theorem box10100001 : Box 0 64 492 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,492,12⟩ radix rowTop002 rowLow081 rowTop002_ok rowLow081_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth
